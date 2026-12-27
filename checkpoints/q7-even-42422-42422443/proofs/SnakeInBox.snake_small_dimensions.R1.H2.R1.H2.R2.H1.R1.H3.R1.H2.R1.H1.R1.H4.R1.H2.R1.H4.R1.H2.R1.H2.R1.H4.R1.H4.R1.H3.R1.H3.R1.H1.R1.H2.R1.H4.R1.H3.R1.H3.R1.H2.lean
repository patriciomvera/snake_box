import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s38866 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17114800369) (lf 7010591488410552565774) (lf 155653)) (node (lf 8412526040113556504708) (lf 1144016568389681157) (lf 7969849224932702535736) (lf 8412526040113556504708)) (node (lf 98531217821735768226848774) (lf 8265123228703135580212) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15101272225) (lf 1022398488803180558) (lf 15101272225) (lf 15101272225))) (node (node (lf 11476787339) (lf 3244337) (lf 855765297222090772) (lf 11476787339)) (node (lf 95119232770189) (lf 1035953267547095140) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232104501263) (lf 1117018059967332406) (lf 52232104501263) (lf 52232104501263)) (node (lf 9150666052579048063144) (lf 1130517866014703642) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 810731505810817156) (lf 3375457) (lf 8191291199919214952470) (lf 810731505810817156)) (node (lf 1482805) (lf 9150422824656682041388) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 9298140911126400680014) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114718383) (lf 1022435875822960708) (lf 17114718383) (lf 17114718383))) (node (node (lf 270357) (lf 1144008872278605868) (lf 7969849211738563002400) (lf 270357)) (node (lf 1126004372998013082) (lf 9297996778346138517550) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9224371956382669815962) (lf 9298276023513268551766) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1135043461982748852) (lf 1044912086343712780) (lf 1135043461982748852) (lf 1135043461982748852)))) (node (node (node (lf 1335443) (lf 3195139) (lf 5903633724897170210836) (lf 1335443)) (node (lf 1384489) (lf 123151745449989) (lf 7969930296323065118788) (lf 1384489)) (node (lf 7047028807) (lf 8855473082258443518004) (lf 7047028807) (lf 7047028807)) (node (lf 134705812644037) (lf 1022439170734014478) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 81605370723237347941498886) (lf 3359035) (lf 8560262109091584475156) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169894) (lf 1135033558995271782) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781650092566125297862) (lf 1008908577555513402) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056429) (lf 1130512368859136032) (lf 2056429) (lf 2056429))) (node (node (lf 3825410071) (lf 3285391) (lf 7010510430214329516058) (lf 3825410071)) (node (lf 134702322458773) (lf 8412679162496524402732) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881943) (lf 1135024762163740756) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175177905) (lf 5682263784414951669772) (lf 16175177905) (lf 16175177905))) (node (node (lf 6375612431) (lf 1135002772535476270) (lf 7969786163542802956324) (lf 6375612431)) (node (lf 4228341815) (lf 9371909855430677545006) (lf 4228341815) (lf 4228341815)) (node (lf 69825498701911) (lf 9372063002007264231514) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114783959) (lf 7969660050658608447502) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 581639) (lf 3195157) (lf 8559982885914686996500) (lf 581639)) (node (lf 12416524453) (lf 139646433132551) (lf 12416524453) (lf 12416524453)) (node (lf 15638077641) (lf 1144016568389681206) (lf 15638077641) (lf 15638077641)) (node (lf 131407277777063) (lf 1022435872601735188) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3288604689) (lf 3227975) (lf 720658407778156566) (lf 3288604689)) (node (lf 8781505959783715618958) (lf 1144050653250650119) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16174948559) (lf 9371927876426256826426) (lf 16174948559) (lf 16174948559)) (node (lf 8389501029) (lf 1022421580158320678) (lf 8389501029) (lf 8389501029))) (node (node (lf 14563942553) (lf 3473785) (lf 8191210137324945391642) (lf 14563942553)) (node (lf 93696104730988573316399126) (lf 9371972904725949218860) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798001593970114710) (lf 1117018059967332436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023669) (lf 5903651734897633214476) (lf 2023669) (lf 2023669))) (node (node (lf 1318945) (lf 1135006071070359604) (lf 8560081975002093977638) (lf 1318945)) (node (lf 1564857) (lf 9298276001523035996206) (lf 1564857) (lf 1564857)) (node (lf 123710025195727) (lf 9150621013826612281444) (lf 123710025195727) (lf 123710025195727)) (node (lf 16712114361) (lf 5903651735997144842254) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1253509) (lf 3227941) (lf 7305649324896429572116) (lf 1253509)) (node (lf 11611234443) (lf 1135026961925505114) (lf 11611234443) (lf 11611234443)) (node (lf 14027415693) (lf 1117010363385823286) (lf 14027415693) (lf 14027415693)) (node (lf 66528037642343) (lf 1022435872735952918) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10134659219) (lf 3424599) (lf 828744798835245078) (lf 10134659219)) (node (lf 11879686289) (lf 8264952087519248678956) (lf 11879686289) (lf 11879686289)) (node (lf 6107586627) (lf 981897974504915022) (lf 6107586627) (lf 6107586627)) (node (lf 7584211023) (lf 124807320944700) (lf 7584211023) (lf 7584211023))) (node (node (lf 119859250946194) (lf 3539327) (lf 7010555469509138186272) (lf 119859250946194)) (node (lf 136901614280857) (lf 837765192095285294) (lf 136901614280857) (lf 136901614280857)) (node (lf 1117015867454570696) (lf 8855419057754612645974) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8389599349) (lf 7010501415318493364236) (lf 8389599349) (lf 8389599349))) (node (node (lf 55528894341157) (lf 131950321729590) (lf 882802288551755824) (lf 55528894341157)) (node (lf 55531042054213) (lf 8855274923874838855732) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510338129) (lf 1022395190134030348) (lf 6510338129) (lf 6510338129)) (node (lf 2056379) (lf 7010483402019495477262) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 548899) (lf 2089185) (lf 891790796243042318) (lf 548899)) (node (lf 56628540153895) (lf 981897977524863054) (lf 972881979022753852) (lf 56628540153895)) (node (lf 127007486173379) (lf 9371927873127721943092) (lf 127007486173379) (lf 127007486173379)) (node (lf 843875) (lf 1130488178395004942) (lf 843875) (lf 843875))) (node (node (lf 7453250302387237781643) (lf 3424565) (lf 1044916484390223892) (lf 7453250302387237781643)) (node (lf 792728653582860428) (lf 1117018060839911524) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912858300615) (lf 1144040757645852726) (lf 114912858300615) (lf 114912858300615)) (node (lf 9150666052578913616040) (lf 1130525562596212762) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 3691192343) (lf 3391845) (lf 6493974574551758274586) (lf 3691192343)) (node (lf 33538930286613) (lf 7896134299634698403884) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106587207) (lf 9298167932724164952142) (lf 48934106587207) (lf 48934106587207)) (node (lf 62129856716849) (lf 1044959921408114758) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 4093812749) (lf 95666571755566) (lf 7969885240535582031904) (lf 4093812749)) (node (lf 4094124085) (lf 8265069182209072152622) (lf 4094124085) (lf 4094124085)) (node (lf 8389353557) (lf 9298167939321234718810) (lf 8389353557) (lf 8389353557)) (node (lf 8121147479) (lf 8191327223218675843084) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 106501) (lf 3383707) (lf 7010438369321756573716) (lf 106501)) (node (lf 7046766631) (lf 125353251864660) (lf 8191327255104513048646) (lf 7046766631)) (node (lf 5973352521) (lf 9150666023434607001652) (lf 5973352521) (lf 5973352521)) (node (lf 9003074085041039229124) (lf 1022401787740766228) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 927820697673220230) (lf 3506491) (lf 6789095455934860443670) (lf 927820697673220230)) (node (lf 97318524510375) (lf 1144040758250029158) (lf 97318524510375) (lf 97318524510375)) (node (lf 8781650092566125265038) (lf 1116994970223018042) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056431) (lf 1022439171941974048) (lf 2056431) (lf 2056431))) (node (node (lf 5972893717) (lf 3457393) (lf 7010555466210603302938) (lf 5972893717)) (node (lf 9002839869819446395028) (lf 8412697176895033917484) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976631495) (lf 1080983764853276756) (lf 122609976631495) (lf 122609976631495)) (node (lf 16174948529) (lf 7010429357724455305228) (lf 16174948529) (lf 16174948529))) (node (node (lf 6375563287) (lf 98964972421172) (lf 7010591500505180471332) (lf 6375563287)) (node (lf 8523341883) (lf 9371927869829187059758) (lf 8523341883) (lf 8523341883)) (node (lf 8523620447) (lf 9298185957018279116896) (lf 8523620447) (lf 8523620447)) (node (lf 66527500640313) (lf 5903633721598635327502) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1630343) (lf 3162391) (lf 6789122476433113088020) (lf 1630343)) (node (lf 15637881001) (lf 1008923973335646294) (lf 15637881001) (lf 15637881001)) (node (lf 6107553867) (lf 1117005965339246646) (lf 6107553867) (lf 6107553867)) (node (lf 135805726941383) (lf 1130488178931875862) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10805715087) (lf 3375433) (lf 7674566193072293806102) (lf 10805715087)) (node (lf 62125695688749) (lf 1144052852877934716) (lf 62125695688749) (lf 62125695688749)) (node (lf 16174948553) (lf 9150593969139103825978) (lf 16174948553) (lf 16174948553)) (node (lf 16980517101) (lf 1044959919260631078) (lf 16980517101) (lf 16980517101))) (node (node (lf 221203) (lf 3375485) (lf 8191327230915257237530) (lf 221203)) (node (lf 66524279136309) (lf 9298276000423524368428) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769431) (lf 1117019159478976596) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007219) (lf 8191048000041778364428) (lf 2007219) (lf 2007219))) (node (node (lf 15100813457) (lf 1144013269854748679) (lf 7969822193439333613606) (lf 15100813457)) (node (lf 1515697) (lf 98961684086836) (lf 1515697) (lf 1515697)) (node (lf 140202833862863) (lf 9372026978707803340900) (lf 140202833862863) (lf 140202833862863)) (node (lf 16712016089) (lf 693632411967373326) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 1384593) (lf 3211559) (lf 6494001592850987663380) (lf 1384593)) (node (lf 12550758563) (lf 1080987064797626464) (lf 12550758563) (lf 12550758563)) (node (lf 15906513037) (lf 1026940568519524406) (lf 15906513037) (lf 15906513037)) (node (lf 62129454227497) (lf 1130491477735243802) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10403111059) (lf 3178841) (lf 8191183113528157863958) (lf 10403111059)) (node (lf 3691421747) (lf 9297969755648862617644) (lf 3691421747) (lf 3691421747)) (node (lf 14430134467) (lf 1135020364117213262) (lf 14430134467) (lf 14430134467)) (node (lf 7449927727) (lf 124808529051708) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214813717) (lf 94566925910060) (lf 828750296393383968) (lf 2214813717)) (node (lf 1531963) (lf 1116988373153005614) (lf 1531963) (lf 1531963)) (node (lf 9150593986187843141784) (lf 8412724221582542372950) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8389566565) (lf 6789194529629104635916) (lf 8389566565) (lf 8389566565))) (node (node (lf 88255274414894044227608580) (lf 139646903238710) (lf 999895880608219184) (lf 88255274414894044227608580)) (node (lf 11953940565910847266820) (lf 963869282075836468) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 53332689952801) (lf 1022405085738827788) (lf 53332689952801) (lf 53332689952801)) (node (lf 2089087) (lf 8191075022739054264334) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1335429) (lf 2072817) (lf 7969849201842958352398) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 1080977169327194190) (lf 972891874627551292) (lf 88859811084653856798556166)) (node (lf 8486430125394151096454) (lf 9150593965840568942644) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859747) (lf 1022408384407977998) (lf 1859747) (lf 1859747))) (node (node (lf 11610988683) (lf 3408183) (lf 8191210134026410508308) (lf 11610988683)) (node (lf 1062944631225090188) (lf 1144039658604183652) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131406606508239) (lf 1144050653250650166) (lf 131406606508239) (lf 131406606508239)) (node (lf 909387) (lf 1022413883174158368) (lf 909387) (lf 909387))) (node (node (lf 83573018345606) (lf 3408231) (lf 7231844337501482516506) (lf 83573018345606)) (node (lf 93091568025198314593337364) (lf 1008900880974118956) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232641372183) (lf 9298276019115222040654) (lf 52232641372183) (lf 52232641372183)) (node (lf 13577312605488510795824) (lf 1022439175700070488) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214813719) (lf 963865986695086126) (lf 8191291205416773091360) (lf 2214813719)) (node (lf 8389107771) (lf 1008901980485746734) (lf 8389107771) (lf 8389107771)) (node (lf 794709) (lf 9298185953719744233562) (lf 794709) (lf 794709)) (node (lf 8523800631) (lf 6051198666989325418510) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1155205) (lf 3260681) (lf 5903651739295679725588) (lf 1155205)) (node (lf 3825606697) (lf 136348368306260) (lf 8560289163674697580624) (lf 3825606697)) (node (lf 13490512069) (lf 9372080995515052818484) (lf 13490512069) (lf 13490512069)) (node (lf 9003074083391570215076) (lf 1022408384810631188) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1187857) (lf 3547567) (lf 7305604289999667413014) (lf 1187857)) (node (lf 105015240155279) (lf 1144046255673950320) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843434569) (lf 8265105217603160948794) (lf 62127843434569) (lf 62127843434569)) (node (lf 1859755) (lf 1022418281489170468) (lf 1859755) (lf 1859755))) (node (node (lf 10268893333) (lf 3424627) (lf 8191183115727181119514) (lf 10268893333)) (node (lf 31339772796951) (lf 8412724198492798189612) (lf 31339772796951) (lf 31339772796951)) (node (lf 122609976533143) (lf 1026943867054456916) (lf 122609976533143) (lf 122609976533143)) (node (lf 958515) (lf 5682272791614206427148) (lf 958515) (lf 958515))) (node (node (lf 4228046863) (lf 981883683739484212) (lf 972867685371576356) (lf 4228046863)) (node (lf 8523341871) (lf 9298167915131978907694) (lf 8523341871) (lf 8523341871)) (node (lf 69825364451407) (lf 9298194964217533874272) (lf 69825364451407) (lf 69825364451407)) (node (lf 13872496542763149099064) (lf 675618013457858574) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 335897) (lf 3326231) (lf 7674566191972782178324) (lf 335897)) (node (lf 3154468899) (lf 1135024762768031830) (lf 3154468899) (lf 3154468899)) (node (lf 1794251) (lf 125351037141046) (lf 1794251) (lf 1794251)) (node (lf 8781695141208057757862) (lf 1022408384944848918) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11879456909) (lf 3211601) (lf 6789140491931134230550) (lf 11879456909)) (node (lf 11216124826914795094032) (lf 783720898799976492) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132506252353737) (lf 9371972912422530613306) (lf 132506252353737) (lf 132506252353737)) (node (lf 1941733) (lf 1022421580829409328) (lf 1941733) (lf 1941733))) (node (node (lf 3959644179) (lf 3473789) (lf 747685503100567584) (lf 3959644179)) (node (lf 66524279119897) (lf 6862999539014284247086) (lf 66524279119897) (lf 66524279119897)) (node (lf 103971162662587912732344344) (lf 1135039055815114836) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2023603) (lf 720652910220017676) (lf 2023603) (lf 2023603))) (node (node (lf 11476967587) (lf 9060384822) (lf 7674701309857208188966) (lf 11476967587)) (node (lf 4765294659) (lf 1080962874132054068) (lf 4765294659) (lf 4765294659)) (node (lf 140202699579599) (lf 9298240003512342544486) (lf 140202699579599) (lf 140202699579599)) (node (lf 9187586568371679461560) (lf 7674539167076483022862) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1646761) (lf 3440941) (lf 6789194534027151147028) (lf 1646761)) (node (lf 33538393350181) (lf 1117015860944044039) (lf 33538393350181) (lf 33538393350181)) (node (lf 1062963874826322060) (lf 1144034160575987766) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 108807751488355205487591464) (lf 1022418280818081818) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 14161240211) (lf 3293529) (lf 999881586957058070) (lf 14161240211)) (node (lf 3959840803) (lf 981879282806997036) (lf 3959840803) (lf 3959840803)) (node (lf 981902380672499858) (lf 8412679181188222074958) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175194343) (lf 127558583386172) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812111373) (lf 981879285692973100) (lf 8191183119025716002848) (lf 1812111373)) (node (lf 94905178124558541550600218) (lf 837765193840148526) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6376087579) (lf 9298167937122211463254) (lf 6376087579) (lf 6376087579)) (node (lf 7852564533) (lf 8191147079233580695564) (lf 7852564533) (lf 7852564533))) (node (node (lf 125906229436579) (lf 981886982408585274) (lf 8191210149419573297200) (lf 125906229436579)) (node (lf 1026930679425286276) (lf 1080962874132299828) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 53332287299617) (lf 1022418279878557708) (lf 53332287299617) (lf 53332287299617)) (node (lf 14093884496544365527102) (lf 747675607495917582) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1597575) (lf 2040033) (lf 7969930266636251168782) (lf 1597575)) (node (lf 8486285992611741450374) (lf 1144027564110495822) (lf 8191246185913173721150) (lf 8486285992611741450374)) (node (lf 1646665) (lf 8855464075059188760628) (lf 1646665) (lf 1646665)) (node (lf 107598678076773038304280612) (lf 1022421578547707918) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 3154255887) (lf 3178809) (lf 7969930269934786052116) (lf 3154255887)) (node (lf 34637904994343) (lf 1080990363466727526) (lf 34637904994343) (lf 34637904994343)) (node (lf 131406606491847) (lf 8855364999165921312826) (lf 131406606491847) (lf 131406606491847)) (node (lf 614443) (lf 1022421579755667488) (lf 614443) (lf 614443))) (node (node (lf 117657878806662) (lf 3309929) (lf 8191075029336124031002) (lf 117657878806662)) (node (lf 99517816152213) (lf 1135001672419541036) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110882003) (lf 1026938369496236116) (lf 122610110882003) (lf 122610110882003)) (node (lf 16175194321) (lf 6124958620587021942796) (lf 16175194321) (lf 16175194321))) (node (node (lf 2214780943) (lf 1035923580733145134) (lf 8560289137286418513952) (lf 2214780943)) (node (lf 8389107757) (lf 1135002771931168814) (lf 8389107757) (lf 8389107757)) (node (lf 53332690034775) (lf 9150666044325327929434) (lf 53332690034775) (lf 53332690034775)) (node (lf 17114800375) (lf 666610814203101198) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1105927) (lf 3244301) (lf 7010456383720266088468) (lf 1105927)) (node (lf 11879653543) (lf 138546787287047) (lf 11879653543) (lf 11879653543)) (node (lf 14027399365) (lf 1008908577555300406) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563847118798886) (lf 1022421578950361108) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5435957263) (lf 3293509) (lf 8559982887014198624278) (lf 5435957263)) (node (lf 7010555477762724118670) (lf 1135043453861691399) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396716465226540187664) (lf 8265123232001670463546) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1941613) (lf 1044959919126413348) (lf 1941613) (lf 1941613))) (node (node (lf 10805780629) (lf 3375481) (lf 999883785980313626) (lf 10805780629)) (node (lf 34638307581975) (lf 9371954890327439704108) (lf 34638307581975) (lf 34638307581975)) (node (lf 8191327264458147414166) (lf 1135030259721961556) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 811091) (lf 675616913946230796) (lf 811091) (lf 811091))) (node (node (lf 10551960982613844508694) (lf 1026919680013271092) (lf 8560172045895129923620) (lf 10551960982613844508694)) (node (lf 140200551866543) (lf 9298194936729743179822) (lf 140200551866543) (lf 140200551866543)) (node (lf 6376054863) (lf 9372026976508780085344) (lf 6376054863) (lf 6376054863)) (node (lf 136905775456441) (lf 7674521152677973508110) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1253511) (lf 3490079) (lf 6493992585651732906004) (lf 1253511)) (node (lf 3959775243) (lf 1008926172224684122) (lf 3959775243) (lf 3959775243)) (node (lf 13893197963) (lf 139646433132598) (lf 13893197963) (lf 13893197963)) (node (lf 62129454243941) (lf 1022424877619511318) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14027202705) (lf 3391829) (lf 792716001816215574) (lf 14027202705)) (node (lf 11879702697) (lf 6862999537914772619308) (lf 11879702697) (lf 11879702697)) (node (lf 5839167571) (lf 9298276008120105762874) (lf 5839167571) (lf 5839167571)) (node (lf 1941677) (lf 882806688678707256) (lf 1941677) (lf 1941677))) (node (node (lf 120409073868947) (lf 3408255) (lf 8191102054232423186464) (lf 120409073868947)) (node (lf 11511308765289616048152) (lf 8855247898978539700270) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123709622509769) (lf 1144052852273938516) (lf 123709622509769) (lf 123709622509769)) (node (lf 1859763) (lf 8191075021639542636556) (lf 1859763) (lf 1859763))) (node (node (lf 12013887651) (lf 123154228576310) (lf 7231952435987167510576) (lf 12013887651)) (node (lf 13624729795) (lf 837768492375031860) (lf 13624729795) (lf 13624729795)) (node (lf 1144037465621446862) (lf 9372081023002843512934) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 1007675) (lf 6125039686479826386958) (lf 1007675) (lf 1007675)))) (node (node (node (lf 10403029131) (lf 3440943) (lf 828743699323617300) (lf 10403029131)) (node (lf 90673421238059478307651620) (lf 1135030259721961479) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1695823) (lf 1135030259721961526) (lf 1695823) (lf 1695823)) (node (lf 136905372803301) (lf 1130507970409906202) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 83418980840614172431630340) (lf 3440987) (lf 7969849206241004863510) (lf 83418980840614172431630340)) (node (lf 12148170899) (lf 7600896322462261133356) (lf 12148170899) (lf 12148170899)) (node (lf 5704933445) (lf 9298122896727891165262) (lf 5704933445) (lf 5704933445)) (node (lf 17114718439) (lf 1022435875420307518) (lf 17114718439) (lf 17114718439))) (node (node (lf 221197) (lf 1080958476085460999) (lf 972865486348320800) (lf 221197)) (node (lf 105015911211163) (lf 8412553062806469427246) (lf 105015911211163) (lf 105015911211163)) (node (lf 1126021967331868874) (lf 9298194958719975735382) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16712114357) (lf 855760899175579660) (lf 16712114357) (lf 16712114357))) (node (node (lf 125906229502117) (lf 1135009369000722437) (lf 855785088431390776) (lf 125906229502117)) (node (lf 56630687948871) (lf 8265105214304626065460) (lf 56630687948871) (lf 56630687948871)) (node (lf 15101321425) (lf 1022425976460066828) (lf 15101321425) (lf 15101321425)) (node (lf 17114587327) (lf 7010555459613533536270) (lf 17114587327) (lf 17114587327)))))) (node (node (node (node (node (lf 548869) (lf 17114800353) (lf 7674674275065304383502) (lf 548869)) (node (lf 8412526040113757855876) (lf 1144016568860000314) (lf 8560145035292481929272) (lf 8412526040113757855876)) (node (lf 118210990497987) (lf 8412697181293080428596) (lf 118210990497987) (lf 118210990497987)) (node (lf 15101206689) (lf 1022399588314824718) (lf 15101206689) (lf 15101206689))) (node (node (lf 13624270987) (lf 3309873) (lf 936830091722719252) (lf 13624270987)) (node (lf 97318390243469) (lf 1035953267681312868) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465358) (lf 1135032458745249846) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8855486620552901755048) (lf 972862188551864346) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 98966046916740) (lf 3490145) (lf 8191327228716233981974) (lf 98966046916740)) (node (lf 31339638579237) (lf 9297996777246626889772) (lf 31339638579237) (lf 31339638579237)) (node (lf 5704818709) (lf 9371927887421373104206) (lf 5704818709) (lf 5704818709)) (node (lf 16040714415) (lf 1022431477910601798) (lf 16040714415) (lf 16040714415))) (node (node (lf 4093911053) (lf 810743599364210734) (lf 8191210140623480274976) (lf 4093911053)) (node (lf 1126002723126591642) (lf 9371783754641110941742) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510305365) (lf 9372081014206750490710) (lf 6510305365) (lf 6510305365)) (node (lf 2023543) (lf 7969849200743446724620) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597587) (lf 3293443) (lf 6124994653782087483412) (lf 1597587)) (node (lf 2751782949) (lf 123154228576340) (lf 8560226106682844512324) (lf 2751782949)) (node (lf 5436416069) (lf 9150620987438333214772) (lf 5436416069) (lf 5436416069)) (node (lf 134705812644005) (lf 1130525561790906382) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 113811198713999) (lf 3391803) (lf 8560289130689348747284) (lf 113811198713999)) (node (lf 91277957943850287122169870) (lf 1144040757645852677) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8191291231262545068174) (lf 1026922976333430842) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1941707) (lf 1022431475360464928) (lf 1941707) (lf 1941707))) (node (node (lf 5972893719) (lf 3375473) (lf 8191102050933888303130) (lf 5972893719)) (node (lf 828761849185206420) (lf 9298122878036193493036) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 135804250415303) (lf 1008926169741606996) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175145169) (lf 5903624713299868942348) (lf 16175145169) (lf 16175145169))) (node (node (lf 6375858209) (lf 1135002772669693998) (lf 8191147092427720228900) (lf 6375858209)) (node (lf 69823216705591) (lf 8265123225404600696878) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338135) (lf 9372081016405773746266) (lf 6510338135) (lf 6510338135)) (node (lf 16577781975) (lf 8191020979543525720078) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1171591) (lf 3227925) (lf 6051252713483388846100) (lf 1171591)) (node (lf 15637749925) (lf 139647037456468) (lf 15637749925) (lf 15637749925)) (node (lf 15638143177) (lf 113255335444534) (lf 15638143177) (lf 15638143177)) (node (lf 135805324288199) (lf 1022439171136667668) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5436088337) (lf 3260743) (lf 7010483406417541988374) (lf 5436088337)) (node (lf 8781505959233624260750) (lf 1144050653854679160) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027448465) (lf 8412724206189379584058) (lf 14027448465) (lf 14027448465)) (node (lf 7315693613) (lf 1022424878693253158) (lf 7315693613) (lf 7315693613))) (node (node (lf 14564139161) (lf 3539321) (lf 8560145018799807512602) (lf 14564139161)) (node (lf 1515577) (lf 9298194935630231552044) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 1135032458745249876) (lf 1777753) (lf 1777753)) (node (lf 2056437) (lf 6789095450437302304780) (lf 2056437) (lf 2056437))) (node (node (lf 270361) (lf 1135006071204577332) (lf 828753594928267302) (lf 270361)) (node (lf 1564849) (lf 9372062977818008420398) (lf 1564849) (lf 1564849)) (node (lf 140202833862875) (lf 9298194966416557129828) (lf 140202833862875) (lf 140202833862875)) (node (lf 136905641238745) (lf 6125012664882062114830) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1384581) (lf 3260709) (lf 7674584206371291693076) (lf 1384581)) (node (lf 11745452195) (lf 1144034161180262490) (lf 11745452195) (lf 11745452195)) (node (lf 13624713357) (lf 1135024762163740726) (lf 13624713357) (lf 13624713357)) (node (lf 66527500755017) (lf 1022439171270885398) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10403094675) (lf 3473751) (lf 7010591492808599076886) (lf 10403094675)) (node (lf 16174686381) (lf 8412526040109193527340) (lf 16174686381) (lf 16174686381)) (node (lf 6107586579) (lf 1008919572671791182) (lf 6107586579) (lf 6107586579)) (node (lf 7584210991) (lf 138001460478012) (lf 7584210991) (lf 7584210991))) (node (node (lf 119859250946186) (lf 138547525812229) (lf 7674638256163890004000) (lf 119859250946186)) (node (lf 16711622825) (lf 95663149203502) (lf 16711622825) (lf 16711622825)) (node (lf 1008925627905540248) (lf 9150566962934502342742) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121131109) (lf 7969732107153134878732) (lf 8121131109) (lf 8121131109))) (node (node (lf 88253503491431971867082756) (lf 136348368306230) (lf 891809487940714544) (lf 88253503491431971867082756)) (node (lf 11953868501719538221060) (lf 9297996781644673400884) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6510338081) (lf 1022398488668962828) (lf 6510338081) (lf 6510338081)) (node (lf 2072701) (lf 7231844330904412749838) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16980582625) (lf 936826793187835918) (lf 77978150488493595035746308)) (node (lf 30239724199971) (lf 1008919575289135182) (lf 999903577189630012) (lf 30239724199971)) (node (lf 127008023044291) (lf 8412724202890844700724) (lf 127008023044291) (lf 127008023044291)) (node (lf 1876195) (lf 1022405085873045518) (lf 1876195) (lf 1876195))) (node (node (lf 1155085) (lf 3473717) (lf 7231979442191768993812) (lf 1155085)) (node (lf 1062946280693907620) (lf 1135032459349426276) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122609573945547) (lf 1135039055815114806) (lf 122609573945547) (lf 122609573945547)) (node (lf 909421) (lf 1044959918455324698) (lf 909421) (lf 909421))) (node (node (lf 5838675991) (lf 3424613) (lf 6789122479731647971354) (lf 5838675991)) (node (lf 31339638464533) (lf 8412643133699505373228) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232775721031) (lf 9371954909019137376334) (lf 52232775721031) (lf 52232775721031)) (node (lf 62129454063665) (lf 1022435876628267088) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 172045) (lf 837765197128482862) (lf 8191246169420499304480) (lf 172045)) (node (lf 68723570860085) (lf 9298086850338686091310) (lf 68723570860085) (lf 68723570860085)) (node (lf 745557) (lf 9371954915616207143002) (lf 745557) (lf 745557)) (node (lf 8121147447) (lf 5534689832924518449166) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 172037) (lf 3178761) (lf 7674521155976508391444) (lf 172037)) (node (lf 3288670245) (lf 126452897726548) (lf 8560262136579375169606) (lf 3288670245)) (node (lf 7047094345) (lf 9298239976024551850036) (lf 7047094345) (lf 7047094345)) (node (lf 9003074085041039229092) (lf 1130488178797658132) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 7600842263877932630150) (lf 3522875) (lf 693636810013884438) (lf 7600842263877932630150)) (node (lf 97318524510351) (lf 1117024658043895920) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092016033906830) (lf 1135009369000935482) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958091) (lf 1130525562998865952) (lf 1958091) (lf 1958091))) (node (node (lf 3825475609) (lf 3482023) (lf 8191147086930162090010) (lf 3825475609)) (node (lf 1098977826827436180) (lf 9150566939844758159404) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122609976631447) (lf 1117012562409111636) (lf 122609976631447) (lf 122609976631447)) (node (lf 8892402629997261095088) (lf 7674512144379207122956) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 4228079631) (lf 837768495663366196) (lf 7231952429390097743908) (lf 4228079631)) (node (lf 4228309039) (lf 8412724199592309817390) (lf 4228309039) (lf 4228309039)) (node (lf 52232909938767) (lf 9371972933313251541088) (lf 52232909938767) (lf 52232909938767)) (node (lf 13872496543863466164312) (lf 6124994650483552600078) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 139271) (lf 3211543) (lf 720657308266528788) (lf 139271)) (node (lf 1400875) (lf 1080981567239487574) (lf 1400875) (lf 1400875)) (node (lf 5302214667) (lf 1135020364117164086) (lf 5302214667) (lf 5302214667)) (node (lf 135805189808295) (lf 1022405086409916438) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879456911) (lf 3457359) (lf 7969714098252183502870) (lf 11879456911)) (node (lf 62125695688745) (lf 6641611587432091074604) (lf 62125695688745) (lf 62125695688745)) (node (lf 16175079633) (lf 9298167921729048674362) (lf 16175079633) (lf 16175079633)) (node (lf 1974509) (lf 1022418282294476848) (lf 1974509) (lf 1974509))) (node (node (lf 221195) (lf 3391869) (lf 6789140497428692369440) (lf 221195)) (node (lf 66524279136297) (lf 9372062976718496792620) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332287332425) (lf 1135033558256894036) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056439) (lf 8559982881516640485388) (lf 2056439) (lf 2056439))) (node (node (lf 123156108083344) (lf 102263507337270) (lf 8560118003799113007142) (lf 123156108083344)) (node (lf 1515681) (lf 981883680853508148) (lf 1515681) (lf 1515681)) (node (lf 122610245099727) (lf 9298276031209849946212) (lf 122610245099727) (lf 122610245099727)) (node (lf 16712016057) (lf 7010456380421731205134) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1646737) (lf 3309863) (lf 6789149498030877360148) (lf 1646737)) (node (lf 12550758539) (lf 1080987064931844192) (lf 12550758539) (lf 12550758539)) (node (lf 15906414733) (lf 1035947767908483126) (lf 15906414733) (lf 15906414733)) (node (lf 66527500738633) (lf 1022407285701640218) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 12013723795) (lf 3211609) (lf 855766396733718550) (lf 12013723795)) (node (lf 3959857203) (lf 9371756731943835041836) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 1144027563506171982) (lf 14430134419) (lf 14430134419)) (node (lf 8523735119) (lf 124809065988156) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214813709) (lf 837764097616855084) (lf 7010591498306157215776) (lf 2214813709)) (node (lf 34638710399003) (lf 1135002771930923054) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117015867454455960) (lf 8486511197877514797142) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8389566549) (lf 792710504258076684) (lf 8389566549) (lf 8389566549))) (node (node (lf 95119098552483) (lf 139647037456438) (lf 1044931877553012784) (lf 95119098552483)) (node (lf 125907571876035) (lf 981883680853753908) (lf 125907571876035) (lf 125907571876035)) (node (lf 6510288977) (lf 1022407284762116108) (lf 6510288977) (lf 6510288977)) (node (lf 14093884496544902529118) (lf 8560009904213916385294) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1138823) (lf 2072801) (lf 8191210130727875624974) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 1117005966346223694) (lf 999913472794427452) (lf 88859811120682653817520134)) (node (lf 8486466154191170060422) (lf 9298167918430513791028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 1022413881966198798) (lf 1876069) (lf 1876069))) (node (node (lf 11611021453) (lf 3424567) (lf 8560145015501272629268) (lf 11611021453)) (node (lf 1062946280693858444) (lf 1144039658134208519) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122609573945487) (lf 1144052852273938486) (lf 122609573945487) (lf 122609573945487)) (node (lf 909355) (lf 1022418281220735008) (lf 909355) (lf 909355))) (node (node (lf 963853893275631750) (lf 3424615) (lf 7305631313796454940698) (lf 963853893275631750)) (node (lf 93091568007182266614972436) (lf 1026915279752036396) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 103367511432038939215151126) (lf 9372081009808703979598) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13577312605488242360368) (lf 1044959922616074328) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 2214813711) (lf 1008901982968873006) (lf 8560226086891635212320) (lf 2214813711)) (node (lf 4094074925) (lf 1026916379263664174) (lf 4094074925) (lf 4094074925)) (node (lf 1024097) (lf 9150621008329054142554) (lf 1024097) (lf 1024097)) (node (lf 7986798679) (lf 6124985643284297842702) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1220741) (lf 3293449) (lf 6493947549655459119124) (lf 1220741)) (node (lf 7046832169) (lf 136348502523988) (lf 7046832169) (lf 7046832169)) (node (lf 14027399367) (lf 102260219002934) (lf 14027399367) (lf 14027399367)) (node (lf 1892455) (lf 1022413882368851988) (lf 1892455) (lf 1892455))) (node (node (lf 1140973581) (lf 3178821) (lf 7674539171474529533974) (lf 1140973581)) (node (lf 96218744414351) (lf 1144046255808168048) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192783) (lf 8855401027962940342330) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056363) (lf 124805576097828) (lf 2056363) (lf 2056363))) (node (node (lf 10805780631) (lf 3506547) (lf 855768595756974106) (lf 10805780631)) (node (lf 34638441930791) (lf 8855446056262632734764) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804653068439) (lf 1035951066443415636) (lf 135804653068439) (lf 135804653068439)) (node (lf 974947) (lf 5903633720499123699724) (lf 974947) (lf 974947))) (node (node (lf 6375530511) (lf 1008905279020367877) (lf 999889283538452516) (lf 6375530511)) (node (lf 12819325103) (lf 9371954891426951331886) (lf 12819325103) (lf 12819325103)) (node (lf 6376087631) (lf 9371981940512506298464) (lf 6376087631) (lf 6376087631)) (node (lf 16712130793) (lf 7010438366023221690382) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 598057) (lf 3359007) (lf 7969714097152671875092) (lf 598057)) (node (lf 3959808043) (lf 1135024762163740679) (lf 3959808043) (lf 3959808043)) (node (lf 1663115) (lf 131948912214070) (lf 1663115) (lf 1663115)) (node (lf 9076843046387410583718) (lf 82470016352278) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14026940557) (lf 3244369) (lf 738672806287671318) (lf 14026940557)) (node (lf 11216124826914660876304) (lf 8264925065921484406828) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132506252353681) (lf 9298194943326812946490) (lf 132506252353681) (lf 132506252353681)) (node (lf 15906676909) (lf 1022424879364341808) (lf 15906676909) (lf 15906676909))) (node (node (lf 6107389979) (lf 3539325) (lf 7010510433512864399392) (lf 6107389979)) (node (lf 11511025036863824265240) (lf 810743596075876398) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103972048106303450790821912) (lf 1144046255204073556) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2056403) (lf 7010483400919983849484) (lf 2056403) (lf 2056403))) (node (node (lf 12013838499) (lf 117656670355510) (lf 8191210143922015158310) (lf 12013838499)) (node (lf 5570601027) (lf 1135006070465806388) (lf 5570601027) (lf 5570601027)) (node (lf 1008928926708973774) (lf 9372026979807314968678) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 1024123) (lf 7969687072256372719630) (lf 1024123) (lf 1024123)))) (node (node (node (lf 7379454317793767374980) (lf 3457325) (lf 792714902304587796) (lf 7379454317793767374980)) (node (lf 26941055082509) (lf 1117015861950873696) (lf 26941055082509) (lf 26941055082509)) (node (lf 129756332376204) (lf 1026943867054456886) (lf 129756332376204) (lf 129756332376204)) (node (lf 132506789404901) (lf 124804905009178) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7748434236364146507923) (lf 3342681) (lf 1044917583901851670) (lf 7748434236364146507923)) (node (lf 3959840787) (lf 1026915279751790636) (lf 3959840787) (lf 3959840787)) (node (lf 5973385299) (lf 8486466157483194499150) (lf 5973385299) (lf 5973385299)) (node (lf 17114734831) (lf 1022424880303865918) (lf 17114734831) (lf 17114734831))) (node (node (lf 4093861909) (lf 1008900883457245228) (lf 8560118000500578123808) (lf 4093861909)) (node (lf 94905178115550791936065562) (lf 7896044228741662457902) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584825607806998102042) (lf 9371954913417183887446) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 7852433461) (lf 8560081960708442816524) (lf 7852433461) (lf 7852433461))) (node (node (lf 99517413531813) (lf 1026922978548154426) (lf 7969876242132420296752) (lf 99517413531813)) (node (lf 1630279) (lf 1116991671688134708) (lf 1630279) (lf 1630279)) (node (lf 12986944728738332016672) (lf 124803965485068) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 115457101795695841518534718) (lf 7305658328797149446158) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1204363) (lf 1974497) (lf 8191291195521168441358) (lf 1204363)) (node (lf 1035920284480454790) (lf 117656804573268) (lf 7969930293024530235454) (lf 1035920284480454790)) (node (lf 4899528773) (lf 9150611980239078457396) (lf 4899528773) (lf 4899528773)) (node (lf 107598678076771388835266596) (lf 1022425976594284558) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5301739535) (lf 3227961) (lf 8191291198819703324692) (lf 5301739535)) (node (lf 26941189316623) (lf 1117019160351539302) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609439662223) (lf 9298086856935755857978) (lf 122609439662223) (lf 122609439662223)) (node (lf 109412288176133264657432618) (lf 1130507970812559392) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1253401) (lf 3359083) (lf 8560009910810986151962) (lf 1253401)) (node (lf 101716973625493) (lf 1144008871808499756) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748119) (lf 1035945568885194836) (lf 119311441748119) (lf 119311441748119)) (node (lf 16175194289) (lf 639588116927201292) (lf 16175194289) (lf 16175194289))) (node (node (lf 4228128791) (lf 1080959577006932014) (lf 6789194542823244169252) (lf 4228128791)) (node (lf 11658900734477227950124) (lf 1144009971320127534) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 53332690034767) (lf 9298239996915272777818) (lf 53332690034767) (lf 53332690034767)) (node (lf 16712130791) (lf 7010429358823966933006) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 122887) (lf 3162383) (lf 7305604288900155785236) (lf 122887)) (node (lf 12416524455) (lf 138547525812308) (lf 12416524455) (lf 12416524455)) (node (lf 14564270277) (lf 1026922976333217846) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563297027211302) (lf 1022424877485293588) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 2214731789) (lf 3342661) (lf 6125039690877872898070) (lf 2214731789)) (node (lf 8781505959783715651750) (lf 1135043454599921784) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716473473078722576) (lf 8855419042361449857082) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7584194661) (lf 1022413883576811558) (lf 7584194661) (lf 7584194661))) (node (node (lf 12416393365) (lf 3408249) (lf 1044919782925107226) (lf 12416393365)) (node (lf 93696104730989123407855654) (lf 8855464070661142249516) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571222) (lf 1144037459110920276) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 811059) (lf 7010438364923710062604) (lf 811059) (lf 811059))) (node (node (lf 10551960982613844508686) (lf 1035926879268028468) (lf 6789194543922755797030) (lf 10551960982613844508686)) (node (lf 139650796044462) (lf 9371981913024715604014) (lf 139650796044462) (lf 139650796044462)) (node (lf 8523604055) (lf 9298276029010826690656) (lf 8523604055) (lf 8523604055)) (node (lf 136905775325369) (lf 7969669057857863204878) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1384583) (lf 3522847) (lf 738671706776043540) (lf 1384583)) (node (lf 11745468587) (lf 1008926172358901850) (lf 11745468587) (lf 11745468587)) (node (lf 14698504387) (lf 981902372551442486) (lf 14698504387) (lf 14698504387)) (node (lf 66527500755045) (lf 1022425977131155478) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1204243) (lf 3424597) (lf 7010555464011580047382) (lf 1204243)) (node (lf 11879702673) (lf 7600869300864496861228) (lf 11879702673) (lf 11879702673)) (node (lf 6107603027) (lf 9372062984415078187066) (lf 6107603027) (lf 6107603027)) (node (lf 1957999) (lf 1022424879901212728) (lf 1957999) (lf 1957999))) (node (node (lf 120409073868939) (lf 3441023) (lf 8560036935707285307424) (lf 120409073868939)) (node (lf 12416622761) (lf 9150395804158429397038) (lf 12416622761) (lf 12416622761)) (node (lf 123709622509721) (lf 8265123247394833252438) (lf 123709622509721) (lf 123709622509721)) (node (lf 1728691) (lf 8560009903114404757516) (lf 1728691) (lf 1728691))) (node (node (lf 8338730055520019054755) (lf 123154362794038) (lf 7674674293757002055728) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 7896044232040197341236) (lf 14161600707) (lf 14161600707)) (node (lf 1144036915530088654) (lf 9298276037806919712880) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 2072827) (lf 6493974567954688507918) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11476770955) (lf 3457327) (lf 7010591491709087449108) (lf 11476770955)) (node (lf 90673421184014633310388236) (lf 1135030260460388448) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 52232238784583) (lf 1144037459110920246) (lf 52232238784583) (lf 52232238784583)) (node (lf 136904835899593) (lf 1022424877887946778) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 99516071190675) (lf 3490139) (lf 8191210135125922136086) (lf 99516071190675)) (node (lf 12550824099) (lf 837764094328520748) (lf 12550824099) (lf 12550824099)) (node (lf 46734814781461) (lf 9371909873022863589454) (lf 46734814781461) (lf 46734814781461)) (node (lf 16040911055) (lf 1022439173955239998) (lf 16040911055) (lf 16040911055))) (node (node (lf 499739) (lf 1116987274514333740) (lf 999887084515196960) (lf 499739)) (node (lf 102816351084699) (lf 8486340039101441851438) (lf 102816351084699) (lf 102816351084699)) (node (lf 1126021967331868826) (lf 9150666042126304673878) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16980549861) (lf 936825693676208140) (lf 16980549861) (lf 16980549861))) (node (node (lf 6641602578041397330052) (lf 1135009369605242938) (lf 1044936275599523896) (lf 6641602578041397330052)) (node (lf 98530627489893313900199942) (lf 8855401024664405458996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025113761) (lf 1022431474018287628) (lf 123710025113761) (lf 123710025113761)) (node (lf 9408965512754617893054) (lf 7674638246268285353998) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 286727) (lf 2089209) (lf 8191183109130111352846) (lf 286727)) (node (lf 1368103) (lf 113258758045774) (lf 7674737348549831868472) (lf 1368103)) (node (lf 127007486189767) (lf 9150566944242804670516) (lf 127007486189767) (lf 127007486189767)) (node (lf 1013431976446263456) (lf 1130485979371716622) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 11476885643) (lf 3375413) (lf 972858889278554132) (lf 11476885643)) (node (lf 130304007577741) (lf 1080989263820882020) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644900102929432590) (lf 1144039658134208566) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9150634525732254580904) (lf 1022435873004388378) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 98966248267908) (lf 3514795) (lf 8560289131788860375062) (lf 98966248267908)) (node (lf 31339638579221) (lf 9371783753541599313964) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974708232082422267924) (lf 8855446074954330406990) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9372026984762097385646) (lf 1022435875957178438) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 270349) (lf 95661135872005) (lf 8560145022098342395936) (lf 270349)) (node (lf 9224227823600260169882) (lf 7896134300734210031662) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389402715) (lf 8855446081551400173658) (lf 8389402715) (lf 8389402715)) (node (lf 8523817079) (lf 8191210129628363997196) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1597603) (lf 3416479) (lf 6789077440436839301140) (lf 1597603)) (node (lf 3288670247) (lf 123151745449991) (lf 8560262135479863541828) (lf 3288670247)) (node (lf 5973286981) (lf 9298194940028278063156) (lf 5973286981) (lf 5973286981)) (node (lf 128108474179749) (lf 1044959917650018318) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 113811198697611) (lf 3440955) (lf 5903651740395191353366) (lf 113811198697611)) (node (lf 91277957943850287122137102) (lf 1144040758115811430) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781587041621250719886) (lf 1035930175722389562) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1941675) (lf 1130517866417356832) (lf 1941675) (lf 1941675))) (node (node (lf 2214797333) (lf 3408241) (lf 6789194537325686030362) (lf 2214797333)) (node (lf 1098979476296319140) (lf 9371909854331165917228) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119311441649815) (lf 1026940568519524436) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175145137) (lf 6789068428839538032652) (lf 16175145137) (lf 16175145137))) (node (node (lf 1812127759) (lf 1144009971790233646) (lf 8560081973902582349860) (lf 1812127759)) (node (lf 4228341807) (lf 9150566940944269787182) (lf 4228341807) (lf 4228341807)) (node (lf 69825498701903) (lf 8855464099248444571744) (lf 69825498701903) (lf 69825498701903)) (node (lf 1144050661371723990) (lf 8559955861018387841038) (lf 1144050661371723990) (lf 1144050661371723990)))) (node (node (node (lf 1237127) (lf 3277077) (lf 6125039689778361270292) (lf 1237127)) (node (lf 12416589993) (lf 981902375571374166) (lf 12416589993) (lf 12416589993)) (node (lf 1663051) (lf 981897974504865846) (lf 1663051) (lf 1663051)) (node (lf 135805324288167) (lf 1044959918052671508) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 5436219409) (lf 3293511) (lf 7231844335302459260950) (lf 5436219409)) (node (lf 1450033) (lf 1144052852273938437) (lf 1450033) (lf 1450033)) (node (lf 132505178595529) (lf 8486511182484352008250) (lf 132505178595529) (lf 132505178595529)) (node (lf 8389500973) (lf 1022431475763118118) (lf 8389500973) (lf 8389500973))) (node (node (lf 7969822190145161576596) (lf 3187075) (lf 8191246166121964421146) (lf 7969822190145161576596)) (node (lf 31339772813353) (lf 9371981911925203976236) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348821) (lf 1144039658134208596) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007267) (lf 693631312455745548) (lf 2007267) (lf 2007267))) (node (node (lf 270353) (lf 1144013269854748677) (lf 7010591501604692099110) (lf 270353)) (node (lf 1564833) (lf 9372080992216517935150) (lf 1564833) (lf 1564833)) (node (lf 123710025162959) (lf 9371981942711529554020) (lf 123710025162959) (lf 123710025162959)) (node (lf 136905641238713) (lf 6493947546356924235790) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1646725) (lf 3309861) (lf 7969732111551181389844) (lf 1646725)) (node (lf 12550791339) (lf 1026943869403299936) (lf 12550791339) (lf 12550791339)) (node (lf 15906513093) (lf 1144031961552699446) (lf 15906513093) (lf 15906513093)) (node (lf 66527500754985) (lf 1044959918186889238) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 12013707411) (lf 3490135) (lf 7674674279463350894614) (lf 12013707411)) (node (lf 8855234388183685070992) (lf 8855247897879028072492) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 102157552558725185994768402) (lf 1026933971449708622) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8523735143) (lf 124807723647036) (lf 8523735143) (lf 8523735143))) (node (node (lf 981886983751221386) (lf 783720902088310828) (lf 7969786161343779700768) (lf 981886983751221386)) (node (lf 16711622809) (lf 981880382318624814) (lf 16711622809) (lf 16711622809)) (node (lf 1117015867454570648) (lf 9298140915524447191126) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8121131093) (lf 8191093036038052151308) (lf 8121131093) (lf 8121131093))) (node (node (lf 88255274378863047984037892) (lf 138547391594550) (lf 936845484885508144) (lf 88255274378863047984037892)) (node (lf 11953940559313576148996) (lf 9371783757939645825076) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 53332690018385) (lf 1022399588180606988) (lf 53332690018385) (lf 53332690018385)) (node (lf 14020088513050675347516) (lf 7674566188674247294990) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1138821) (lf 2072825) (lf 999877188910546958) (lf 1138821)) (node (lf 56628540203047) (lf 1026933973798649934) (lf 1044939574134423612) (lf 56628540203047)) (node (lf 127008023109831) (lf 8486511179185817124916) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892579) (lf 1130491476929937422) (lf 1892579) (lf 1892579))) (node (node (lf 9887652990688889487364) (lf 3522869) (lf 7674701299961603538964) (lf 9887652990688889487364)) (node (lf 8707655931444491223180) (lf 1135032459483644004) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609573945543) (lf 1144046255204073526) (lf 122609573945543) (lf 122609573945543)) (node (lf 892971) (lf 1022407286104293408) (lf 892971) (lf 892971))) (node (node (lf 5838921751) (lf 3457381) (lf 720660606801412122) (lf 5838921751)) (node (lf 33538661720085) (lf 9298086849239174463532) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232775720983) (lf 9298239990318203011150) (lf 52232775720983) (lf 52232775720983)) (node (lf 13577312605488510992464) (lf 1022439175163199568) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 499733) (lf 95666437783598) (lf 8560181050895361425440) (lf 499733)) (node (lf 4094124077) (lf 9371873826633658515502) (lf 4094124077) (lf 4094124077)) (node (lf 1024091) (lf 8486529214475047567450) (lf 1024091) (lf 1024091)) (node (lf 8523800679) (lf 5682263785514463297550) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 303109) (lf 3211529) (lf 7969669061156398088212) (lf 303109)) (node (lf 3825541157) (lf 131950321729620) (lf 8191327260602071187536) (lf 3825541157)) (node (lf 7047159881) (lf 9298276004821570879540) (lf 7047159881) (lf 7047159881)) (node (lf 8707908163813707907236) (lf 1022405086275698708) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 927837190414786694) (lf 3195197) (lf 7010456384819777716246) (lf 927837190414786694)) (node (lf 105015240155303) (lf 1135039056419192944) (lf 105015240155303) (lf 105015240155303)) (node (lf 1712209) (lf 1144016568389894202) (lf 1712209) (lf 1712209)) (node (lf 1958059) (lf 1044959918857977888) (lf 1958059) (lf 1958059))) (node (node (lf 5972959257) (lf 3359091) (lf 828746997858500634) (lf 5972959257)) (node (lf 1098979476296204436) (lf 9298140892434703007788) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 118211661586583) (lf 1135026961187029076) (lf 118211661586583) (lf 118211661586583)) (node (lf 974965) (lf 8191020978444014092300) (lf 974965) (lf 974965))) (node (node (lf 6375563279) (lf 98964972666932) (lf 8560118002699601379364) (lf 6375563279)) (node (lf 69823216672815) (lf 8855446057362144362542) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364451415) (lf 8855473106447699329120) (lf 69825364451415) (lf 69825364451415)) (node (lf 13872496543863466164280) (lf 6493929531958414721038) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 335889) (lf 3227927) (lf 7010483405318030360596) (lf 335889)) (node (lf 3154485291) (lf 1080981567373705302) (lf 3154485291) (lf 3154485291)) (node (lf 1695947) (lf 119852807913526) (lf 1695947) (lf 1695947)) (node (lf 9076870068535266394310) (lf 1130491477466808342) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14026940559) (lf 3490127) (lf 8191075027137100775446) (lf 14026940559)) (node (lf 62125695688721) (lf 783720896786710572) (lf 62125695688721) (lf 62125695688721)) (node (lf 15101206673) (lf 9371954898024021098554) (lf 15101206673) (lf 15101206673)) (node (lf 16175177901) (lf 124806381404208) (lf 16175177901) (lf 16175177901))) (node (node (lf 483355) (lf 3416479) (lf 738678303845810208) (lf 483355)) (node (lf 66524279136281) (lf 9372080991117006307372) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526963769429) (lf 1144040757645852756) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023651) (lf 6493974566855176880140) (lf 2023651) (lf 2023651))) (node (node (lf 2617548835) (lf 113258757996598) (lf 855775192826740774) (lf 2617548835)) (node (lf 1450145) (lf 1008905279020384308) (lf 1450145) (lf 1450145)) (node (lf 140202699612375) (lf 9372063007504822370404) (lf 140202699612375) (lf 140202699612375)) (node (lf 16711884985) (lf 7231817309306648477710) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 1384601) (lf 3375405) (lf 747678906030800916) (lf 1384601)) (node (lf 6862972516324592599178) (lf 1117015860944044037) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129756332376260) (lf 1117012562409111606) (lf 129756332376260) (lf 129756332376260)) (node (lf 66527500738601) (lf 1022408385213284378) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14161207443) (lf 3227993) (lf 936831191234347030) (lf 14161207443)) (node (lf 3959873587) (lf 837764092583657516) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 8043744299713359953998) (lf 14698569923) (lf 14698569923)) (node (lf 8523735087) (lf 124809468690492) (lf 8523735087) (lf 8523735087))) (node (node (lf 4093911067) (lf 94566926155820) (lf 7674674284960909033504) (lf 4093911067)) (node (lf 94905178124558541550665770) (lf 1144009971319881774) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1794139) (lf 8855446079352376918102) (lf 1794139) (lf 1794139)) (node (lf 8389566517) (lf 7010555458514021908492) (lf 8389566517) (lf 8389566517))) (node (node (lf 99517413499043) (lf 102263507550266) (lf 7674701315354766327856) (lf 99517413499043)) (node (lf 15369543875) (lf 1008905279020630068) (lf 15369543875) (lf 15369543875)) (node (lf 6510288929) (lf 1022408384273760268) (lf 6510288929) (lf 6510288929)) (node (lf 14093884496544902529086) (lf 738668408241160206) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1204359) (lf 16712081633) (lf 8560145012202737745934) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 1135020364721520718) (lf 999917870841004092) (lf 88859811120685952419553286)) (node (lf 8486466157489772093574) (lf 9371954894725486215220) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731139018789) (lf 1022418280012775438) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 774698310208405636) (lf 3473719) (lf 8191237155624174780436) (lf 774698310208405636)) (node (lf 1433647) (lf 1144039658738401380) (lf 1433647) (lf 1433647)) (node (lf 122609439695047) (lf 927843783457488954) (lf 122609439695047) (lf 122609439695047)) (node (lf 811083) (lf 124805307662368) (lf 811083) (lf 811083))) (node (node (lf 963853893275631750) (lf 3457383) (lf 7674566195271317061658) (lf 963853893275631750)) (node (lf 93091568025196665124454420) (lf 1080958476085788716) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038939215052822) (lf 981902372551442516) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13577312604388730732592) (lf 5460875833932270125068) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 4228128795) (lf 1008901983103090734) (lf 8191327234213792120864) (lf 4228128795)) (node (lf 68723570810925) (lf 1080959575597416494) (lf 68723570810925) (lf 68723570810925)) (node (lf 1024085) (lf 9298194960918998990938) (lf 1024085) (lf 1024085)) (node (lf 7986798647) (lf 6493920524759159963662) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1351813) (lf 3326217) (lf 6789095454835348815892) (lf 1351813)) (node (lf 7046897705) (lf 138546787287045) (lf 7046897705) (lf 7046897705)) (node (lf 14564270279) (lf 963872580610506806) (lf 14564270279) (lf 14564270279)) (node (lf 57731273252903) (lf 1022418280415428628) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2214731791) (lf 3195205) (lf 7969687076654419230742) (lf 2214731791)) (node (lf 105015105872015) (lf 1135043453861691397) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192777) (lf 9298122885732774887482) (lf 62128917192777) (lf 62128917192777)) (node (lf 1663147) (lf 1022421580024102948) (lf 1663147) (lf 1663147))) (node (node (lf 12416393367) (lf 3539315) (lf 936833390257602586) (lf 12416393367)) (node (lf 34638441930775) (lf 9150593961442522431532) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804116066455) (lf 1080987063388209236) (lf 135804116066455) (lf 135804116066455)) (node (lf 974931) (lf 6493929530858903093260) (lf 974931) (lf 974931))) (node (node (lf 6375858199) (lf 1008905281503756340) (lf 1044925280483246116) (lf 6375858199)) (node (lf 17114325179) (lf 9298185929530488422446) (lf 17114325179) (lf 17114325179)) (node (lf 8523604059) (lf 9150666047623862812768) (lf 8523604059) (lf 8523604059)) (node (lf 16712130777) (lf 7231799294908138962958) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 79791760605869320014184452) (lf 3408159) (lf 8191075026037589147668) (lf 79791760605869320014184452)) (node (lf 3154468875) (lf 1135024762902249558) (lf 3154468875) (lf 3154468875)) (node (lf 13893198019) (lf 136347495596086) (lf 13893198019) (lf 13893198019)) (node (lf 9076870067985174806694) (lf 124804636573718) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879587985) (lf 3342673) (lf 747680005542428694) (lf 11879587985)) (node (lf 11879702701) (lf 9297942734051098345516) (lf 11879702701) (lf 11879702701)) (node (lf 8855446076609906933904) (lf 9298239979323086733370) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2072813) (lf 1044959919931719728) (lf 2072813) (lf 2072813))) (node (node (lf 6107389979) (lf 3359103) (lf 7674593220167616217120) (lf 6107389979)) (node (lf 94300641405253634983526424) (lf 8264952088618760306734) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 103972048137830297584074776) (lf 1135043453861691476) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056371) (lf 7674566187574735667212) (lf 2056371) (lf 2056371))) (node (node (lf 11476983971) (lf 117656804573238) (lf 7969930279830390702118) (lf 11476983971)) (node (lf 13356277955) (lf 1144013269854765108) (lf 13356277955) (lf 13356277955)) (node (lf 1144037465621479638) (lf 9298276032309361573990) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1040507) (lf 8191048001141289992206) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1006739467) (lf 3522861) (lf 7010555462912068419604) (lf 1006739467)) (node (lf 33538393350157) (lf 1135030259721961477) (lf 33538393350157) (lf 33538393350157)) (node (lf 129755929673868) (lf 1080987063388209206) (lf 129755929673868) (lf 129755929673868)) (node (lf 136904835916005) (lf 137999044542490) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1220629) (lf 3359067) (lf 7305766419586253045782) (lf 1220629)) (node (lf 12550840499) (lf 1135001672419295276) (lf 12550840499) (lf 12550840499)) (node (lf 48933972369477) (lf 8855401038958056620110) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175194319) (lf 1022431477373730878) (lf 16175194319) (lf 16175194319))) (node (node (lf 221205) (lf 1026915281966759980) (lf 855771894291857440) (lf 221205)) (node (lf 94905178124557991190806554) (lf 8043618181331607306286) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610245066907) (lf 8486529212276024311894) (lf 122610245066907) (lf 122610245066907)) (node (lf 16980582645) (lf 828739301277106188) (lf 16980582645) (lf 16980582645))) (node (node (lf 125905692598437) (lf 1080966174076698682) (lf 7969930285327948841008) (lf 125905692598437)) (node (lf 56630151028807) (lf 1135006070466052148) (lf 56630151028807) (lf 56630151028807)) (node (lf 15101321433) (lf 1022421578413490188) (lf 15101321433) (lf 15101321433)) (node (lf 17114783967) (lf 8191102044336818536462) (lf 17114783967) (lf 17114783967))))) (node (node (node (node (lf 1335435) (lf 1144052860462170336) (lf 8191327224318187470862) (lf 1335435)) (node (lf 1035923583082487942) (lf 119855693643860) (lf 8191291221909447508030) (lf 1035923583082487942)) (node (lf 5436416071) (lf 9298185932829023305780) (lf 5436416071) (lf 5436416071)) (node (lf 130307766132933) (lf 1022431474152505358) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 3154239499) (lf 3277113) (lf 8560226080294565445652) (lf 3154239499)) (node (lf 34637904994319) (lf 1117019160485757030) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405532684431) (lf 963872580610719802) (lf 131405532684431) (lf 131405532684431)) (node (lf 1958125) (lf 1022424878290599968) (lf 1958125) (lf 1958125))) (node (node (lf 1677910037) (lf 3391851) (lf 738675005310926874) (lf 1677910037)) (node (lf 134702591025317) (lf 8043744281021662281772) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881991) (lf 1080981565829988436) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175177961) (lf 7010402336126691033100) (lf 16175177961) (lf 16175177961))) (node (node (lf 6375612439) (lf 1080959577141149742) (lf 792723698397610020) (lf 6375612439)) (node (lf 1564735) (lf 8265105211006091182126) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 9372026973210245202010) (lf 69825498701915) (lf 69825498701915)) (node (lf 16712130775) (lf 7305577264003856629774) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 188423) (lf 3244303) (lf 7674539170375017906196) (lf 188423)) (node (lf 15637749927) (lf 139646433132549) (lf 15637749927) (lf 15637749927)) (node (lf 15638012101) (lf 1116994970222805046) (lf 15638012101) (lf 15638012101)) (node (lf 135805726957799) (lf 1022425976996937748) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 3288473613) (lf 3162439) (lf 6493974572352735019030) (lf 3288473613)) (node (lf 8781442908838841073806) (lf 1144050653250650117) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027448521) (lf 9150566947541339553850) (lf 14027448521) (lf 14027448521)) (node (lf 8389533805) (lf 1022418281623388198) (lf 8389533805) (lf 8389533805))) (node (node (lf 14563877013) (lf 3424633) (lf 7674701303260138422298) (lf 14563877013)) (node (lf 93696104730989123407855638) (lf 9150611975841031946284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076770979996205891734) (lf 1035953265466703956) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 679987) (lf 7674521151578461880332) (lf 679987) (lf 679987))) (node (node (lf 10551960982613844475918) (lf 1080962875541815348) (lf 792724797909237798) (lf 10551960982613844475918)) (node (lf 12819308721) (lf 9298239972726016966702) (lf 12819308721) (lf 12819308721)) (node (lf 8523604047) (lf 9372063005305799114848) (lf 8523604047) (lf 8523604047)) (node (lf 16712114409) (lf 8191029986742780477454) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 1646727) (lf 3178789) (lf 7010501419716539875348) (lf 1646727)) (node (lf 11611234467) (lf 1080983766396960858) (lf 11611234467) (lf 11611234467)) (node (lf 14698504331) (lf 1026938369496236086) (lf 14698504331) (lf 14698504331)) (node (lf 57731273498697) (lf 1022431474689376278) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1543675923) (lf 3359063) (lf 7674638250666331865110) (lf 1543675923)) (node (lf 16174686383) (lf 810742496564248620) (lf 16174686383) (lf 16174686383)) (node (lf 6107619411) (lf 9372080998813587701818) (lf 6107619411) (lf 6107619411)) (node (lf 7584211047) (lf 1022431476971077688) (lf 7584211047) (lf 7584211047))) (node (node (lf 102264984453258) (lf 3473791) (lf 6789194540624220913696) (lf 102264984453258)) (node (lf 12416622745) (lf 9297969756748374245422) (lf 12416622745) (lf 12416622745)) (node (lf 136903762043081) (lf 8412697199984778100822) (lf 136903762043081) (lf 136903762043081)) (node (lf 9224480056518695862450) (lf 6789140486433576091660) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1351717) (lf 125353251864630) (lf 8560118009296671146032) (lf 1351717)) (node (lf 8338874188302428700867) (lf 8043618184630142189620) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1843297) (lf 9372081028500401651824) (lf 1843297) (lf 1843297)) (node (lf 2089211) (lf 6789122473134578204686) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13624254603) (lf 3506479) (lf 7969822183543728963604) (lf 13624254603)) (node (lf 90673421238059478307651596) (lf 1144037459580928096) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535523106831) (lf 1035953265466703926) (lf 44535523106831) (lf 44535523106831)) (node (lf 136904835899561) (lf 1022425977399590938) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 810731505810817156) (lf 3539291) (lf 8560145016600784257046) (lf 810731505810817156)) (node (lf 12550824083) (lf 8264979109117012951084) (lf 12550824083) (lf 12550824083)) (node (lf 5973385285) (lf 8265123242996786741326) (lf 5973385285) (lf 5973385285)) (node (lf 16040911023) (lf 1130525565012131902) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214764557) (lf 1135001673023848492) (lf 1044923081459990560) (lf 2214764557)) (node (lf 1126004372998078634) (lf 8855274920576303972398) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1126021967331803290) (lf 9298239994716249522262) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16980549813) (lf 972854491232043020) (lf 16980549813) (lf 16980549813))) (node (node (lf 8412490009117514285188) (lf 1135009369000722439) (lf 7231979461982978293816) (lf 8412490009117514285188)) (node (lf 98531217785703672605851654) (lf 9150548929844295155764) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101321377) (lf 1022439170599796748) (lf 15101321377) (lf 15101321377)) (node (lf 17114833121) (lf 8191147080333092323342) (lf 17114833121) (lf 17114833121)))))) (node (node (node (node (node (lf 548875) (lf 2089201) (lf 855761998687207438) (lf 548875)) (node (lf 30239724216359) (lf 963883579015348302) (lf 936853181466918972) (lf 30239724216359)) (node (lf 118211393151171) (lf 9298140896832749518900) (lf 118211393151171) (lf 118211393151171)) (node (lf 827491) (lf 1022401787338113038) (lf 827491) (lf 827491))) (node (node (lf 13624369291) (lf 3391797) (lf 999880487445430292) (lf 13624369291)) (node (lf 130303739076749) (lf 1080989263955099748) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644899552838074382) (lf 1117019159478976566) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9150666052579047833768) (lf 1022439171539320858) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1237015) (lf 3375461) (lf 6051252716781923729434) (lf 1237015)) (node (lf 33538930286629) (lf 927836086876094508) (lf 33538930286629) (lf 33538930286629)) (node (lf 1761367) (lf 9150593980134220103758) (lf 1761367) (lf 1761367)) (node (lf 1974385) (lf 1022439174492110918) (lf 1974385) (lf 1974385))) (node (node (lf 499745) (lf 95666437537838) (lf 7674737335355692335136) (lf 499745)) (node (lf 33539064504365) (lf 8043708253324154880046) (lf 33539064504365) (lf 33539064504365)) (node (lf 794715) (lf 9150593986731289870426) (lf 794715) (lf 794715)) (node (lf 8121147495) (lf 7969930265536739541004) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 675621311992741908) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 123154362794068) (lf 8191291226307494019142) (lf 3825541159)) (node (lf 7047028805) (lf 9371981916323250487348) (lf 7047028805) (lf 7047028805)) (node (lf 134705543946405) (lf 1022399588717477908) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 783705509597364358) (lf 3473723) (lf 6493947550754970746902) (lf 783705509597364358)) (node (lf 91277957943849737030778894) (lf 1144040757645852679) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781650092566125297806) (lf 1080966172667183162) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1958115) (lf 1022435873407041568) (lf 1958115) (lf 1958115))) (node (node (lf 3825410069) (lf 3441009) (lf 792718200839471130) (lf 3825410069)) (node (lf 1098979476296319124) (lf 8265123224305089069100) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 135804250415255) (lf 1035947767908483156) (lf 135804250415255) (lf 135804250415255)) (node (lf 132506789224625) (lf 666609714691473420) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 4228079639) (lf 1144009971924451374) (lf 828752495416639524) (lf 4228079639)) (node (lf 69823216705583) (lf 9298140893534214635566) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510338127) (lf 9150612004428334268512) (lf 6510338127) (lf 6510338127)) (node (lf 2039929) (lf 5682272792713718054926) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1368199) (lf 3326229) (lf 6493974571253223391252) (lf 1368199)) (node (lf 15637815465) (lf 1008923973201428566) (lf 15637815465) (lf 15637815465)) (node (lf 5302214723) (lf 1026933971449659446) (lf 5302214723) (lf 5302214723)) (node (lf 128108608413863) (lf 1022401787874983958) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9731956877) (lf 3342663) (lf 7305631311597431685142) (lf 9731956877)) (node (lf 26941189365777) (lf 1144052852743716988) (lf 26941189365777) (lf 26941189365777)) (node (lf 15101206729) (lf 8855446063959214129210) (lf 15101206729) (lf 15101206729)) (node (lf 16175177957) (lf 1022435873809694758) (lf 16175177957) (lf 16175177957))) (node (node (lf 1269787) (lf 3219847) (lf 7969930273233320935450) (lf 1269787)) (node (lf 31339772813337) (lf 9298239971626505338924) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526426882133) (lf 1080990361923141716) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007251) (lf 7010456379322219577356) (lf 2007251) (lf 2007251))) (node (node (lf 794657) (lf 1144013270325116980) (lf 7674674288259443916838) (lf 794657)) (node (lf 12416589985) (lf 837768490630168628) (lf 12416589985) (lf 12416589985)) (node (lf 140202833862871) (lf 9298240002412830916708) (lf 140202833862871) (lf 140202833862871)) (node (lf 136905641107641) (lf 6789095451536813932558) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1253521) (lf 3162407) (lf 8560027921910960783380) (lf 1253521)) (node (lf 11745452171) (lf 1035951068658057312) (lf 11745452171) (lf 11745452171)) (node (lf 14027366541) (lf 1008926169741606966) (lf 14027366541) (lf 14027366541)) (node (lf 66528037642341) (lf 1022405086678351898) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14161191059) (lf 3539287) (lf 7969822184643240591382) (lf 14161191059)) (node (lf 1466419) (lf 9150395803058917769260) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 1117005965339295822) (lf 14698602707) (lf 14698602707)) (node (lf 7449927759) (lf 124807857881148) (lf 7449927759) (lf 7449927759))) (node (node (lf 981886983751221386) (lf 810742499852582956) (lf 8191147090228696973344) (lf 981886983751221386)) (node (lf 1116994424494424216) (lf 1008901980485500974) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1117012018962432152) (lf 9371927891819419615318) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8121131061) (lf 7010510422517748121612) (lf 8121131061) (lf 8121131061))) (node (node (lf 88255274414891845003001860) (lf 138547525812278) (lf 972874282441343024) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 9298086853637220974644) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332690018337) (lf 1022401787203895308) (lf 53332690018337) (lf 53332690018337)) (node (lf 139105000128748) (lf 7969714093854136991758) (lf 139105000128748) (lf 139105000128748))))) (node (node (node (node (lf 1204357) (lf 16980517089) (lf 7674701296663068655630) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 1080977169192976462) (lf 1044943972181000252) (lf 88858040197222780681601030)) (node (lf 7896134315035445444742) (lf 8855446060660679245876) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859779) (lf 1022407284896333838) (lf 1859779) (lf 1859779))) (node (node (lf 9731940491) (lf 3359031) (lf 7969849205141493235732) (lf 9731940491)) (node (lf 1062946280693907596) (lf 1144039658134208517) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912858267791) (lf 1135043453861691446) (lf 114912858267791) (lf 114912858267791)) (node (lf 909411) (lf 1022408385615937568) (lf 909411) (lf 909411))) (node (node (lf 84023517546404981246148614) (lf 3359079) (lf 7010483408616565243930) (lf 84023517546404981246148614)) (node (lf 93091568025198314593337380) (lf 981879282807242796) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 9372026966613175435342) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577312605488510992432) (lf 1044959922079203408) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 499725) (lf 95666572001326) (lf 7969930276531855818784) (lf 499725)) (node (lf 68723570860077) (lf 981880382318870574) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389402709) (lf 9150612001129799385178) (lf 8389402709) (lf 8389402709)) (node (lf 8523800663) (lf 5903624714399380570126) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 565253) (lf 3227913) (lf 8191029990041315360788) (lf 565253)) (node (lf 7046766629) (lf 131950455947348) (lf 8560262142076933308496) (lf 7046766629)) (node (lf 99135754527527676485877828) (lf 9372062981116543303732) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9003056068993060733092) (lf 1022407285298987028) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 927837190347636870) (lf 3350935) (lf 7231817313704694988822) (lf 927837190347636870)) (node (lf 97318524477583) (lf 1135039056553410672) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750412361) (lf 8043744288718243676218) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859787) (lf 1022408385884373028) (lf 1859787) (lf 1859787))) (node (node (lf 5973155865) (lf 3391859) (lf 7010591495007622332442) (lf 5973155865)) (node (lf 31339772796967) (lf 9371927868729675431980) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804653068487) (lf 1144034160575987796) (lf 135804653068487) (lf 135804653068487)) (node (lf 958547) (lf 8559955859918876213260) (lf 958547) (lf 958547))) (node (node (lf 6375858203) (lf 98965106884660) (lf 855774093315112996) (lf 6375858203)) (node (lf 8523341879) (lf 9150593962542034059310) (lf 8523341879) (lf 8523341879)) (node (lf 6376087639) (lf 9150621011627589025888) (lf 6376087639) (lf 6376087639)) (node (lf 13872496543863466033208) (lf 6789077437138304417806) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 598033) (lf 3277079) (lf 7305631310497920057364) (lf 598033)) (node (lf 3959791659) (lf 1135024762163740677) (lf 3959791659) (lf 3959791659)) (node (lf 1663171) (lf 123151745450038) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266394278) (lf 1022407285433204758) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10805715085) (lf 3178833) (lf 8560009908611962896406) (lf 10805715085)) (node (lf 11215841098488869093392) (lf 6862972516317008347180) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16174948497) (lf 9298185936127558189114) (lf 16174948497) (lf 16174948497)) (node (lf 16980484325) (lf 138000520937520) (lf 16980484325) (lf 16980484325))) (node (node (lf 745499) (lf 3441021) (lf 6789149504627947126816) (lf 745499)) (node (lf 66524279119913) (lf 810743594062610478) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526426865689) (lf 1117024657037197396) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023635) (lf 6789122472035066576908) (lf 2023635) (lf 2023635))) (node (node (lf 11208532131) (lf 8926167094) (lf 999890383050080294) (lf 11208532131)) (node (lf 104465954111648) (lf 1026919677798301748) (lf 104465954111648) (lf 104465954111648)) (node (lf 140202699612367) (lf 9372081021903331885156) (lf 140202699612367) (lf 140202699612367)) (node (lf 136904835801273) (lf 7305604285601620901902) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1646745) (lf 3391789) (lf 7010510426915794632724) (lf 1646745)) (node (lf 1417261) (lf 1117015861816655968) (lf 1417261) (lf 1417261)) (node (lf 114362766885004) (lf 1135026961187029046) (lf 114362766885004) (lf 114362766885004)) (node (lf 108807751456828358694338600) (lf 1022413882771505178) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 12013756563) (lf 3277145) (lf 972859988790181910) (lf 12013756563)) (node (lf 3691405347) (lf 94563637575724) (lf 3691405347) (lf 3691405347)) (node (lf 14698569875) (lf 8265105228598277226574) (lf 14698569875) (lf 14698569875)) (node (lf 7449731119) (lf 138003608223804) (lf 7449731119) (lf 7449731119))) (node (node (lf 270363) (lf 94567060373548) (lf 7969822190140798730272) (lf 270363)) (node (lf 94905178124558541550665754) (lf 7600896323561772761134) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6376087627) (lf 9150593984532266614870) (lf 6376087627) (lf 6376087627)) (node (lf 7852564565) (lf 7969786150348663422988) (lf 7852564565) (lf 7852564565))) (node (node (lf 125905692565667) (lf 981886982274367546) (lf 7969849220534656024624) (lf 125905692565667)) (node (lf 15369576645) (lf 1026919677798547508) (lf 15369576645) (lf 15369576645)) (node (lf 6510223393) (lf 1022413881831981068) (lf 6510223393) (lf 6510223393)) (node (lf 14093884496544902398014) (lf 6494001589552452780046) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1335431) (lf 2040049) (lf 8191246159524894654478) (lf 1335431)) (node (lf 783718705347707014) (lf 1135020364855738446) (lf 1044957166320730172) (lf 783718705347707014)) (node (lf 8486466157489704943750) (lf 8486529193584326639668) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598678076773038304280644) (lf 124804099702798) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1171471) (lf 3522871) (lf 8191246162823429537812) (lf 1171471)) (node (lf 26941189349391) (lf 1080990363332509798) (lf 26941189349391) (lf 26941189349391)) (node (lf 122609439694991) (lf 8043708259921224646714) (lf 122609439694991) (lf 122609439694991)) (node (lf 811051) (lf 137999447195680) (lf 811051) (lf 811051))) (node (node (lf 117657945956486) (lf 3211625) (lf 7969714100451206758426) (lf 117657945956486)) (node (lf 101716973740197) (lf 1116987273641623596) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038389123694614) (lf 1008923970718318676) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16175194345) (lf 5903597691702104670220) (lf 16175194345) (lf 16175194345))) (node (node (lf 6375612443) (lf 1026916381478387758) (lf 8560262115688654241824) (lf 6375612443)) (node (lf 8389107765) (lf 1116988373153251374) (lf 8389107765) (lf 8389107765)) (node (lf 1826911) (lf 9371981937213971415130) (lf 1826911) (lf 1826911)) (node (lf 7986667575) (lf 6789068429939049660430) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1613957) (lf 3195149) (lf 693635710502256660) (lf 1613957)) (node (lf 11342766245) (lf 138547391594580) (lf 11342766245) (lf 11342766245)) (node (lf 15638012103) (lf 981886979388424246) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563847118798918) (lf 124804502355988) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3288473615) (lf 3260741) (lf 8191048005539336503318) (lf 3288473615)) (node (lf 131403384938639) (lf 1135043454465704056) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396644407632502259728) (lf 9371909862027747311674) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9224444023323630321834) (lf 1022431475628900388) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14563877015) (lf 3252619) (lf 972862187813437466) (lf 14563877015)) (node (lf 31339772698647) (lf 9298167914032467279916) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571270) (lf 1117015860944044116) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974899) (lf 6789077436038792790028) (lf 974899) (lf 974899))) (node (node (lf 6375858191) (lf 1008905279020367879) (lf 7969849213937586257956) (lf 6375858191)) (node (lf 17114325167) (lf 9371972905825460846638) (lf 17114325167) (lf 17114325167)) (node (lf 69825364418639) (lf 9298240000213807661152) (lf 69825364418639) (lf 69825364418639)) (node (lf 16712130745) (lf 7305586271203111387150) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1187975) (lf 3440927) (lf 8560009907512451268628) (lf 1187975)) (node (lf 3959775267) (lf 1144031962157006934) (lf 3959775267) (lf 3959775267)) (node (lf 14698537163) (lf 138546787287094) (lf 14698537163) (lf 14698537163)) (node (lf 1908841) (lf 1130507970141470742) (lf 1908841) (lf 1908841))) (node (node (lf 14027071633) (lf 3162451) (lf 7674593214670058078230) (lf 14027071633)) (node (lf 132503030849709) (lf 9371729710346070769708) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728595) (lf 9372026955618059157562) (lf 1728595) (lf 1728595)) (node (lf 16980484269) (lf 124806918275128) (lf 16980484269) (lf 16980484269))) (node (node (lf 50031738707979) (lf 3383707) (lf 7969741125347505913888) (lf 50031738707979)) (node (lf 11511308765289750265880) (lf 8412526041208705155118) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103972048137830297449857048) (lf 1144050653250650196) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1859795) (lf 7969714092754625363980) (lf 1859795) (lf 1859795))) (node (node (lf 12013854883) (lf 119855693643830) (lf 828759092486406192) (lf 12013854883)) (node (lf 14161584323) (lf 7600896326860307644468) (lf 14161584323) (lf 14161584323)) (node (lf 1144037465621479630) (lf 9372063008604333998182) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 1007707) (lf 8559982882616152113166) (lf 1007707) (lf 1007707)))) (node (node (node (lf 9597722763) (lf 3359023) (lf 8191147083631627206676) (lf 9597722763)) (node (lf 33538124849165) (lf 1135030260326170720) (lf 33538124849165) (lf 33538124849165)) (node (lf 129756332327052) (lf 1117015860944044086) (lf 129756332327052) (lf 129756332327052)) (node (lf 128108608659625) (lf 1022421579353014298) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 5704687637) (lf 3391835) (lf 7674701301061115166742) (lf 5704687637)) (node (lf 12148170915) (lf 1144008871808253996) (lf 12148170915) (lf 12148170915)) (node (lf 48933972369429) (lf 9150548944137946316878) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175194287) (lf 972881979761164350) (lf 16175194287) (lf 16175194287))) (node (node (lf 4093861901) (lf 1080958477495304236) (lf 936836688792485920) (lf 4093861901)) (node (lf 105015911276699) (lf 8264979110216524578862) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245001371) (lf 9298185951520720978006) (lf 122610245001371) (lf 122610245001371)) (node (lf 16712114405) (lf 7231952416195958210572) (lf 16712114405) (lf 16712114405))) (node (node (lf 125906229469349) (lf 1116994971095728186) (lf 8191291214212866113584) (lf 125906229469349)) (node (lf 47834057990211) (lf 1144013269855010868) (lf 47834057990211) (lf 47834057990211)) (node (lf 123710025179297) (lf 1022424876948422668) (lf 123710025179297) (lf 123710025179297)) (node (lf 17114718431) (lf 792711603769704462) (lf 17114718431) (lf 17114718431))))) (node (node (node (node (lf 1597579) (lf 3162371) (lf 8560289127390813863950) (lf 1597579)) (node (lf 1035923583015338118) (lf 119855827861588) (lf 8191327250706466537534) (lf 1035923583015338118)) (node (lf 5973286983) (lf 9371972909123995729972) (lf 5973286983) (lf 5973286983)) (node (lf 130307766132901) (lf 1022435872199081998) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5301985295) (lf 3309881) (lf 8191327227616722354196) (lf 5301985295)) (node (lf 34637770711055) (lf 1135033558861054054) (lf 34637770711055) (lf 34637770711055)) (node (lf 131406606491791) (lf 981886979388637242) (lf 131406606491791) (lf 131406606491791)) (node (lf 1941731) (lf 1022425977802244128) (lf 1941731) (lf 1941731))) (node (node (lf 2214797335) (lf 3457387) (lf 747682204565684250) (lf 2214797335)) (node (lf 134702591025301) (lf 8265105209906579554348) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804653084887) (lf 1117010363385823316) (lf 135804653084887) (lf 135804653084887)) (node (lf 16175177937) (lf 7969633027961332547596) (lf 16175177937) (lf 16175177937))) (node (node (lf 4228128783) (lf 1116988374025961518) (lf 7010555471708161441828) (lf 4228128783)) (node (lf 34638576148527) (lf 9298122879135705120814) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510338139) (lf 9298276025712291807322) (lf 6510338139) (lf 6510338139)) (node (lf 17114783975) (lf 7674512145478718750734) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 319495) (lf 3178773) (lf 8191048004439824875540) (lf 319495)) (node (lf 11879653541) (lf 139646903238740) (lf 11879653541) (lf 11879653541)) (node (lf 14564335817) (lf 1135009369000722486) (lf 14564335817) (lf 14564335817)) (node (lf 131407277777095) (lf 1022431474555158548) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5435957261) (lf 3211591) (lf 6789122477532624715798) (lf 5435957261)) (node (lf 8781505959783715651726) (lf 1144050653720461432) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15101206735) (lf 9298140900131284402234) (lf 15101206735) (lf 15101206735)) (node (lf 7584194605) (lf 124805710315558) (lf 7584194605) (lf 7584194605))) (node (node (lf 12416458905) (lf 3449251) (lf 7969849208440028119066) (lf 12416458905)) (node (lf 93696104730989123407757334) (lf 9298185928430976794668) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061472918) (lf 1080989262411497556) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 111830139851395718072385586) (lf 8191029985643268849676) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10551960982613441822734) (lf 1116991672560844852) (lf 8191147093527231856678) (lf 10551960982613441822734)) (node (lf 12819308705) (lf 9372026949020989390894) (lf 12819308705) (lf 12819308705)) (node (lf 123710025195735) (lf 9372081019704308629600) (lf 123710025195735) (lf 123710025195735)) (node (lf 16712114393) (lf 8559964868217642598414) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 1187973) (lf 3195173) (lf 7231862348601457147924) (lf 1187973)) (node (lf 12550774955) (lf 1135026961791287386) (lf 12550774955) (lf 12550774955)) (node (lf 14027415749) (lf 1035945568885194806) (lf 14027415749) (lf 14027415749)) (node (lf 57731273498665) (lf 972859989528608790) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 3422724115) (lf 3408215) (lf 8191147084731138834454) (lf 3422724115)) (node (lf 11879686313) (lf 8043591158634331406380) (lf 11879686313) (lf 11879686313)) (node (lf 5839151171) (lf 963883575726997582) (lf 5839151171) (lf 5839151171)) (node (lf 8523751535) (lf 1044959920468590648) (lf 8523751535) (lf 8523751535))) (node (node (lf 119857170497674) (lf 3506559) (lf 792721499374354464) (lf 119857170497674)) (node (lf 16711622837) (lf 9371756733043346669614) (lf 16711622837) (lf 16711622837)) (node (lf 136903762043033) (lf 8486484176279750525014) (lf 136903762043033) (lf 136903762043033)) (node (lf 2007157) (lf 738667308729532428) (lf 2007157) (lf 2007157))) (node (node (lf 55528894308389) (lf 126452763508790) (lf 855780690384879664) (lf 55528894308389)) (node (lf 1613893) (lf 8264979113515059462196) (lf 1613893) (lf 1613893)) (node (lf 6510338137) (lf 9372081032898448162936) (lf 6510338137) (lf 6510338137)) (node (lf 2056411) (lf 720654009731645454) (lf 2056411) (lf 2056411)))) (node (node (node (lf 10403045515) (lf 3211569) (lf 8560117993903508357140) (lf 10403045515)) (node (lf 97318390292621) (lf 1144037459715145824) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232238784527) (lf 1080989262411497526) (lf 52232238784527) (lf 52232238784527)) (node (lf 9150666052579048063176) (lf 1022431474957811738) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 83572884127876) (lf 3318163) (lf 8191246163922941165590) (lf 83572884127876)) (node (lf 837768498751226002) (lf 8855274919476792344620) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5973385237) (lf 9150566958536455831630) (lf 5973385237) (lf 5973385237)) (node (lf 17114718415) (lf 1044959920871243838) (lf 17114718415) (lf 17114718415))) (node (node (lf 4093911061) (lf 1135001673158066220) (lf 7674701306558673305632) (lf 4093911061)) (node (lf 1126004372998078618) (lf 9150422825756193669166) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1126020317460381850) (lf 9372026971011221946454) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16443547829) (lf 999876089398919180) (lf 16443547829) (lf 16443547829))) (node (node (lf 8412526037914533249156) (lf 1135009369739460666) (lf 7674701319752812838968) (lf 8412526037914533249156)) (node (lf 98531217821732469624815622) (lf 9298122882434240004148) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101272273) (lf 1044959917515800588) (lf 15101272273) (lf 15101272273)) (node (lf 2089213) (lf 828740400788733966) (lf 2089213) (lf 2089213)))))))
set_option maxRecDepth 524288 in
private def p38866 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe8c1d38b6aa72b0e3c1c58966a727035c039539190be20b29c7d24f112120c602a883111dd23b6476893711a5218649b8860952b2a4454a807282c7050c039416182c6006c0b0538d85ae4e2e37b82be91570dc44558572a713139c1ed840ea70f08ac0f153858fbe1bfc22b87fb0e9e15e29c1d36b0afe1adc27784ed04c20974013538185fa0bec98f48ab915622c447e537f8fb20e8c48153698f2e4da29bec24f04ae078a470c93f11c1233648288cca6f722c4455537985aa0aea9bbc2d5057d24564958914a5eb1f641d192f492ab1f6417683a106d91fb64aa88a10faa1fb439b836ca6eb49ec4a453738e1e0b1415d5371a6261ada98cc7e107721c0435b857708ba116c98c8384a5f7182497d536f8f1a1b943f5536d819602a298cc2fb26314dae35787570afd4da60868340a6cf0fe431b536582de060481c5363898212929b0c44d08d94d7e21e8072a46b1f849198383246a0bec17e9324a6bb20c402a52338fc21ad4134826b2465226e49b889a913f23fc44f535b89ba144a9acc6470d09247e36f87ea8d37247c34d53578d9a4cd622b9334a6ab1bdc35b53218fc21d6c17d82fd264216024a5c4ed004d2096412894a905320a44a487e4a6a71f8413283b307014d4613286b6a69f0bec17e931f0d6d4cce99988e0a69b1f8413283b90e020df43a887fa91eb255c47a52778fc2056c22e927726951fc63ea87f0a6971f84135815b07054d26035934780de072a9a2c6eb0fe149ae3f0926aa6871bd495f5341813e404a481c7910fdd209e4138902a5bf015496f8358a67f03a408c533d8dbe4a1a99dc7e9103915962a285128ac315840378564a6731f841da87fa8a7f025c25345398a7e1d3c29c53378dda1f543c883ad0fd94cd637a86b6a66724fc4ad445588b2115401352ef88ae4bba998c7d50f1a1b943f6463b8c1218ea997c60d0df610343d18654a65b1134985532b847a08dc31553298c1a184410c491b9052246c34d48fb904e23ea993c94d11ed4c9622e9320a647021c0ac932188b6009a3f3c6d30fc21dec3f3531f88a6113c013531d8046057a98dc6d705154c6617e8026a62f30444098c2ca62b196431c49139226256a989c60f0c22009a988c78f0b6e1faa987d23712454c3635f92fd0e1e21dc4ab8922a6171b6495f530987860a2a983c6df260b1f543f653038c161b4c95f5301a5d2255297fc63910f321e4489c93f12254bf612682c905414bee1fc863aa5f312b438852f78fe64b9415052f585da0db214bc68d0d321c4414b8482a5e7094c1768374a5e31aac3548578a5df139c2bc47eb8faa1faa976c4e70a814bae05780ad00fe0324065916121b6064489452e992ae2522973c7d50fe64b94152487b925621ea972c87b12562572089c0af015a006c0338112a5c7085c37e821aa5c3011c10b86fd252d0d5e1ab805525bf2274418c92110614b761ea8410865b00d411b81cf03fd0c8e191874906594b6e273857aa5b3039c072875ca5af0bd41be52d580661de408251898ea21d6c29b45198a32147c3ae5187a30e462420e918ea5a74b4c8cb842b231d4b4e21684292325461e20f8429230d4aae323843725554b460e781fd03f64b3e3bf8326a59b073c0fe52cb864e0c8c3bc877f04861a12964c04907b2113420752c7871e490a962d2bf0d6e1f7c0b352c3847208dc14552c18da21b2c3414417882e125420a8413091a0f542364495886210cc2364417892a105a95fc7e104be1ada95cc14308864ae295ec6fb2577113435b52ab808e4aaa95cc047047601ca07ec0e301f94ade0ae815f06f24ad62bb86b6a567038c09d80fca5631f7c04a92af84b61b64956c4510d6d4aae10d802508254aa629785290eb94a9e219848d09a94a96024843700e54a8e1b3867503fd4a860ae816301e21f7c3ae529f81e200c407f529d8c1a1f743cf875ca537025436c828aa53311043e587230d0d0256018809490bf251c42f5293808e4a4a94bc237252d0f1e1df83c723bd4a5e02381cf04350ab61569290a52b011c11d9293843600440395291808e08e410e48bd928a22f2947c375037e228e451894d10a94a361d2928b813e06ea944c36306ca01ca943c7d50f220ebc3f95285888201ca941c931127e2292940c0e1020549563ef85c124a949fe3ea83a924ca49443f9527d8e0612aa93dc957114149e63ea82ed0f220dd492887eca4ef1d6c2c046818d02160293ac5911a8d49ce3f0825f070149c636b828ea48b181c3b886c3248949be17a832aa4db182c314526b86fe0e043a486a50fcd49a63ef84510afd499e3ed86d508a21f9c3a3857ea4cb1f541d4814d071a093c1b8526387260784930c0f720b5497e1af8326a4bb05541ba525ba46e240292cc10d0371495e1f68026a4971f7c925525588ae15e2929c7df09ce172c22b8580a49b1db436283950fc9490e3ea924d1052252492188a3104a25643f787f10e5a1a2c3f2524386de1cc4921525192b2493e4a688a2a49b1f54450895506de1cdc3f7524b89ce115c2e58578a4930bac1b652478fb61f9a922c1e10c35490e1b8868d0fc9490621e8686a47f1f54376824d0fda247634d8959129a247291ec2ed06e548ee17d821aa4730f54218877707e148de4ab8954a46b15fc3ad8382a46715fc340c4ed09de009a20bc3d9082d19fe33f80710d01) (ReplayFast.packedGroup 6 0x4b463ef9382a547099498c48ab8fb222aa14bc6ef052d4a3e3ea92f6a4f30904951525d8fb24a3a924c04327e93936009939c9c0b3814726523d85924c324abc6ed25cd1a063ef8680929b00d4968494787564fb24a2c60925fd24fe3c99366882f012420b493d8fb2497249bc3a324f124d63ea93f88913182424449338faa4f92155c7e1055522860bf88a0925b1f6492446378c1218da495c6cd278524a63ce93dc924300b49be4919805a4e1a487c6e325f9044e022811292170e7c97949038faa240a1b8c7d906e1185e303861683cb00b40f241e7805a079a0f1c02d03c50f9601783e487c700bc1f143e7805e0f9a046c0290119043e01e810e81f300ac07c40a180760282108c03f0421084e01f8212841f00fc10743e9805e0fa20f4c02d03d1085601f821492131f6491e43fd80820ff21ffc04107fd0fee02083fa8803010420047ef8faa1fba31cc6090c7121be4a6886e91b3253446c4905929a2422419c957106523764ab890e9187255c46e488f92ae223a429c95710a522de49088b690c7248443148c19242230a426c9371099210e49b8842916324dc46048979162225a446c8b1111921d6458887490b722c442d48e5920a239242cc90510b11a6e495869a91ff24ac49448f3927e24f2444c93f1111236e49f88da917724fc48548af915e22ea46bc8af11e5235645788d4918f22bc46348c991fe2462441c8ff110521ae47f886a90cb23fc4324821928e208245ac947116922b64a388ac89cb2514272481f928a207a433c94510cd1cfe49a873e906b24cc39f4833925a1cfa272c8d709c910be464842e80ab20d402a482d90660152415c82d00a9208e41580548017208c00548219042002a98ac6dd0c124c529a2c5b5075205541b7873d0faa0dc434c87370d261f5c4ac88f7929a23dc2b947f38faa4d121b6c7d906d90dd63ec837486df1f641b743738fb20dca3ebc7d50fe515ce3eb85728c33181c30c461b8c0e186a1ecc04907b14f7e30793dea73f01149cf53ad8ef24eb29b6c04326d919e63068678a7b713049ed53bb8d964eea9c4c04927114bbe3ef92eea71b096c9c653858b9e4e12970c23725c14b8e02392e2a657182c99552dd80924b7298dc25f26354cfe022933ea6231bac98852db8fbe4b6a96bc7e125ad4b3611b92cca56700cc95952ab847a4aaa07ec03301f94a661249298842f011c10b4219808e086210dc0470435087e023821e88270124209441180921042207c049081d105602484148ff71f743fd421d808e08720fec03503f948ee023923a8afb1f7c2be457b8fbe15ea1c2c7e1070916063ef85808af31f7c2bc457f8fbe15fa0edc61103b50f7630783dc820700cc08140ff806603fa055c043015502be02180ae8cab183432a528180664a0208ac045022904660228118822f011408b40ad808602b2053c043014d02a602180a8820300cc0804111808a0442082c033020918ae305862a8c5f182c31746538c1a194a328c60d0ca1193e306864e8c9b183432641fb806a07ea101c035040507fe01a81fe840300d410043f1806e0fc21bec7e106f90dfe3f0837e87031f841c043838fc20e0a926c7d3249918b6305862c8c63182c31853d1806a4f42314c6c70c514dae3ef936aa653011c9945239806e48e29fcc3b10b764f9240fc81f00154fde0628356a7eb029c040808381061ada9f9c6b104d609a43ae84e989d213ac01353f1a37a475c19b90d889131b9431c43d989120f6420853ef8086011c15e53ed8dda16f404f928727d74b9415353e98d86078413c53e78b5216d46c453e58dd21e343f953e3a7c616942d08cf8a7c734242db8d70a7c31bb43728bb8a73b007c22c939ca7bf10d421d83dca7bb157c29e53db8dea4f6622684a6a7af157c29c53d58302061479653d3a0a23e3c23e904ea7a3016c00b81fea79f3d4c0c5904ca223426c7d1847d212d4316809921d08fa48627f1cfe3218a069488853cd802600540af53cb86be0c8a414c7d310514f262ca8a3ea78b1824374879527894f1e2ca89cea7830e9c9e053c5841a18e29e1c2e305254f0637687ed8fa61fb29dfc12706ad21e643c82a0a77b1da436087e58fa61f92449c10d127e224c19e4873925621ca9ddc031006e132c23b52e982e2399a924c25324911fb63f292e90fd9232e49588caa77316b43f553b791423d440b8910c914305a40be8f44905320a445053ad806600d49d653b585fe1d729d9c7d904a60e7c1b6490d861e2434495888a90e3242c49f8870a3fb21ec453508ba1160c2c8fe5283a5061cfa97fc6e90f2a083497f82a490ef255c43b53b183c23aca9d7c2231d910aae15582b1070919e6378864e8c53182c3bb86790c514eb61af8328a75724ac48653a980760ec405046378dca18da417c937105e01529c8c0552722078a9d3c90b127e253a702d3a71c46382429881911c094e9e0cc81931c9214c47444e4d9d5639a47068531034a3932424c945109124be4a6892f0e7d4e9623e88418a1e281a2d5c9471081166e575838b160916662d585990b36167467d45aba74a342c2d58d72a74b16b42d88ceea74733f42db8d5aa74316842d28ceca73f04dc088539d882612aa269c4d300e54e6e17582ed17a54e6649f889292631dc4468c93f12621cfa443c94d110d20ee4a2883a906f23444a38836a72f)) (q (ReplayFast.packedGroup 6 0xa3c0f68261004d56a647f870eab4f1d3c3e855a58eda0e2c3f255a3a61e1faaad0c1dd0515528636994a0a7e71f849f9559fa61e1c3293ad2751b592c9e593959f161e161458c559f8b06163c5964b2796222c9c2c48b36ab3b4b64ac554f78826103c96494f6ab370454accc0ed01d61d72acbc077018e0254a9c80a72b2b11343819572ab270084a2c5591841e208aac7c50101ba03e223bc4770d4611baac6c2fb04d20e0aac5c13901fd084631a8210ab131b4c31552bb87e21b4495d420f90ce083c14a80a6ab0f00a405f8822893b18fc24e84108a47190c2918412ab0b1a9435a8472ab0704fc064935e83bf077c1f355818efe18c2abfc8c710a155f628084a987a20f8a251c4a3095155ee37c87faaaf301b42b4557781a613529ecc6ff27b155d634e86ab08e555ce36c94c8aae301c403484d4aadf1f3c34352f381d24e7a12ac421105d0946215870b05420a94128825501724bcaab6c6a30d6a0a2aab5c35b079d55a636b95678efa491aab2c46108d21adaab1c22d005a00f4090935caac3092422187cf0d11557e09480dd0a1e043aaaec48f0155556e2b184bf081d5566077875caaaf074c0ff43218486008496c83212aab188c0ff5553846e085aaa8c6250d11553e2928114aa9b17fc2b5554b81c603faaa4c7cf06cd551e31283f0aa8b02140af554387aa4bdc33a83f0aa831c8c26a553f80ea0282a9ec62107e154ee0bc8f52aa7301dc06380a88e671ccc39d9537a60a54d6928836caa6708fc0ff553188aa53daa97c24103f94d7e01b935eaa5b139c29d48d991b224eaa95d07320b609cc793552991e61eb2a93c4dd09b234b2a92c83312714e9e9d38616aa4702dc05a9162aa43030c05c8fda9e1f10a47874ec79e0a3b1c31a8f12aa3f2194416551d9b7a196c6d5551b8d8a1dac3f255198f1a4cc44898636a5ef10c497b551784ba1adaa8ac8f312b5544e0e681e2aa230a0c0fe550f8ef654361f8846caa1749b4a0d92f6aa1300dc018847086e30e94129928d11460dc2a83c20d128d541609e8104aa0705042b1950180d6072aa7fc749070553f617e8382a9f704cc08b54f9819202b2a7bc6fb0d6d53d603c815ea9e701fc0af54f1834a3f82a77c4d9295153b61328384a9d71e143f754e981e213c400f815e9af7539c68e854d1af5539e2a485451a9d20de41b808ca9cb03a408a54e385d20cf2a69c24d291923ee47e88fb26f6257ca69528f8dda4a3aa70c1dd0c31537e37d87a3081a1932a6ec1e10ee21862a6dc3af1205536617488d0a9af1a641ba54d587621fbaa69c3a90fe21fbc349873706e9533e1d894cea9a30e2c49654cf8dda1fc2a66c7bd0c9924f61d282531279532e12d82bea993096c35b4b3b8d821b1459d54c78e020ee43fd54c583f20caaa61d2a909494fce17a93f325ad530622486ef090d52fe30983e4a68350149a054bd841a4da2a5dc4550d6d52e6440889b06b1500e3bf9402a96f4fcc1c154b58f461d72a59c44d28731beca1c54b18efe49b2a57c777285952b603b8026a8af1c04a2b549d8dca52744ad9286a9270ecca4954ab8dd64a1aa54c10d294f151c289547f85da51faa52c3ab2919528e17a8382a94307e4315549f92264f12a4ec6090f2a2342a4dc2f506fd52661d08cd6a92f09ac1c054958cae193aa49c26525ad524608690f8a91f23cc3d7548d813e1bbc151548b8322065487c5489821a152487c548782324cfc075837ea90b0bb49b4548380e201b42b55481821a1e5c2b2c4d90ac951fe1748be0a4bf1de492f547d8d6a0a3a9adc10d0f2e4d6aa3dc449013e1bbc241547985da0dbaa3bc137022d51d61d583a116f951cea398c2b07123352a39c39707222f82a38c6d103f951be22685d2a8db01a403681caa8d7195c3155469a8d20e5c1c98b46a8d330ac1cc8ae4a8cf08348e65465827e072c0348366a6e3056c0ac837926e1518e1e1837ca8c305341b7545f85ea0c9aa06d40d0ff5516e2ff945b28bb440c0cc901ca8b7180c2ff9194a8b304cc0885457876e1feaa2ac1f928a71b4c318545180ce15aaa27c3b52881513636883f0a85f5134409942f1915513663a859118a5512e1278370a8931c0c35b544784be0df2a22c2f50eb9510e04080aea883097c96b543f80f60252a1ec1ed051550ee2288578a85b1e6ca165439881a1282a1bc3b3280d4cce9998512916322c4469542d8cea1934329869d0dfa4caca168216a86b195c2a187aaa8674c043f254318dfa1932a17c59518a550b60e7862aa8570f5420748e58fca4dd41b7483591ca20d2a14c6f90f3e19543269427847a1a22a12c1110a79508e11e8216a8430f8c4578054a83f1eaca0ec8dd1271506e36883ef24d950661a18324a82f01fc0535415904a24eaa09c0e9282304d4088540f84921a1aa06c6ad0701502e15f82c104c6086aa04c8831059501e132837ca80b01fc05742d1905a220c168540383f20c92a00c07f01514ffe074815ca7fb12fc22684a0a7f70b6c16c8072a7f3115c2bc53f5819a02b29f6c0d703954f9628e856886af08c41ab53dd848e1a0a9e1c2e105be01ca9cec0e902214e1e3b2854d0f554e0e416888305a54df629c853709d604429b3c4e70af14c662a487aaa61b094c1ba52ff848e1a1a97ec0cb0159128e35584a2a5ef0f5420952f3903e208a973c5470f55) (q (ReplayFast.packedGroup 6 0x22dcabe56f5843646f2b79c199032643640749126addf1ea4b7756f18f421744b6356ef8796475ab76c41d07f55bae15a91deadd317d48f456e79d9a3b3c0cc96e5ab2e3fdab71c2270446475c18d919cadc301e494d425580820952b6fc77905ea1462b6ec00f002a01cab6dc1d305fd5b66006801300e54b5696a80feadaf4b6407f4317863a0c5c3ae56d582024b5696a92d8ada71e743cd8412a84301041e89420ada30c5c0ff56cf8df6193ab66c07b00fa1adab12c5212d99551e21e954687fb08dcb12408d87a218d41fe407580ea0232b66c13729c95b2e0638094906f00c406780728973108c05c8075106e12e2b64c8b5117d5b1e37f87faad8b1d843f256c3883222ccabe4353844e0d4aaa8c43d2aa15b06311832cad7f009401083f100de0402295c52b01da0452b5ec49b081d5aee2ea85d908ae15fab5cc223039a079ab5bc49b28012306460935d00060feab5ac4d5297f1b2c23a528581b24a12790c441297e1a0a450c8a11e4205b479356b38efa1dec0ff56b18a1e3992482c619120a2442b55c6b12d3e182cb5593d101224c4ab57c10301fe0c6c09e87d0ad5b01fc98956ab8d625aaa71aceb31d623b5c1868e349c3b02d470e56ab85225a7414756a98e163a8ab49c6611a790d4e19983529837182c3068c171836198460c53afad264ebc75c56a7861a544ab52c7250cfd5a8e09681251c815a860638077014d5a7e01a803105215a6e35887590c1618443a2828f051658fcb4d569d8c161844a99569b864e07fab4cc389194d5a5e0988c2981c203fa611cc2918453ace7598e37060e38ba759c30906163acab4acebf061238c2775cee90be23baab49c22f04523abab48d69102fe05b471456919c6e05a47394dfb8176030c6fd568f8dae5a363a29246ad170c6cb3a568980ee02aa961d2c304355a1eb438ed5044a3b22b43c23304523aeab2dc4352cb55a160a184350ad55a0e71e850f1c4d5a060ba8e66ab871aecae14e638d4e1abc25684a10eae15e47318e5b08f6142c67685711c8d59fe09c8104acfb350432c8d489163142c458567b81c6040a614c659185159e660c865b184159de07e80592c7d59d630586112c8959ce93d8884ace3185474e566f916e213ab36c041007a396ab35c0c1270559a6305860d1a36196c68c56678e9a1d5c306860f0a7a14ec2468410accb1834308821aacb3598cb2c8ea6acc717bc2f68f0aacc3182c308824303fd597e74e85011d4d5976464882cacb71834307851d082559662f58ea2ac7f00ccb1f565788720fc2b2ac13b0209594e02a88af07d15946305860d00ba016c341564f830206146f1564d91a213e430b564182de5902b25d409059d592619682baac8f16f46775645848207fa9d1c7e90b324e8ab21cf071e22143c73156419d1606040c28e451bfe58fe0718079262558f6305860d00de01b4341563b88821c9cb1cc0d909a958de36f8785260952863bf94a0a6b310dc9ac483190621542458c4290bca11ec1fd88b1096d58d634e86a5057d58ce20f83d10a020ffc2a988c111dd58c619696252c5f1b4c936554f826e553ab16c5ab01f14d6611e9358ac570f541f8464b8c96086a29ac457094d14b629685350eb958a611d821aac4f03840988114ac4b073c0fd562381a20252b10c29f2379587e0ff832d0486193ab0ec2fb04d20df2b0dc65528461932b0cc631048649b288ed11d1ebe05c482d56178db20a42b0ac15b292d584e09e80fcab5f1d8cad754cd8f3653343ae51b39efe46cc13991e8ac230f3cb07c7b70f821d72b06c6cb099e033c239560b8d961304252959708e558260649416971316f42d48b8892971ad4134894b0af1581e228857ca6431d6c99056058d6a09a41358680a91f523c4ad56038f224c12a1cc44d098250e2b00c7a327e557fe360865b283157f6a1987ea927f182449f55fb83623f7aafcc75b0aea48cc1c255f7881a537caf385410caa4e7c11e8021042d57d62e687faabe7043486655f1826a045aaf7c8ff0e1957b60338110a6731bfc99c53218b02117499055eb89ce14daaf4c1ed2b6d579e20687a30a6d4ee63c793b8abcb15d491a55e38cce1eaaaf0c77b248d4af630692bcabbf0f7c30b55dd92b623cc3d555dba6f6258498255d98b7e50eaaebd5ad0f55575617c92d90655221e443893aaba74c14349836c89ef222447988d1062213dc3d755d18f5a573e4798926860b0c1441955cd8486080aae5c6750fa15726127836cab8f195cae2c2c50e1d570e36f87850cce567c98255a1897e4d824c7c593131e4ef41cc839707221654ad055c184861a0a92cc3af24b150664ae895b275623cc30c87ad03ba5062ad0c7690d7a1b7c5688b5316e22e4412f86d925ae0e745b18791260a25749d588ff10322e5c333870f0c320b14ad0498f8b261af44c7859517222dc41c887e50ec220645cb55bf90322dfaadcc751064956a6ad4895c931f1af42ca858d2b721f943af876d16a60bd45c9898f131a2e3c91a815926961b44adb95bd83f207c492b95baab6f0bd4adb55bb88a24d2c23a846d01a60252adcc58d0b2a0e641cb8b5317260bd43bf898f131a2b445c781f9246a0564adbd26f064a04ec07f55b583f21b4c14555b3920a2492a94d52912b556c633386192b5a1eb2ad7c6670c2d56b6482893aa9c34eaca7055ab8526) (ReplayFast.packedGroup 6 0xd161e88443007a014406d8015001e043c1a2884b109e18cc45a935d016201cc0a0915f018647943918f2089532124087434f85f241cc07691e7064247841e88443023a036c7668ecf063a0c9c96587790c660d1428385112dd215821a2c10f2afe0ffa18ec2f90886006c00a800f00421f3c25c831d0d0a13a4a5a43218046551a076c021004603b40efd54723c103b6aaf884b0b5604741a7958f0c260c040ff4053887a5b0c8f040518042088402980ed21b2077c8eb822d046a46748f58051086e110c21e91e323ce4784190907309520c041a281ff0c260d3a190c1df23ae08d48f5822d233a089c8de822100423b34767832080a3077c8eb823523d608b48ce8227237a08840108ecd1d9e0144190d42d064101460ef91d7044e46f4110802100a2086a1a7c50107a2557cb3783e680a3008c0ef91d7045a467411a91eb2a8e47848398227237a03b486c80510c66191c8f1864b23ce12a4287834f2c65192e0ef91d7045a467411a91eb044e46f40108221117e07fc33a86452aaa41cc7668ecf0c96159c0a0915f2c5a1d740789560ac5b03bcab0c169224d192e0ef91d7046a47ac116919d004208840ff861f2aaa07ec11391bd01da436400d8015001e3b3476784e90c961d7414780ef224e06448af9549828220da45fc02303be475c116919d046a47acaa391e120e6089c8de80ed21b2014c02880db06020be419392cb0ef218cc32391e307a212a48f393590a0e0ffc45f85ab0a0603e29acc56702821f12325c02104b6085a0efc0ed21b208840118ecd1d9e192c8f181df06020be49ac954920e65584195954723c212a48f381430f9e12e422185190ad65b748f481c9033a457aab0d54920e64d640ef83010c96478c07690d900461de43bf961123c212a48f381430886558440d856aaa934d640ef82f9044200847668ecf01ce0c7cb71875d237a50b6322821a89530144ac78501108a22dc2545359a3d608bc8ce81df063641cc1e587c58302457a3dcc17d1ed5082600d809483bf08840108ecd1d9e1f140ef91eb045e08a48ce91bd03f607fc311821725c61b4c12d828f08c61ada0efc7c50c96478c07690d900a6088401080231d9a3b3c93c91e70a1e077c3099359043646f4111919d2a8e47841e887b920e614041f388b3117a21241ff82092abd1ee609d92d90f720d9a9acc0ed21b20884a168367027604fc83996c122bd077e07690d9044200840118ecd1d9e07fc8ce8223237a086c319864525b241cc0ef962ca4f3050caa441df87a2014c28783ff117e16ac45a81de8f8b192c8f180ed21b2014c11080210e8249e43e2836700de050c09d91e720e6143caaa919d044646f410d863326b21e044088688a6b3184c31091e107a214041ff96c907cd49e611091eb045246f410d92e30c99192e11080210c9649e48f5822f233a4d643bb877903fd4d663258221004249e48f58229237a086c3cd8217045e4674b428ecd1d9e4b649ac81fb03fe188c369825b08620a3c04996dca6b3192c17c925ea4f35a1432587a701da436402980510442003c01080231d9a3b3c3dc84370f8a1f3cb7592d923ce46f48398223233a551c8f0850126b219d493c96d10602563c42388d72c5e154a9acc0ed21b2006c00a800f0042008c7668ecf0822104c274853b0eba126c07793591fed5bae323821aad0b0d94325562f81da43640118ecd1d9e141c286957d23d2190cb5e875d1fee03c49acc1a5224d192e9ac864b20e658bcb7b464b844200847668ecf02764b641b396e30c9646f2b17c0ed2d8243629acd68501da08843a3874926b20d9c0378067027604fc079915f2dd603b486c962f00465bfeb5e96f31fed5be610b91bcadd71d1c3a080ed0a765bccb73d6b71fed5b060be96e71ed54d663a387411d9a3b3c18b877f233a088c11791bd26b247aab42c0ed21b2088400a800f028610d4b4280730ace072428e915f2c5f06748f444a980a612a20efc05300a2563c28081deac5b4784b08c43d07e155f621b8412a573126c054462383f658bc0ff44b982861f3c221856681db03ac07682210972475c09a92b906ce0f2c311494d802a003c21c93928c473b3476783c12c2112e6070907301d2449c25c81332c5912e611a91eb0442008411391bd0436191c8f18023045a46747668ecf0c8a5664b60954723c20f44180863301c241cc029805101b612e48f3850101f220fc45e83ff0a0e045a25cc023045a467411a91eb1d9a3b3c1108021044e46f410d86452b325b04aa391e10ef2188c1a180e101d62534137864723c641cc0749127088658b400a800f00e61a2441b80c901ae1c1c7b58ff723ca11f425c52b9826a55f40768ecd1d9e4ae48de8223233a0c5c3d18116a573038483980e9224e4ae4b16c16922bd560eb758ff6a573088409a80e12df247acabe864723c6008497182170c660c04839805300a2036c00d8015001e0efcb7f80c90152560c08b92b908f2478428391e708021404b1688beadff038483980e9224e006ca6581711ed65bee0678094adf3038483980e9224e08d4b7c91d6aafb0884010957d23d608a4b7a557d86020384839805300a2088406d8ecd1d9e5becacc877f0ef255f434256fd81523fdab7dc0e120e603a489380eb0e820c9cb7cc1692def0f2c8af557d886e110c21e91e323ce478428080f9108a)))) (q (q (ReplayFast.packedGroup 6 0x48c20c83e686c3014c05991e5068a478421e91eb01c24364287812308320d8447485eb07d10d1607090d90a1e1064035801b07a20ffc45e834507f50ffe01780e121b2048c1f3c03d00a23b3476784b88167014c09c80e121b2005400780b301ae25348f3807323c21064220843323d6478c28783d106c222cc27e83e286c3008445e836080a70c84029436181360ffa1a7c5ab0866479405f80b91ed63fdc18ec49b2a710a4e463805484ab477c19a91d6838b4fc419c83c6813718cc31a96f480a7436401e805323d60d848f3842d069e41cc0158051004207148f1850f0302457c04d91e1052602c406780c901ae09544118f6b1fee479441e88bd08fa54fc20082950c6a5be204dc36123ce143c02991eb085a0d3c839850107a2026c8ce861507ce22d447596ef0aa50a4e839831d23ca119c149431d80a647ac1b091e7069e41cc230806f06391186216805109fe11821f4d6ef0aa9071686c81c5086610c48f291e10c860d848f390730a0200f402991eb085a0d3c015805100424d744158845116a563c1f483010c2618540ff919c88c300f401584610c8e457a230c0c308c1191e01e802b0c8620c42ee81ca8c873b3476781df817e077a0e2d073030207148af44618be220c20e2c1c50a0e436418ec03d00a647ac1b091e7085a0d3c839802b00a2036c00d801500423b3476784ff03163dacacb8837019e3fdc09f809523ae1ea42a988e911de21249ae810f01720c748f292e3042e1184ab941c5a1b200f402991eb06c2479c216834f20e600ac0288023081e11e432181c5105e234c32391e9091a47942f584b68c8f0d848f3834f01b60054007850d033a06a40d981b5021e457c8938ff723be0324a0b82b5063a01ca0e2c64306c2479c1a780db002a003c01180b1038a16ac039915f23d214340d481b3036a043c8938ff723be0c7415a94168c87008c01e805323d60d848f3842d069e41cc0158051002a003c427885126ba235c05880730b5647a4286818122be04fc8eb87a909fe154a2d5c40f091a5af48f280b91fed0d861b0849da2be11ee0c0907286c300540078141064243641b091e90bee11ec03980c91fee06c41e291de88f70504a80436186c2478c19090d9007a014c8f580b323ca10ac0a0834f20e600ac0288ecd1d9e144423d849d087647841e883fb117a12e6411958703bf02e40ef449d802a003c03980c903663fda1b0c32121b2050400a800f086a01cc0648ff706c206cc8f44361886a050428e85f70ac50c861909072816710fc059434fa0e6049c8eb81252ded0c76099813f27e101d6185835880a741cc02987c50526005403a84ff23cd01d6221954880a741cc3e2907300a60c7486c8075069e0a4e0c58f6a85130a243528292869f04748ce805101b6006c00a8021106e033c04a813f253609bc8eb825b061603e442288632a265be218ec01501d2449c0b4817122be3dac099883680a7106421b8441088610f48f191e523ce47840948053063a4362029c44323ce10f48f0843723c60f4422091e500d6006c2878053117a5bb41a2c47908fa5bf218ec02b00a23b3476780e9224e05c47b59597063a3fda03ad07300ea4364190c0e90b550c7605c9420842b140c8f041dfadca3daa076cff7257247a203ad073001e03b48f184370642478403a84250846479c8f280b322be077c10a4317850255920efc42323ca034c3dc40b38282035cb6e407581da478c21b9073023a00f40158051002a008401180b30a460c7403380b1105e20e418b81df22be20dc0648f6b1fee01d413781fb03fa0be496743178036005400780211d9a3b3c3e784b909d20c5c1b3431d801e0856952814122be077e21b8023033a47a428e96fe816703b48f1832123c241cc01091e70a02077c309821503f60c748eb83450c3e184c2808437023a00f4015805101b6006c0118ecd1d9e0fa445988b5115e2124475882b108e563c059828129ee141c08783490aa502ce7b5828f017e02cc12d91e52aba3fda1a2c501023a00f401580510162594a18ec02103f6184c08e803d00560144b298437001e008c7668ecf01624a9409f915f0176030c05a8f6b23ca3fdc140849d2ac908560ef861320e60c848f08501023a0c04ac78845116e0fa20efc0ed23c60c848f0843720e6047401e81070056014406d802103fe0c0417c958f107e2114424886726ba02c40ef92cb064e18cc3238747237a4fc4079810f042a143404c96e723d1077e00780b1254a00840ff843700463b34767813f06c2457c34280c3016a190c8f28ff7062e123c275840e81db41cc011834501da479c0ef809b8a1e047401e802b00a2006c01083d10a020c74ac7830103fe184c1f388b3116a22f404d882a863b143c01e8051003620fc42288bd26ba026e1fd80b108f2026cb7e40ed868a03b4839811d007a00ac02880211d9a3b3c221832123c20f443258823069e22f40ff82f9063a4b2c19386330ef20ffc28393588c97041c00a800f004202c403981430282475c9f8915f066a085c05a9582869f184c1e8811d007a00ac0288055115e0f921a2c41b06424782076d073023a00f4015805101da479c221832123c20f441a2851123d2192c02a88af069e184c28183e6869f00841a781fe8c97006c00a800f016201cc0a0915f018602d48f28ff7092602a22d5c175224d) (q (ReplayFast.packedGroup 6 0x7c01184ed02ba15fa085c0ed1a5a11440e083550afe15e40a3859706c2356408585eb07ce172c6748c5729560ebc4ac895f249e21640dd8097013e2e642308d51078e10740e58139240e063484644618dee0b749c682bf163209949328caa883b032406780d52b0a11ccaba82bf0db22e6458c809f07620b247fc43e7883a34840a381c108c10d5e1c4836e82170d846ac80ed1a5a11441aa85790b2e15fc0a387df147228d40e083e70b963484a81878f08f62e641d894d51df2257c413885924b206e40dd810b013212546a885f3079a0f2c40e84b523de48043d38356892b1b2c37a84c12c1611b41ea8495082658ac33983cd0e5511ee0768d2d08a20d542bc83e70b9634841b08d590b2e15fc51d946d0e0611ec6a8960d0d96130416e81cb08e604fc03c92b12d36025223dc78f028e070448f846192be216492c8c5687cf0d846ac80ed1a5a11441aa85790b2e15fc0e085d919d20f9c6a884b30be6240491b841da9b6315a1f3cce901da34b422887df2c1a1b2c0e5806f028204e409983e700f2021403f84730802599c9aa8b9887cf33a4054840117320b7437b82bf0d620f9a200c09f076240421f3c7df0d6e0f9c04f8b992562099465583a9211e062c7c143e79f4240440c583b11e3e4ac45cc436181da34b422883550af215fc2e693852a060d844038ce901da34b422887df1aa20f1c2598f0b07ce1c04ab99211031e3e1c1ffc0cf07f701e404a43e799d250145cc809f20310d860768d2d08a20d542bc85cd07ce34821aac0ed1a5a114451d8a370e9e139c690950306aa35649c2880719d2354425983610aea57e4655814d078e451c1f3c549100a35521e3c0d7268e13521b0d38519d2168c2be880528ae3554a028b990a92027c80e435589da13bc2288a3b146e0d54afc857d02b65874013435589ce34842d187df0eae1d3c3a3959d195605341d4835520720634899435589de057403c85751f0a062c84840ed8b0e03b21a7cd23068b16546c443218d7a569211bc7612bf907a6129893683cf4074916847d2451079636c809508ed03ce3a7874707961f42076c58d0b1634e204dd35d11de1552028c4a325ee4b2437d84a68007000c86c80e10641000e001806d00e23b34767809b0a0e014408e8121024641cc8eb91e701da159a028c09b000601c4283806d03ce479c2b387b5068a475c04d8507000601c403681e723ce159c3d3810700d2014400d8ecd1d9e03cc11e82430f8646f49f8919d25b209540e69073224e0c2c1aa8899041e0792079c09b0a0e000c038802323d60d841498237233a0f1c04d850703ce479c1a291eb06c2000c0118071052608dc1f3804f069e449c8ce84130c66475c03685670f4e01a4028801b1d9a3b3c337891710be03cc96c9073061607a40b8826f012a3daa1f4d65d0cdd0f9e011800300e2026c283836123d6079c8f3806d07ce10acaad91e487cf000c01180710136141c1b08293046e467401684130c6647ac03681e723ce159c3d3803d00a220b4464866f078f184c30a83f123c10d8604d8507000601c403681e723ce478c28891e90bea158a079c09b0a0e000c038806d03ce479c2b3810701e50d3e001807100da159c7668ecf0f7e0952079c7470e921de408280f2868b026c283800300e201b40f391e70f9a159a149c40f2d9e104a12ac0f12ab1079e04d8507007a000c03880510046143c28691e323d2103c1a796bd08f212347fb91e50852079c89380e320e600ac41788d300065bcc1fd915e83cf026c28691e90a1e478c011800300e2141cb5e81e5834a3fda04dc09b07ce457c301946d0005026e1f3915f23ca026c08e812120e6475c0719127034e0f1a0e2c6d10c55026e0e2907301c6449c04d800300d2006c0d296fc8137190c01181c520e6039407383450135077e14086b6813711e4071912707ce457c01e8107000601a402880db0036069404d81a71fee478c8ef80a711820ad442783e9021d002600481e4838b077c0e280bf01723daca9c8ff6838b077c01583e722be00f4001806900a2036c00d81e7038a08ec11b823d0152475c8ce91eb1fee0c2c21581b326ba47a442280f909fe51b42fb91e683cf213c015805106c24d740f391e0838b46f41f3915f020e036c0e2810e83cf000c0388023085610748f591e3082219dcb0841df805600f400180510046077c431864306c24d748f0842b23d608f41218249237a46748eb81cd0616079c309961083bf3b34767884f03be036c08784790056095489380f101de0ffa12ac03d000601a4028801b034a026c7fb91e3014e1074149825487ff11e401583e722be00f4001805100460d1441788d307f751b42ee84b687d30f1c9f84255820e10043198255237a4fc431a824923d50956036806900e24a5415a825487cf05bc89380e308f50d86017842326b9014e21a80728007014c0719127000605bc8af4345883210ac20e91eb23c63b347678423085247841b091e68007014c00a8139000620dc1a28f6a86c354f4291875c868b038c0bc912681db1eec3e392d88007000c8f3806b00a604e4059c6010395000e035805301c2436407191270036000c8f1809b83520694076400380a6038486c841900d602cc8f280e3224e006c010850f068a478421e91eb06c2000c1f388bd034a3fdc04d80a908f210021f3c0e121b2) (ReplayFast.packedGroup 6 0x34ec228840108de338c2de86eb06e2051c1e3839d0766313c6509287072225649279478878f042c07980ed1a4634e420084511446289c3108133021603cc69c80ed1a4601ec69d8451144e288c200862108de338c2de86eb06e2051c28e85790bb217dc3ef8c4f0f220f345138a230c4205040339635078e11cc03c8095271a4cea1e3cce30dd616f49a483c72cce4e3437b86b7162209942f94621a69251b40e5883727f6035cb1a84728a3b07042738d171072313a237c4511446289c28e857d0afe11bc0a68ca1076657e228ec70308a21f7c0a3846f0af24bbc9ed87570a3a345c69a957302b616ec3c786df162217ce93f8ca088df07042f9440180f634ec2289349038203242008703014a11bc0a3851d0af217ce2cb85cb1a2e1184627451d8e8e1d6c3a78757286e4a82237c4510fbe4dac2be857f2b2e124c27681e52b0a4aea200d40106e315f42bf84e70bb101ee22884010b9e01ec2bf83711722148c20085cf08a2289c28e835508de019c38083b708a20f344039635057e0f1c3588085256211ca28ec701076e09941e682be86e310042e78ce308a211ec25c8d1701ce0a5404f940506e214747c5437188a211ec68b9503097210042cb85cf19c60a54a0285f3013e051c5118a270382062c0c683711942056c0ac93130c42583436586f3257e025478d4621876a338c04f8d171446289c1e38f1b1f625874067850f004e07941ea90088be7027c7dd851d821a313a03dc4010b9e338c228847b1a2e288c513851d08a2289c276846f00ce4d2420085cf271215d43ab8ce301ce1f7c511946d0be62e4440287012ae601ec4038d37162234cc3438d350732198490745f3852a027c0568fcf02ea3e7228ec3f91a6601ee9a4938908a2201440383c700f51006228847b0972540c68b8a27269215f42bc874f09da515c2378b9100ce505c24a8ce3271216e404f8fbd203a143c80b40f3821603b42f985951b1210042bc874f09ce35c407985bb0b7236fc6848495878a5b1a079c10b0be614742ca80ed1b12039c20085790e8e1d6c53d84ed08de04fc24a84e7097235c49a4909f205e13f42a3850f212a36ec84b954301e512562ca80f7064e304a200c10b0be603b42ca8d8901ce1f7c28e864b0c4210042e58495103910062ca8dbb1b7e1e142cb87df1a12176437584e70afe2074b0694010c8613fc07b8c13078a10045d8938d29261ee2321d60d2802072c09981471a121bac6dd8785269207043219667104e0e743eb895f10b206ec04f8bb10dee55cc1d987b98f722cda413c6eb0f9e2ec437b82dd2ae60afc59b82650f711f3e1d887c7813e3e6a321c6cb2c1a051c68486eb1b761e140e084732a7201e404a83c50fd64e344af8bb110b20ec494546219b7629ec53b934928da11ec2e78d710a8e201c1e387c700f650ac207864708da007c321407b8df21e7c30687df0caa50a432686d108da11cc35b83ed0c42033c03d809503aa4b4412a80268f8f36dc6848d711b7636c420a868707f21984915464b900a165c08580ed0b2a36243ef8a7b14ee17cc28e81c11b7e1f1c2fb8d710bb212546db86df0c9613b4422857e8c97070408585f30b2a03b46c485971b7e147453b8a7b0f8e17dc6b887df0bb212546db86df104e1e3c09f806701ce4d24a36864b095a124c24887cf07e2119c3bb87d10cae551c1e682890fd62cdc4ae86bf2bdd1f3e0e085950f1e29ec53b87cf107a11d404a92d1108b051c63c88399072496241ec5950db22cdc93f8ccb107a20fe17a925e907b165436c8b370da236a4609820301ee078483284fd20bd209e4138c791073216c4b092868f9f11a423a86a50db2022459b815b0f7349fc66544698fbe11a403c936b2d99192e6df87df14ee29ec3e385f70bb212546db86df027e019c9a487b90c960794236847700ee1a74252464ba69236fc3e38067027e29dc53d85f70fbe176424a8db70dbe1ee46b8878f0b2e07041f8860b0da21ddc2399597094a1ab437d87031b622ec41d8893312be2164413864b0f9d209e3a7857f18f2051c92c47cf827e019c3e89547079a4a6a3dccd710f1e5b4c323864b03ca48e4aa187d08c97165c53d8a7700f202442bf8b3724fe332c1e295f88bef04cc03387df09ce172c3ce89290afe1ee440b83c70c9605640ad85f703c91ee6033801f07aa1ee40f2c1e508d91f1e53d934928da072c41b846f0192035c323802309da55d425285d90f3a50923e2c5bb08c111be9a4946d039620dc06b846e897304cc25c81150f8713bc2bc47bb8f4e207224ac4c109291ee640b83c688df11bc33bd44d08e5192e325806b019e191a325c1cb00de1044306864700f202540ae86d904aa48e4236464788de11cc368962a8c871b64b7d45f7a62648e41ea875d05f6009a2f9c0ed0b2a11446c4451d8282072c035856b019e035c064950301da51b42ca8d890fbe139c073847308de15e434f86d10db2172c28e8da907e22cdc684802506aa07f4b6f8c1301ee0784831906108fa3e42085c591021516ae307860b07e1107620e81ba892b58343658495039611b42a9c60f0c1601bc1f8452b923e496c2f945238192500225cc1330a5653942bf410b8b26042a23dc4e70b9a15e2230d4db24b2107642c895e87cf0b749c543618e821d4419340e7827203fcaa580e70afd042e1e2810a86ab))) (q (ReplayFast.packedGroup 6 0x7163bb867503895a9e819817522114f3e9e78181030a3ca2819d03302de411ab4dc7890a8e1eba1f4c42b07d15a4e09e8100881701242058026ad1308ec10c568581a60feab37c6591bb1594e2568476ac670aec15c870328015556aaa8578ac5f19846e2562d810e01e423948d991b21eaa9b6c2bb26da0b0a8c4d1892c574e7c2a05619803e02a2b05d6190d0e49b2b01c1fb0c5557f63c386dd0cc218e4a0e87acabdf11dc2398037263d57860118d02a4af07c492b55db8c6258640fd55d9922a18eaa70c6670ec61aeca909637058a2574a70828aaa5f0bd4aec80e324de54bc19355d985ea56dc0fe806d048203fc19355d184a60bb4ae4c20d06760a84adcc87b112956be3a095b8a87b0974a1e55a9a75623fc30c82710e1d563e37e82bb2b8e193aac3c6570e1d0206a0280af01020e0aac1d5f1022e04c4193557f88a21b2c9b8557b8f0a1e4462a556f8d821da430c53258eb60be49928580aac3115c9b8555f85ea4d2c0ac84e7262611baaaec45d004d556e276845b0af15566228930aa11f00941ed908eaaab1d5c35b49558fca4dd44aa5553a49e0dd2aa8c6cd2a87097c145553fa96e5632a9ec6672a6754a4b1b55318ec61da46aa4879841a21e4a2a552384921a22a90c6df0d7658dc33395a88d931b2436b8b14aa27196c9e2551184b61b3435b48ab8b6a05543f887ef0d261a4439a88aaaa1f10dc207550b8fca4c04a6d55018ee2199ca1553438d9a115c9a1441d8dda16f404f841d0fad53be27395d8a99b1b64b0b9533051d52de00e802102bd52c637186ed1aa552aeae8870ea9531b0c3b88667285656b4a6e549d8cce51ea482c6bb0cb22414a2a547b875a50aca19d5152c6d21d61ca824d059249349f4887512a5134ea19930489a31344269545bab4a4dd4a6854558cb24f12a26c2eb07125182a22c2eb070e5722a16c6672d2550ae1a4878b0f5950963069530a8431f84a5b53718fc24dc248ec7d51239418e35e9062a7eb1d24a23494b84d6252a9f8c60d29994e4e34f969aa71f1b54a8753598f2e52a29aac5f928b54d3e3ea949ca5d7010c97550978f22425a9a3c0672a9522be21488ae846f1e1411b48398b7620e299dc6d92d5549662dd9258a5df1b44a8547338d1e1cca972c79729dd48f6371923ca12b0bb484a508f8df2423a970c6df2c051476022851c811b109c046435588b60d52111c2232d4d08461148210a5bb0924ab752cf8b52536a966c49327e922de12188b6a597090caaa52c984825b4295dc13d2a954ae61219550a4f3092493c52b1847a5baa950c2232a254a5635d95ae927f1b9c49f528b847e5442942c0b92a45496e062952096771af459d522b8b7a52aa244c78d091118de3c6863692171f644854917818e245a914c0772d95483e09c954aa40310c4b1551ef818e5a228f2c79f2af5478e3bf9454a3c310c4a1543d988660f620e7c1cf25c146f621892dca28f00d496650978746576c97a5095849e0e8c1b6508f8f3e586a48ec609123a4cc2802c199033a40123dcc2f90f71418ea199602a0131fcc7ced2e529193e462d9947a9f0f3e1c58886c50d7e3e427c3d0631a721af469a906120c634e435e8d3505c63e1c7ce8ca107224024847905f0f22313a847c39d074e2e4437b825b057540261768c4e9f3b418c69c86bd1a6a0b8c8048d310c161a2c35c87e104be18841458c4f19c607740fc8bed1a720e5c174876d0f2242344ad8889061e0d247ce508d8b7a1faa831d0091a621ae4af050098d761b047c8cd35102234e27c3d0631a76402469c880d1a6e313c7c38f90a0cb204469a5063a0121ffc69c50098d7a34d48049061900e34ea804d009189d417e345868d2a6d402635e8d351f0e3e447cec8171a6d3e1e35c8a2714460eb41d18b9119423e1c3f082650eb23e7469c86bd1a6a1bdc9a74f9d8e921ae49234f91989e1e443459305040a313c4ae895b122a4e647c88bed05d20d2419d4f91840a1a2c7c88d390d7a1b043628d351a622c44a5086570ce618e46994f918d72559a7c3c3a3286e3282790c09f0dde0ec42de87d712ba21ec46582a70d32121a78fc4430ad5058e12281629df308fc0fd4ecf88821c9c1238688863f04ec082831f2dad340e0e283f0929b10a4062882292531b5492344158866123420a491780ee54e4480c703014d23ae3d1865291d300f4091882e91af07eca5881fc91831ddc31542b784ce0adc04148bf819a124ca0048bd8e06129245bc62503fd22be2f2847f096d219e366872a90c703441fd48518196505a427c1851e71212e34e86ad051521262ff90ee908f1e742a0484580b2009a41ec2472509209e04380850d6d1f3e06c82470e4e0b923dcc2f7004d192e01281fc8c87073caa946218dea113436586b68bef59cc18845f38d020564013451d82664e4a25cc2ed06824e3c1b6446f8fc25112230c43308210b061608cfb0b66359a160c5b90b5e340a15cc2c10d5a0ae2200c6e305450f1e36795e082174b5c3be80f38d4a491a073c25b05aa58d4147407b81da042c0798d231a721144073807b1a760f1c5c883b1078a10046718371280a027c3e7818d200d100608580f301da348c69c83c717220f1403d8d3b0762114407381c10802492c68b84b9189e11840868175205110062cb85bb25de345a1e3c0f3021603b46918d3900f6) (q (ReplayFast.packedGroup 6 0xaec94b828a86631f643d3833123ca165c2e685610b2a31e441a8d70866318343ec87df0eca1e9c40e859518f236fc3c582ed2fde15846b884d906625f7439f8d0912b60e3422b9305166e5444bbd57efafda31e2bf2c7df0d6e0534bf257ed8de218343ef92ad0496053449b86eb1a125fae2e59438afd3165466543318a8e13643c585b72622256c47088f32fba0cc428957e7872a134aa83c24d2a0d13ce27988d0afbb1d94bee57e5849624dabf1c25b2b6935ae3d385610c123bdc2a38d6aafc332e41768c6689eb1d9433384f489f313e4aeb551b849e0e3ca8d937506d9575e33395d725295f7eb3d810305fa0dfa198c33111155f7626c85471dee2342bedd25106e95f663d1840d2bce4bcc2a057d7841a5cc241ac2ed0a8e13643c5876507424d6477b8834afab1e1448f57d38dbe4ee20b2c82702c95d663b284d92eb15f461d4926524a258da438c6bb0592537443893e8af9f0b2476a57cd8402498abe5c6f509825d24be4d20108d959ce175824f03c20dccb398314af8f07841c9905aaa6f0e9c37682532a6d5f16413815caf871ffc6dc4ae18cce1aec36f895d2f7a23fc5708b552f830b2438757bd8cce1aec3c287652f795efe1649520af7b25744ad97b9275623cc181c61906061eb2bddc3030c315ee633386070f0a1f543b2895d12b64eac47984f511a123e693d89068d2b05543ec893d11f2229434a857288f757d4355847aaf6f0684803573988925ce2bdac65b12855ece356828e973b16ec5ce57b187da0f722a7c7650a9e0d443d7555daab655742bc508d8dd64232bd7c65b091150d6a6f94352bcd5eb6366828eaf570b54147953929955ea6372863aa7830e3c12786c527814fae9f59304af4f114423d57a585121b4c0ff57a3874a027c808551b871e546abd0c3a528b55e7e06480a8af3b1d14305914706495e6e162956caf33256c48157978d6a116c22e969f004d5e563d0875cae4b1f7c3d085cd08f64b6c357845d2e495e4e1278954af2336fc2de8d08af1f139c2e68580af1b00d4019832aaf171c04afa57898b9e5b1aafac7a12be95e1e20687a32f0b1becb0d5783881a586aa10d16121b606647fc42f38f465082178c2f305e2207c42e81e29ab716ec6ad5781841a18eabbfc6f509821caa39fc7d50e7d5df63769304aef71bb45d85727a6d65c9c2bf551daa3a36caba4c4c12e925c1ab23c5bb2c8d5de636f86bd09a55dde333929509fa1eaabbac7df2e571bdc95755d3914a574a39fc7330e7e23449bd95d392b6574a399c6970e6523ee0aa88fb2e555dce37b9350aa231bdca88434581da0d12bb8c7dd0e024d42bb7c15b02b24c4abb6c8272e495dae3ee8701255d5da65ef94d918715d9e277815caecb19cc395501d813e16e480e572789da13bcb9386b6aa13019401b803100be5ad4a8457078d961304b8354918a8e5242bb1c4c1089a11c2a35c1dd0ef651aa8fac5ef23e95d860c48f40aebf102cb0d575d8772501abadc6f90c995d663c495251285532636b968f29915d5e01b80350c615d563d08536aea70b140ee931aaea3032492454a789b2529aba7c4cb0d965d362288472911b22344a9574b8ea61d5c3105749a4521292263c473098e11d2992d3252e8f1abc3ae532585ee4c92ba2c7b90eb95d0e22b857cae831e74a9643e58c2a0f92ad3c7472b4d5cfe07b89c6ae7b10243cd864cae771d243a887d0ae731bbc34d44f58f5613d494a5737808e012432a57358f160ba427b5733841a243ab98c6dd0cc21e1c31c572f8cc21e1c3d6572d8da218b25bdcb6f16e6537c5bd572b82aa5b92b94d2d902054ed6011802527695c9e1338263004d5c9612a815cae471b0c30b569b90961caaad6c4e70eb94b9e01283ed2bb5250e3b292e691171d94b4d47b18eca222c18884ff0a0656b43d8488b8eca222c44693ab12864a5427e87b0ae431c0c22b86b6ae3f01e40b248d9ab020f7c3b2862b0652195c07a88d8a5cf1e24973571d80de01b434448d991b21412486c6bf03c2199cad886190e6e2432b8dc6bb0cce1c3234ac69511a1525643d88ff05421c3c1029494ae3319846e148fd8df21e7c32748f98fb223e447e88d126f65c5e34b837489ef1d9427b45c98b925b1ab8ad1991fd606cc86757138d461ad414856df889a5b7a218c4770862191ab88c03500620a22ad6d5ad25295c3e102864eae1b007c011815cae1706847fc54a78f12529ab84c43b0c09131e26383f0ae0f113423957058046059aa62c77f29894ab636592aca9b31e2ca6c57038f4619e2b80d075225205c47b656ff8a8e360ab7ed167221206a485e56f99f1e06cc81056f7a19606cc7f356f59fbe43040d9917aade743a4878917183423ec2874c19d03324032802d00522e242fc0d98fdca00b401487481a11f5d5bbeb7581892ddb408482a81b31f1d5bae7ac8f1703663ccab74c13b2a955b9e12f94a2adcb136c2d984490ae55b8e0d08facabfb0834afe56df897e129ab02c26507014c86b02932107055b468f48197224d495e3bf9256ad97371c32d8dd088d7199c6ea446388c611ac35b55b18d7656c2447c33d111e24e2b64d4ef02bd56cead9870ead871a74355846cad4f10ec1f840f381e60e0a819d03303025a9ab60c6e30e1d5aae33a879b0c9d495e368926d24ae18aa98ec01f2639235602a88d5096d) (ReplayFast.packedGroup 6 0x586cbaf820504160b1c223844b07e6036c33c881f090a195c467972307c212ea1b8c3710b2a332c5d897ed84a61bb4bf2c14d126d0dc61b883450dee1b2c2288595199656a46d497ed0c1636c437297e48e7f136439f43718fd20cc41b883baafc30d2407b838906215d9e12982ed0f161d9426c88d1114a242c0bd836c8e7f0e4439f437186e21654b9a8cca86e30cc41ce87652fc20dc45ef8c132c9b0bb4c0343718c261fa4bff964d08a21b2c9b583712eea5f2ab26c4510dee184c36587e9301a5d9c30687572c995d9e22887df0dee1b2cbba88272ece6012c06c4510fbe0cc42738579301a5936198839d0f1615e42cb87ef12ba4eac4ad87d50eca16546658db105da5f6c32d868d2c99603630687a3104e095495b57ff8e8e5ffc934580b85da0dd2bffc33107825ffabf0ccb91b125f84c03c391029a1b0447257ff8e8a1d0c37b86130d960584b86882708a24ab4bba815d04c6038c19181fd00e201a41f883fb08e95e6636892bcaf071e8cbc157778eca5ddabb8c331073a5fcc60a576981d60462b26c6072c995d763d5870d0e1e0d341a5894c911f223c44555a99ae20cc41ce95a92ed235c2b87d7692b5316ec4709798aa1316ec6b654a58dbe418a72fc2ed028e4cfc4858e5f25054dde37c879f2e1d498e33395a88f8f2224187473387161cca39dc6cb006e00c4bb1950886631cecbff83310e76165463c961d13b2276cb0a9603004e1ffc63d878510220f1caad8c7518e6165c36f97b90fd51cee3e3873b0ffe0d12422c69d10892cce3809376908b55d423a843909a91f1e1988845288e1d44a2092732c3a1cec3ff97892fbe165453d8a771826342499180f7166650143e38bb09667511c3a897892c2a1d64a20825f0fc21c0416a936d2606532c19695970511211639d87ff108a0d12569c24d05925292422c33108a2536439d87ff15a6211423d873a95a71144198961515a65f7c39d87ff04ca5d749a687010eb2173cbb8936d0da20ff42ca8b371826498c6d44ad38e761ffc1a2833125ae1ab417a837f29261cec3ff95f5108b16545d8873b0ffe0eac422473b86621cec5998ad28f8f0eac3e34ad395a6601c60a83310e762ce4bef80f7072642041d598091765369603382e497570bd419580e32b6d2b4e198873b15a62cce36b93f5248d2b4e39d9807078e0cc440897df30160cc4b0e8201166636945aa8ad329522eaa6d2c78b075a5f0c5708c0b1b4a2cc2c05c331301350dc3a489289b4b03dc1c990809667303c59992631b49601e198810b0e75600613286f705ba4fbc365943727026002c01d7c32c6e2eb2b01c2fd02b20dfaa48c6df0dd6341209fc13f039535a604f9006908b1e9c2b0933f292235c239dc73b068a1e9c40e88450c160cc46b4944726861d6c2ec943a9ad31e9c40e960306625854b0e845129b211443638d692ff700dc0188474ac070cc417a837f02b25854b0e94410d8e5fea422c7a7103a1b1cc0187a7108a0cc2936c56b0a79211622896152c3a139c363807b249615fca8481591ad2097ca23930305c60a2c3a48717079e07d4936836707da21126b4c1590d8e182c3f08d690e920dec97392ad004e1c5c02d9602b0070cc417a837f02b25874b0a94412ff71dfcbab82f51ad356ec1f6802717f3165453d473b8f4e20741a2873b3006576422898070f160cc4bfb83ad2f8635a44ae895b122a5fec30686f126162fe2a6cc37f0eb615fa5fcc8e108a21b2c3ea876517f2601426b94d8b00f0cc4a20961d05ea0dfca97874725ae1ad435298058af25f2c2ec58038f4e207419882dd0d961144c014bf9aed22fe239dd5d90f4e1cec40e58038fc2099437b93ef05765dcc308860d0eb2086c1c280632edd1cee22886cb06625874b0a980108a21b2c3c597f724960dc4be1950902b2257448a97fb0de21ceac00c7e1286e1d64bb957fbafee16546d495131b615fde2ca8bb0af870eb4bbe473b8f465d7a198c3312fee1cecbacc7ff18f51ec616a97e28e770cc41e397590e760bb4bfb83310ffe36ac33389290efa30541a483890f615d66bfb97592f860cc2bfbd7fb2fee5ffe2c58c66aff70cc4bfb97fb2ffb0f1c63954b589ce52d2bfdd7f72eb231d419897b92faa165cbfcc45112521d1c2bc57b98cce1aec3c287652f725ef41738bcd0efa5062bfbd7f70e765cd61c4873386920e8c17687850fb2574c3999734afef0cc41e3873b07460bb4bac83312fe25fcabfac38d212936b6b1b93311b595fce60797dd18155fc63be8928afb70e8c17685790afe165c0a397db0fdd5fbe5998b312fbb5ee4b1b57d9849e425a77bc20d114a4e6419d4d698f4e15843038ef70a8e35a2b98c02102b91cee19887ff187233341d78ccd18720cc43b29759198e58dc4ae895b122a23cc39d8cc52e5e5cc419797d88e771cec2c58cb88e771834b1b895b11c21f5461c83310eca5da465884e70f461cecbecd7b9078e330abb4c5bb25c91cee3ed873d0e760b9cbb4877d0eb95d6640883309ad7139c2e597d924a50cc61988d6b2fd157662ca8dbe9ad716541d08c7891c7566408c4835abb2238a198d7e9068a0cc441a880708f635acbbd87d905da16546db8d711b621984bac4835906a5dee2ca8c78906b1e9c40e83310b2a36fc6d8933112b2493c37286cb029a24dc485824b049e2ec459b82dd0dee))))) (q (q (q (ReplayFast.packedGroup 6 0x51e4125824f15c653845f7934587463a0eb1b8959249e5132364cd35268a3a0c3649566a96b1d8caf1546b8d9e0e8c3c582ed06921d9c1c495d3111223cc187946b28555246409948d8b220cc24a3c7db128d3a0e1d18e8317e14d161c6824f212a425c9bd86df12c2397c69a5263aa220eea91fc76324c52b8e1d182ed15ca2b8cbee950115b92b8ea268ae2a47b04346b24ae5871a0e245724e839d06513282fc70329953a0e9bd89611cbf16a49bf48aba68a49444554dad8b76359216bc25b0dee0b5c15d46918d2215ca6c4c78b0ec217da5ffc661127d2fee0a39268971710342a042a58b220a922dbc6eb0b6e1f5a53cc76505da5f8239fc6ed0e7d17de17683a320be1f942fb8a7896470e245ae494dae1a104249dc06900ce0d9a445c6ad2c351cfe3758b8a8e671c3c386894d0f55153e378865085df1fa4198881b05de0e8c399888b0e7e58dc49d895b11e616546b2854f180d24ee2ca83a32c6e2564927895b11e60bb4bee8d651b22250c32b94a12fea2cb2445c88b0b2a5cd4603488b87460bb43c5876511165f74b1b895b12b223cc927859514be29846c897f5165a52840fc91e30da6195ca9987ab0686150ca0195af06461d6c17b82f92d2e14f429d83d50bf24c7c3dc809108e5222e40d873f8b2a366a399c7e905de0e8c198881b29de2c8c399963712b2493c2ca83a31b0a51345ff473387460bb43ea878b0eca1ccc6158d7d06921364445893b127224bc91b868f26091cce1d182ed0f161d94399873f17f52c8e19887e905de53bc1d182ed103636142ca8d7d0dbe5f74b1b8d7712b2493cbe8814d164624dc485824b1b122e7a6d5d24b1a19362616a95b483d31bb40f44d85875e5c3a661d04d030e4202177c2ef0b2a162c65f4c0f8592534a529c6b3057d223e368931f181e009a177c7a719860bbc1ce961d2c2a580c1899487075e16545648ac71b06009c1d5810d0a8e13b422d8bc5292630c4081834901ee4094816814327be159a177c3311b0a0bbc18985951b0604344478a531861223e3c5834905d2223a529cac9158e48d43b28d891b9e199c35d8943128224e49d588c30c324b940ee8597175624663a3943a862753bc19842efa9de1654b87963712b623cc444876505de0d2417480f72a0250ac18883131aee195c1c981dd0da22c8c315825f05161d24a3142ef94aa293c5288a532c6e25749d5878b0eca2ffca498b9f1b1235dcbee86672b86548435d92952a7a18641f082ef018a0b241658919069a547a6c4c2f5246a056c0ac86d10efe56f45d54d85903636141d78d889b0b206c6c28d898b2a37726c2c81b29de1654b878d7c99870cc466183af1b09330e6618d858b2a3372661d4ef2e1e165465a4c75813e16f48094c0f87da11b2198cc0f054a5d6460782a506620e744088c752c6e5ee4bfe4c0f854a5dea605c09f29812b861a494e294f3417c26945f792921a4c93d92f489eb1984106923c868b1134be542a589ea0a942fb87ff09ea0d122fbc58b1b1513d627a83c70bed29d62bb93708bef0a941988ae1066217dc1db84f50f160e743b287a70ff25fa43ec8a790ac25fdc2ca8a751ae129e6176876525b6051c2ca8bb1121622944448a792fc2304a53cc77f2e4917de15295d889eb17dc36a84f494eb053426c8547021a29d4bb345f7854a1e2c198876509ea17dc1da8dab2ace30541a488111b720ed41e195b103ba078498d8b388bef13d419885f70ffe0eea53ace5f1d0517de27a82a506620e743b283b7199a0bb4bf88c15069203dc2fb49478e0653222fbc3890bee513227ac331054a29e45708331128e0edc3c5876514ea24ec2ca8da919962ec46db8607029a1f64176890b114e22949d584f511a129e6152833114f22b861da95d894f3201c4a34a75a49e16546658bb1029a242a4a3c2a506620e743b28ccd1b5659346df4665829a23921b8c58b1b090a9615286d506e109ee12682c904f50dc615283c70cca0cc41ce8a75128e5fcc152837101ee0d2419883b3073a1d9453c895b11120c4c18881dd07265fbc1e1931a94eb19941b8833107660e741748947181e302cb1b8ae104be53823ddc60d29690dc61528a750daa0dc4b9a95670f750dc653a8665054a251c1b84c018dda094ca9b817b126d0dc61768331073a0dc44ac924f078e1fa4198839d289a5dc253cc78b30050dc63c5963712060dc4a844a75854a1b54198839d0cca331cb1b895b11e622241528765128e2f7c1a482e92a0250ac07b831328d6330a4a3d56705491eee2c58c008ccb2044152454f8692222a241c7e90f750a963d387e9054a20721b8cdad260a35aca4842a581da48fc198837107661f8436587070fd21e2c1ce859514f229d453d8bb11b1256a46d486ed2f865234305895d12b621ec465891511e65c8c6d8820d278a195c33186652f221bd4684809f2a0e251c1528b370d3252842418c13018a153c9c1579194ee29ec3f092ad2afe092c92989471a115c8e30586f12fd61e8c33992ad1a1219e41258205128d558630686f12559523653b85972f224b6c37a9560a47f0cc41b883b30c0e1f8436587070fd21e2c198839d0eca165453c8a7514f629dc5d88d892b521bb4be1845112ba4eac43d88cb122a544c6d8860d0de21e8cbf592bf2afe4ab46849791166e5634125826b013e251ca4686c3247e) (ReplayFast.packedGroup 6 0x22aaa98c7592f3954963f0977287cb109c1f252af8fbe4aba973c6d125cd4ab63ef92ac915f02e445754bb8d8e52ea2dbc78f0b6d1cee9dd873a8f771f7c3dd55178f1a5ea2a84c6cb2ec553263ed94c8a9bb1dbca9852dd8d865372964c44325b9074e0e992c884a31b8c1285419807e56429eac7692bfd3bde3b194189b9301a43444b8b8cb63722451d3d520aa062c7ac488785da3bdc6c4487d8f3e5d6a424c1c7029a169c48588a3251913e626084a08627170ca1d42a590920a940f4831310fa151c409859509f207a44438c3090fb16542c8887d1b0523662c58d6489f3165427c884990120a9227cd7f106261d940f4878b05da1f646c184d909f2165c1d0814d25ca237c9278b8a89f307a4bf894d70b220cc4a1d84ef0eb6581c3ec82ed0f160c4c6c185471036377427c8dcf0da20da41aa84d915922b1c46c81f103f2009c5a6933f2c5a0e34086884891b31dfc46c96e90655535e2c58da2a923075410f54618cc2196c60c545190360cc2a1cc3a106e9507604f85a71fd11b3e3679756a7232024198431386264e429f7c6730c590c4e2c883128e67207c39953e780d651429f0c6bb2767199ca5a95cf18494e46152880903d2162c2ca859110fa368a53cc2ed07425182443c7650f160d2453c88870f5d309637084b30e1923361cf8b5e90fb204c1984485890a233443e44f98eca13e4612537f8f161984beb8e5fa83a4e1a6c4c2ed27653096303952529693006129836c97df1b84259971a97175c5c49746c98f462e2a177cd230a92345216bd24f264e535a0f4c6c905de17746c482d703d24f9c9bf473f8dea129216bcd8905de1b241d1878b05ae07a4b1b930526fe5f0c39f93e10b2e16845de9439173d07a66c486c903d2256492782ef0b22578a241c4b30e210b5e1778e5f0fbe07a46c482ef0d920e8c3c582ed12b62564479924f05ae120c125824f2bc65f749c38bef0cb61bdc5a1860d2559120e22887d905da256c16b86070f161d8c46884d72fb50b5e4ac924f0fbe07a46c486c909061bdc16b83a305da0dd40bd92f497df5fd45a34bb98dbe1c3216bc24b049e4ab43058b3e83d30bb43c586c905de362416b81e9180256d20f4c2d71b120bbc36483a30f161f7c0f49637260a4dfcbe186db0e7e4f842d08bbd08ae18345cf86cd17dd07a616b8d8905de1b243c5895b11e607a49c3939083d31f64176895b184a1d8c3c5860711a2135c4ac924f05ae3624364865b09062fec3ef83a305da07a41ba8bb904965582612c2d72a2e3624364878b05da30045da42d78d920bbc6c482d70b0e30762c88d2c85af0bbc72f82d52e22096ca8b8d8905de1b241d1878b12b6524447986d908a2571c147828b252e024c0488c1d287a07cc61293872a1228ec3b194e10f5635442a486f705ae348415e86810b9602a2612c2d504b61b64ae3971127de574a60ecc1d17ea309432d9386aba75b2ca709718ab8f1f7c30686fd255d56d62c38ba6aa2f545cada895b11e6362417786c90f160bb4a4895c72942195c9c38c011731571e6c486c90f160bb46008b5cab6b362417786c907461e2cb1b930526fe5f0c5de873f27c2168433994df173d545e6c482ef0d921ec4ada95170b0e301aadac7b104b61b4c3058d8905de1b241d1878b0fbe5c84a8b8be70dd64c144ae88ff2eea4abc61586fd09663094330870d0d1a5f92a8bc6d304b60b5414581dd07461e2c17683490ece545c4448389061d545e1c495d2a9771bc4bb253ef85c6114436c87df0dee096c9f79727051607cc16b448385de1774364848285af1b64171828b0dee4fbcbba82d707824e4a51cc46d0cae577a270c6f529750d5eb1b895b11e6570c2f594b486975284ae395b485df0e8ca8b972305de5c3c364834b06ae1d8c3b295090f62054c0f48b9886af1b241a583a32c6e2564927895b11e6257447f86df0f160bb43ec858b147228d40a981e906ea2e64346869704b2095c3d888d11a86138c270953d0cce207cbae434b85da0e8cb1b8959249e0d2c0a983568697162c5fa42efae460e8ca8b86c906d20bbcb87834aa68b1b64a70434b8d924d145fa834b0ec654243d89391afda2e621a5c6c9268a2fd451a8a3904de0e8cb1b8959249e256c479895d27561e2c17697251732096c16a95b51a860534a9086bb2a7a199cae19295296a0dd41a6834b0c320314212825727215c963c582ed18015c8ea8b86c906d25c8c2c582eeae470e8cb1b8959249e578cb87c7612c9b0e44a5255e3afea2c62adec28b051e07b4013979700f215faa6bd4d70ae50b5e3ef82d72e56183494b551f813e04347d95517aa2e162ca8f55a99a96544c5cc551f8d920da417795178d92545c6c48d38aa2f1b2440d8d891aa154266a18d8987223622a71c6ab08e9534e3ec86ed04a61a6aa15c767285552464ac924f074651325f7d5172f0d1b26409949129a62fbc364546b8fb2093c35f869a97df0e8cb1b8959249e0bb40a985872fea07a41b7837517222c441c4824b05aa1b5c5f694e12fc634c2364c3a329a658dc4ac924f29221b24bfa8b0f2ad20e8cb1b895b11e62fbca358beaa9a7524440994d30b0e4192a69d4910d9253064088d2897df3494a808bea95c7063c0c38f528d93204440983a30f165244364963712b62564479924f0daa24a493384510e8e1df43bd81472fb6)) (q (ReplayFast.packedGroup 6 0x1a3446d82e316911a363be8779106a33643468b4911b70934a498bc08d1b1df43bc883519b21d24125838306fa0e740a38c8f0f221a346aa8ab9156a2adc55d80df0e0e12143af87450e8609bc36693432aa20a3ca1e8d1103ba54e4991922b2a224afc4ae8bc10c861bc49d5841d013e375430d8619038608341f0865f2cd63fba41ac77d0ef2037c3a28253049e2f04bba8b488cd31d1c3a0962b0a6d141641a851686271f54176928325e9037e65183130ef2037c6a78d2b0dbe1414334957b0ef232a4242877d1aaa1b045188a330ebe1d1c2699235028e164c0c38d372f5a49545cb841d19cd19a628283130ef2037c6a7877d1aaa1d7cb268c548a270e440a684d30e6e2392282c3130ef2037c62a83ad07465eb45cb40df8b2a037a1fbc59712310a5e1d18c7681bf037c2cb8ca30ef21df43a3943b1b3d037e18987e90ef21df440e877d19461de406f85951b3d037e2ca80de84a30ea496340df86265ce4be584850ef21df43a3893f1baa53bc6c0878f262213644ad88e124d25fa40a387790efa4c444ad88e109b21e3c06f84fd2fc2144a06fc3f707e64c444af885912b6238446d895d11fe232c43d93ab0ebe1214303878f0faa136446887790efa2ae455a86df0d761d0430b86570cd219343298f210dfa081428285131782037c08e83b1013e094414b82a6927f19649b7895d122a24fca778d80afd3145cbf0c10d191d3c863c7864d0ca61bf41028bc11e420ec404f850f037d5f2e3a392550ef21df42ca8d10ae731de43be85951bb554963be881ca913162c6aa4ca38ef21df42c58ca29a7b1e4464748fb8b6223ea651c58d1aa9251636f87f086271de41898d3d194625144048d069a7b2514be587791a7a5494957c5891a6d366616484009a7b251465187791a79251618997cb0ef225142c78ce6928b5f2c65187790e825f844a297890b0a34aa4a2c779090a1b043af83b5076e32a45cb8c5504a65f0a189d7cb0ef20c4c6a789450b1236624a2c3130ef2353cbe58ca30e8e5ce2189d2af2f96328c3bc8747128a32a4a4483130b1e3322a44c5891979251665197cb2fd252243bc8809128a35262ca8d36928b1de42c289450b1e34aa4a2c3b50e824b5c35686a52c3a1d24a20809f090a1dfc3bc95bb2402586c2c78b1718aa352416483ab0cb22512bf4d2af19461de4bf4949310123322bf4c779255e5eb4bf0c58f2f955eb6a498ca8a9131de45cb88090b1e2eba957d7cb255e1624a4457398626163c6da5489a55e5ce4be58ca30ef21d1c2c797e12f5a0e8417694890e8e1d14189976b2a362cd2bd6cc77062631b2957d739090a5f2c3608ca30ef21d7c3a28b9718aa1c04bd68d2b255e2c5c12797e5871e2552bd6c7792f595ce624297cb0d821f4c65186070ef21d1c12997e50b26315469b82ed062634acb9c88a712795f962ca97caafc32ebc1898ba4af97328c3bc877d2f96367c3bc877d0e8e0c4c6dd85911aa94976086925caf971df43bc8d551012160c6dd57ad8b0a202469b55259012328a69ecd3d291320246c34d3d994633963a3971a99471de43be8ddf176b16546ab4b938812586a27ac5cf2f511216242877f0ef254946a04485976a54943bf84851a8a3144bd68b93266e257443d81e919460eb4376878b0ebe34f467284f51a62522426997cb1a7e303c58996e72fb7051cbe8c18708395f2ea92877f09ea206c69854898d7a206c69f4d3d976a54943bf874709ea34c492a97d089eb164c5da4485aa4a1dfc62897ad17261de43a088071a7e5f2c1da944125ae587458988090d5a34c43fd8597075613d469e961b07e6121467296f11a321584a439488890b1b8c04f8c0f09661212be8c58d1a495f2ea92877f2f5a2e4c651825318a2201c69f8bb50d7a1d7cbe1c39112a95ef62a49010af731bdc95657ad8efe549462897ad2a4a1dfc62887412f7234943bc949328ae0edc4048ca30b9a34c42b08d19074204342a490f9267e053489f57adaf5a3512bdcc58d17695eb60f49493194550d63af874728695ea622b8580abef1becafb579daafe49a2bb1c58f066154962ca8bb49b230ed496b86ad0ff5333e3659524976b1dfc3bc877d1b96350ca46877f0ef21df46e58d43199e1dfc3be8d430e8e2ed42c5943b1b214b9606480a6976b165c3bf87790efa372cbb18dcf0f0a350c3a48c83286e2ed4a6a895b11c24b946bb85bf0b163642bb1c77d0efe1fa4bb157978cc25462667cc83054a333abc8c58b18dd5cd64ae895b275623ccb9a577b8b16367abbbc2ed191d54a63c295292fa95dce37086e317195dc69879304aecf34fc6a7865b1a8d59f6a16967caecb35446aa86671a855d8e4048dceaebb198432c8dcaaeb748dca6a5759af7a5f52b9ac7852eed5cae03f93feae4b1b7c2dd878f0fd55c8e21a8412ae430e64a85571b88ae173c2bc559f80fe057248fc6df2b3e247ab8cc2e32f595c5e03f816699a716f43f94cc5829e4462652ccd3194a33122d0c5a10f1e247a652c5911949334e669970f8b2a3292b65c7850fd558b61748773125d33164098cc4855308e40ea82a9042d57fe2739254890f232c24355e3822e04443ce9598abbf10ec01b80430196058aae9c13901f9573e17e8384a24b05cc89255b588a21ceaac8c44d098211b2ab0c71b2d991f1e3e3894ea8930994a2448ab8752) (q (ReplayFast.packedGroup 6 0x96412b84e307a61cca6a3c48505520fdc3be88c31ab24ef44a893ab2ade0774360894924f623fc3a2845118b234f45cd949314f232b269ecd53188652c46c48b1b0e1e32b498582c51095310ea5897c092871e2498c49398de2586a461c3f70b2a1df4a6b88c318861de4a9248c38efa0fdc2ca82a901be1d1ca77943b1b06165c26c89431272230c9ac8c92997707441364ca3829a0dca621c0df103652324b7c45108d924fe1528c708ab31ad423642a981be310c1548485127e199c1fb896f0ab234ba635c2e32ada4c2a4b7c93f07ee25bc2c28d3a9887206c1fb80df090a199c621496f8b1224fa154c0df090a0fdc32d82a912de353262ac5951aa5311664682a519ad0aa606f84850cce0fdc1548c439aa625be2ca893e8553195c154893f07ee132c4b785931a7525bebb180de927f037c1fb877d1ab252343be80df090a199c1fb881b1bb91b961e483228ab316242c794511b39152e3a387410ba257da268c78518a90fde1fb854b0b6a13442a5859701be12143be87470e82310c6378ba70b7616f499b8d651a022574afb89152a263652268c0df0efa524c5199493052a15642a5859701be1214372893f0b5216ec2de83af066232bc64b84d12e1e4cc4b9a896e8dcb121436085590a96165c06f87850ebe07a41c885a90b7616f41d4833118b6311426984d10dca31aa62ad4332969310e2ca855891f748dc99b455b92b24cda2acc54b0b52037c2a58785090a0fdc6218b9718aa348c62693370ab625744ad891511e6544c47d855898870fdc6518c430b1a2e3a651c54b0efa315469685bb0b7a34849258ce898ab16d42a54c4387ee037c2a58c4303d216d46264c4387ee152ca4985b5193d19a665081e9189d0fde1fb854a8ab716d42de8ce08ab316d469344d18e061dfc3bc87470e825cdcaf3840d29be15642ad86550cd208f400796dd0d12134405184a2972f16d42dd8d14960f07a46264ad181da348a51cc59319c519b6336822d2add28ce65f81e918dd0aa636587450e821bc433c92ad05521caa445c54d066120d666a81e919151cde1c1958d1115152e39b858b090a037c39b8ad11466152c198877d106a28e2568d7352fa928e6a178d9b1b0a53bc6be4a338b2a1cda4b7c81b197524fe61b949316c9246620384a091f71714a1a48db81c6057241ac0df0e6e152ca284823871a2bd239bc48501be1e144118737072220d239bc8db01be208c242873715f6246447d8ca692331b04bea86df0cce25749d588ff252a55bc386870f07be077425682c52ada1b6423648fb8e6e152c40d8ca091b7208c24286c10e6e1d7c46d83992a1630ca46dc0df104612143c2838f106b4ef44a4923707521fba411c77d01be1cdc655881f83d2315a39bc8230efa1cdc24280df04be51041ce9345103e3542411c73701be12143bf87790efa2c6436188231aa25d94bea86df12ba23fc38782c929262e62411c77d0e6e207e2a5881b1a711cde06f84850a96524c39b944104be0e7440f8b91268a206c5ca481f890a037c3c2873728820e743f78959104a4ef44ae89150a96208cb73814728820e7412f80df103e061c3c28835083a310a41ac6ed0f0a107441c8ce329de337a411c48501be1e1439b9441073a1fbc4ac8825277a257448a96e7028e097c40f858d2fa2338240fc0df090a1b64a7087450e86188440f8c53041a5eba40fc0df090a1d143a186d929c24af43108d468e6f524c06f84850d82152c3c2875f0e8e1cdc5888ad107621bb4269881f0b1a2c3a40fc3b112da25bc92a92352fb62c1a39bd49301be1214360875f0e6e1bb41cc82368e6f5c845b1468d8dbe1bb45ca454b8b2616442a580df0bba1e14242877f0efa1d1451b8a3b0d1a2e64a6783b112ba0d5c48a8d5118ae56a437880ed1a5a071c91a81470d96556420e834519d11a36a49854a8bef1e14bea95152969152e2c880df0a9607a43be85931955152e2c985910efa315a0a4c6f10dfa2ef206fc1490b26037a257d3010fe110be1c785f687c32da41d18b7e81bf05243bc8d491036037a163c59f2231052606f877d0ef205244038dde82931de43be8835178205241d68c8e82971e443eb41498ef21df46aa977b0ef21df439b8cd901be1dfc3a286cb02924d0c1a241498ef21df4688883517821a3406f87470b7a236c6c090090ef21df4a778dbb1a7a071c2de877d0ef220d45e0809f0e6e3364376868d0faa355455c8ab501be121430387490e82535420e895d12be48dc0a3814b029221ec42c96e7054e06f45a48205044a1b0c163869b088e323c1c1958d2a0e082c08486ad1baa207cb0d970310460fcc32b854b07c212bc21748db9a2211443c788db083a051c2bf48db838e236a39bc77d0ef220d45e087d51aaa1214303875f0e6e36043c784d90b7653544ad977711a11cde3be87790d1a20d45e08d55029a162c6cf94ef249636ec68885a9038e107494687372aa6215246dc81b1b7520d63bc877d106a34442de949319b20ea406f8d550e8a23ec6cf9775169249949bd89610fe520d63bc877d0e861d14aca8b492926336493287790efa037c26084850e861d14aca8b490d861134365949319b21d7c3a088a7275628e49bd8961114a4e641d488352662375241ad4df0cf2323c6c0820529091a363be87790d1a52246cf468d8ef21df441a8cd901be) (ReplayFast.packedGroup 6 0x3044a4986168587152c63b839d0586341cb788d6f0ab636ec3b68081166a0e543e982e907561e5c0868baf269a521c72985cf249a361c4a784dd11a10b0e403863b08f20e7463b83ab175e1c0421082c326da01fc1c044218ab636ec6da8c7707562ebc10286950ea2531c34d85cd08411a6e0408b350ea249344a788e112a224549d594c70b2e1d64370847914e629bc6b785d30f2e043497d92a31b5e19b41f9887d0cae4b743688da68cdb19b428b4695873a18ec1be466d89b234da31dc2650c2f2ebc1d58c768ab71ffc2a5cdbd075e31da272d7cd1b4d02060408da71a921f9c6dd44b1820659eca7e44858e024de21f1c6d92579070e36b92468103184c0e18c110fc229cc5378d3701ee02043a487510eb24e04b948c7726160f8c6de87ff100e1be46dd8db51b5e19fc1cb865921110f8e36d8791038630443b889291b761b041cb83af09a5020669b860704be0df41da8dbd010216546dd40818386304404083e28387037c49481c286975b9c17a94c52dd2500a0e1c1c31b0e4abc6dd41c3a882070c6dd8db50d7a1b641ce96e7028e097c3f08a7314de056c0ac845126264c2ca4983b50db62ebc63b8dbd0f224b844ae8959122a23fc412834b1b4e51549de8daf030e4af420e8d06888f01e401341c3888e1bcc6de86f11b5e1e3437a8d070dee2ebcb7381470b7a027ca6a895d122a31dc10681c32789112e2c58d36888f111cab48dba888f5104b738a7314de55fc210d2af1b0d070e37694d512ba245431d84210cae257c42c887b076229c4536895703760a9c11981c3049a59ac59a93152942369a1fbc7df2b590f8e3ea943718ee2ebc3c8962d0ab502063ff8dbd0dae34dc92387492ad230444088a7314de1cd426c84db1ade361c9258d0707c63324a1b9447246a2ebc040839d028e59ec04f841d01ee061c7cc43e38e6a36d436f83e312ba0a5c98243e39b6a136c6c383e30e721cbc3f487d5275651ac59a881d0dae0f1c6d386bb29a61a6c5d7824b05aa0a2c0ee86190cb2571c6d743e389b6361c39e84d70d3211142bc857f07c6051c1d4837487c7165c39a937b12c21faa1a6c0df05ea5e34b00431f81be0c9418f832a85e317a490d4257a6ea30020a8cfe70362432a06fc0df04ae05449c8859104ad0aa63c5865b1cbe544a0f1cc8b054a3352002c22b059e2204430882f000a078a12bc2a90b2605441a68257100e34d212bc3f7069a1df45688257069a328417882a9090a1b040a8875f0e8a5dac588824f071e255462742f185520d3417885930b1a348a178c2a901be1214333834d0d821f4c303830107c612c437084e512a225249d588ff24f64a54ab78c250e1e00bc5128b9105920b2c129869b088e112c1c882f119451396154848509c70e449de44b1869a12c41fb8ce2896333940a843f78b260aa21f1c2a901be1214333834d0d82095c0a8877f0ebe1d1c6508b710dc60f8c612870f0e1a325416484ad0dfe173c22b8afb094e12842c086d9282e4804049847087c7199c49388f312865e9c64e43d3a6ea4ef21a6c80902a10aa60a888090efa05443a082a907a60aa40a887410efa0d3467496c7073a34e412b8cab01be12143af829518ae1e2c17683e31a5a167c49e8695114e549c48a8d210a9656a21f1c77d0ef21dfc0a882a9069a33a4403976518ae34e412b8cab01be1d7c3a384570b02051c48588a511e6250c9258d20869b0aa43be8257195605443a0834d07a7515c5cc434d9a72212462b42a98efa34e40a880df090a0d3469685cf0b9a33a469087890a924f84154434d8efa161c69c42a9900e354212cc5931a69095e12b825902a2524c40485931721095e12c81511012095c2c98c4e84af0eac12c87410efa095c0a89493076a4b5cbc486ad28862024afa94870552027c51c42a99f6601ec0868fe1038e345a12cc7410efa1de412b81512926037c5cc83b525ae5e2462b86ad288633a440483ab2bea027c69c8d210ac25ef212bc77d02a22024568877d0b26161c696415191860fdc62c848507ee1df44618d590d820aa43af874701be095c12c93bd12a24eac30b956f129249ec4a788f30fa6181c180878b0f5a1eac3368425069a2e6ca49881b195a34ec176894311a20f4c1f188b911662194490890902a2054c272434d81be12141fb877d118635643a382a904ae09649de8951129249ec48a8d892a2632b46a6874907ee230c3be8d5904ae1b2c24286c105521d7c3a380df04b24ef44a893ab0c2e0f7c3a2956f03ba1bc4635858d2b7634ba12cca43147e0e441cc8cad1636524ca2082e317363164aa881dd2ade241c46e95131a9a1634378979d1a5d095e46183f70efa3564154848504ae0e441cc8cad16361b6412f944104b2249c45d956f03ba4c2212cc8c307ee1df46ac8257072232b41cc8b1b2882037c62c878b29262e6ca5896e7028e0e7412f86d91aa612143608a41147a0aa43af87430e1e1c3416282cb059a0a2c0ee89052ade56c46a6890727560d3495e8853128233ac3d584b30962027c0c388310b7206ea12bc8c307ee316446183f71a8e34bc24282a90efa35649de8951275655bc0ee86c10ebe185c4a4927b129e23cc47f8d530fa6290451e80df0c0e1d143c587ad0cda095c65694931736310ca588d3d16365e6c387425791e61e2c3d6834d02a60bb41b988d10d26)))) (q (q (ReplayFast.packedGroup 6 0x230a47ad3130fbe037c3ae84ed2bd2009a46ec5e522fd230e23d88c30b4e16e44048d6c9187230c9c285a319e9230e40493851a0910761d8841c80a7012402948b3822249b2429c6b50d4a5fea1eac44d08ce0f54252482981921fb649d83ce8fcf0ebc1d88b688faf167c2d48da08fa724a43a4837c8ce319c42c88d4e8eff4da4adc82a68efb5e3c35595f48ef30bb492e4743871a512a04cc6e9013119c6338829684f31bb413c47398dae097ca7f92468dcf1b14bf34679830e20e2338c8131bb616546a7466d8722490a272c3a1290912160539417292d112e0c9901285871bfc25542979a9236ec00587ff1b79002e0058cc9052e35246dd84e50896361c2428dbd00163324a269251058512166a484848c7710cc20946178f1e16ec3eb44218f261082309c0df0fbe1abc22e97448b031f7cba385808ab7037c3ef84e70b9a1e84992978e89bf1e5444344858ffe36ea203c82906e50d1e306860b0d090b0e0058cc90752156c2de85bb1a0e492c6b742798fda09e4398953484f34c1439687ec840f0e8c970409d8d7a1f9204cc39f1b1208348fe82a08103096c242400b94e629bc0408b35058609e49a9958d175e31dc0058dbd076a1ffc1bf8dbb05ea185c6088735072a18ea005c081166a09e49a98baf049a31dc16186ed001636bc106809905ea0e0c35686b5080e2574a83887b122a341c153890f2a2e025c6da83f326c5026613c8c7718220ba49a98baf001636bc106958d043e1e443768081166a0934161809d27320d04203895d10f60a9c48781a51b6a026488f409d84f24d4c5d786ed12b6101a04cc811072a36ea005c27926a65634005809d0132304417a83830d5a081c1f483470ca10fa606f8643042e08ec192434784f20bd406f80812b1a082c1e083248417090c0fe420784f231dc04c8c1105ea29bc53980df05e635bc08685bb26a62ebc376840712b623843c883f30416145a04cc27926a62ebc376840712ba21ec9d5895b01022cd40058da70c0e31dc3c887d514e629bc174877125ba234432b8099040e1e8c6b7820b89ba48d46c3420784f24d4c5d782c301022cd433c864f1b6a1bec6078d068133002c6d3877101022cd4361827926a62ebc376840712ba4eac0f0861b25ba109c63b82e912b64e6443d86330f2256341618a7114da081410b86e7121e0d0419d8221013219c4090965c813b002c6d382792b1a0b0c0408b3506fe0e043a882f50d5a587c60881e1072646ba005c6130c6609e463b879126a62ebc3768081166a0934ac682c314e629bc5388a6d080e25744ad887b11fe23841a38c1101be0bd417983831ade1ab413585bb021a0fa46da86bf0592243c60787110e1e0a8c102820b040e341c21586570cde0274328840911920fcc013851701b6137c00543e984f20bd41c186ad0d4a29bc53980df05e635bc9a986730c56190c32883f30cd90d1e13c9353175e1bb42038959104a020459a8347102249346dd434784f231dc1749353175e1bb4203895b2732257447f887b0c2618cc3c88081166a0934ac682c314e229b46da86bf0592243c60782a3040e341c04c86fb2f0635bc086833d068e1c441f4870e8e6b56341bf83810e921d4417e86a50d5a09acaed961b07aa009a373c27918ee1e449a98baf0dda020459a824d058608149f544f985f609a41c2440784f231dc91592871a0e16ec2da8d6f24a6361a13cc6e703ba101c1bc844b1b0e29bc539815902b64c4c1618081166a1f841da83b31b7a31dc5d78791049a1bb427c87350e8618846da86bf059209e439c886d0b2e5d6a3a1cbaf028e341c0c2841c8e6b13e420383b3175e31dc1da8dbd0dce0ddc2258d870586020459a87350e86341ca02922b2a0e027c4ae8daf1e3621ec3dd886307f6303c06f806901a636d4a5d82028e871cd42258d8702b6056420383b3076a36f427c8baf0dda31dc1bc8a6f14e64c4c16187e10c42172c6da8739aff236ec69b876b20c51cd6040844b1b0e056c0ac840707660ed46de84f9175e31dc1bc8a6f14e64c4c59a87e11ade4cfc2dd810d21e23ce42ec88630c4243641648db489f3020427c8b348dcf112c6c381590dce3044399c0df2b6d1b9e20383790896361c5378a7302b2056c9898081166a1f841da83b31b7a31dc5d786e71b6a4ab431086f10e66341a373c40701022cd41c986e71b4e07841d98baf05920f0c8ce46e7880e112c6c383012cf634dc07b83b508a20de45378a7302b2056c98987e10da21adc0408b3507260ecc37383c520951b9e5d786e71f3202bc24f86212ff22072373c09f034206646839087204e172c99f469ba04e06647cc44f987320e4c6dd84e5afe23042203c6e7080e020459a961d12525fc43bd8d372cf61394608440781022cd46dd83990d3620745398a6f0896361c0ac815b2c3a009c22882c330021cd42e584070dea13e239acbaf1a0e50146b44733aa0e36ba373cc770d3636f40a382c31ade4cfc08686e71b6a1b7c41c870d830e43aa373c2c301022cd48758811073236ea34dc69b089611ec6c3469b98ee020459a87ff1b760e641618d6f267e04348754695a00e45d40cc90ea8d233ffc0cc90e08c7736bc10f94668c2f369cb0e82c301022cd46088201072a07848d745ad83c23ad22adc90318ed152e91b88f509ba16b434893b888431b9c97d42c38586) (q (ReplayFast.packedGroup 6 0x2efc76586c10dba16b231cc60d252e1a9c358860b0c22016c02189a703fa0b5415e45adab6655ba2cdc60d0b3637641e98bbb02761d643a285ad1dae18e433183272a622416b4b89108cc718345a2860b1b8a184410093b1184d18e6306813b1dae1d64a1b8ca5154a2aa435386b10c161a7c308860f0e8a0b54145828f252e3afc15e83372a7201dc72a80272d2e03a41938e7303fe05540368d9724a6045a2d6c60d0eb250dc1c88ca48b370f4c3068bbb0eb2182cb478b45286e20444068ca50cfe2e2c1c68ef0898b078475843d387a618343088295043e182c26285ad0dd2083476083c3078a3a3c3318cd119ba166c3b481dd120a335c40b881b19b633342f686388cc73afc75d86b10eb20e0c5478663030637b2331cebf02763af43ac860b0c221d143318a93064e080457582711d5d2a4eb1f805707f52a3e3ac86b107063afc34f828f02fe38c4b4b963f1ca2010c0cc8e108cc70c04b3b96948b5b13141e9860d0d4e1abc35887590d3e2aa45528ca51bb2198c2d649119caa0cdc75f45ad8c1a182c6e286b10eb2184496b9447184e2d1410085ac8cd71ac43ac94628cc70e0c9b8858d1b2d13163068611052a087c305968f102220345c5867f1d923bfc10683c3168a5f3c6e943d382761d64305860d0e8a131433583d32d1e20444068b450cc6374c33f83250592331c76a466b898a094c176860d0c220a5410f820d278a3b0448883c5249e3a3c75f816d06e90f4e176860d0c1637146ec839107a63002331c60b0c1a37145a28d95184d166e757813b0d621d64305869f0e8a3afc14583250b35131614a860d098a203440c88171dd6198c10685931b65198e3068611043e0e4475f44c58c1a184414a821f0276182c5c58c9d103620446b684c51d7a3b0411a83c3078a3aec7478ebf018204ac3358663157a37345608ddf0cba3092331c65b0cc62a3c5498c251b9d19ae64e860b0c1a2a8c5538dc51bae37643358c25871e4e0a262c60d041a164c6ec413b8c1618346f883c11b763c846178cc9073e3b8476084c506ca0d7409d9675184a38e41868eb4999336ec35383c90d6237c41e082bb0c1618347658bbb176e205c32d8bc2985f36ec3ac86b107820df4305860d19a2329432d89eb8cb2336c40b8cd6898b3c843ac86b107820df435383c91be20aec3068e5f1e1e3b8472f8f21041a183435383c90d6237c41e082bb0eb20df47858dbb098a2e2c6e9880d06be33241c58cb2898b0f0430686a707921ac46f882bb0eb20df472f8f211e1e3b4414d8e19041a3c2c4f58c2f0d3e1cac4088dd9071e0e2c5a28c271ade0a3c69b84c523dd3c866dd860b0c1a3214644865b0cb2324440b8c8c9e1f0e7c7854e5f9b761a9c1e486b11be20f0415d860b0c1a3b2c5dd8bb7102e196c72f4f0b994a08345c14dbb8eb21ac41e0837d0d4e0f246f882bb079630bc3068ec91de23b547568eff13d60a645c18b6d134a0dac19c8e8b1cca03a498980791b753bae6648ddc9d97182c3068bbb177e19645db4e5f9bae32441068bc29c5338a474f4b8b993a182c30686711716374a729ce53085a10ac7854e539e1e3c4a714ce8f0c6a3ab26f8c60d0c2258a26edcddb2bb234ea6edc5930b2235626dac6b10eb2182c30887451b6927ae4f58aa9041a269a664c60b0c1a33226ded65f1c5936ee0c18dfe9b6b54bc1c14daf9a0a3ab2617c7cb185d23364668be49ad3324c5ea838b188130be1248c2f1ad2343a6d5cda7169a0e445824da7871a0e6466e4d95a5ba23e4a224d87adb202526a6cd4d02fa05ac7144b4b8c1618345a58b409adb182c306951c998f182c3088c988b37166c6638c308b3735b42cd4d6f8d621a7c171828a9adb0e541c78be49ad3182c3068249087a1a126b2cde91d2209cc7464d4f85363a3a6a6d2e91c59351e34f86b10516351c76a4d499d963ac41398df09a8f1d143ac83251dbe3ae4778830704e22baa69ec74d0e8a1c8c3e84d37806a1ac434f828f03e6034c03945258c1a183c29284129a1f1abc34f846c9a0f0e549d84b4b9696196c5a24d05ace23a32675ceeb1d29339624d91bc999359bc6e74cc79b9e07845a64cb38c16183465946dd8dc61b745dd4cb3983e19646134c9d8c1a327221dc43b0b55327664e86670cb2375a64ec60b0c1a58bc6e64c99847e07f264acead2d523a4263bc23127ed31ae07496ac8c731e1c3b1865b283e18e262ad3e7188710fc26a4c1198220a5a438c24d10e130be2208346984b30bc60f865b184d307606f978d27e530461988d3a975f164c0768c1c80170cc40054b358662288a57dc393138129660768a5f0b262962568c4bf094529ce273943a92871e8427389428587115c1614a718dfe11342554a6d8dea0124021844d26c5290637596ca92c311f488949418df21e7cb9b493d872e0272446c88d0629248621a954f0a4a008c20748c3918624f44908961128216ec6be4941902625024b0c9211bba35fc2d188131b7124864b08ddd102624824b0d24b12c216a42de8d049473190c14449618b7a204c6d54943808a01242a0493d927a230ca77894292ab0ba41a484f6928731542d485bd249634124a0c5bb0b5235b249ec8c318aa16ec2ca8d1c924336e42d3924b1a1d243e3a8918892170b5414649098db25682461c8c31012331c2d185a71966492c64c48c3876a) (ReplayFast.packedGroup 6 0x11fc30691bd1c5a27247518ea90d5e1d5c2bc818b0bc237a444c97090b552af60228abc91331d343ab88991416150455ec0e90831272623389c8938b037444d89c4954f05040e549c581ba2714488c9110b552a4e06781ca938b037421d809701ba1a9c357860b138a480425249c59d463a9c4e280dd0e9a1d5c305860d0e8a46f474f847d15261064074853d1c96143c6788cf3154a3ab4714865b19ee37c43e84aa58c16183cb084a93920a27ae71689c9831637a2482c90501b927167518ea7012e1a9c35780450092210c72584a5274a3a7a488c5fd2691241607185ab00de03fa44dc4390b55226667785af19f919ae357869f08e5120623f84811e0519762ff8d0e81bb19ac06e8e3b1a1e19740718e7b02de180c74e465d81ba38ecac5865d1d39210e3a68757008a012429e46dd808652b2335c0dd1c76343c32e8e9d0cc704e49f6465d830e3b9231cc0e12625166e2c38296898b0c0494044a98e4619fa223c6af0d3e11d2098c04302610f4e306860f0c750b462a8888b0aa9037616880dd06a71abc34f860308d903762cd8df7019e111c2628ed307a63b6c09386a70d620f14779946d0396599409981411d860aec72c8f0105320ccc1a980dd16c62d9c44c85450951166e0c48ee4898b0f34168444787a63b6c1848ee4883318443078031088d0abe11c82af26510f4e1e582d183023a7215ac2b1282d07ce3ac8745064e5a7209dc0b50182384a07cc65b0cb219c205ec0bd056a0f4c0f9839d0d621a7c1d083ab17060b4407c82d5051503e605e839d03e60f4c15a83ab07422e0c168860d194a2f9430584c502762c1420c81e1069227ac07c44c5874233421e9c0bd073a1ac43ac837c85a31a9c358860d252e5a7415d41f387a61834308821f017a0ad41688333066a394402284c503e63afa262c2b5075602f2168c60d07a6184410f813b1d7a1ac405e839d25ae0ad478782d10cc63b5a1e9c0bd073a04ec35386b10eb218343a283d305764a5c19243d3817a0e7409d82d507a51066582860b19a204ec3088201098a2f921e9c6a70d621d643a29531064a331c15d42d1ad1e0ad405e813b0c1618341688811101a19fc5c595311dbe0ccc76440f99d623ae419980f91d5d0b46308968f0c16080415a80bd02761834408880d0cfe2e2c76f83331d920ab46a342b582761d643a282b507a65a3c57b8cc70cd60c941688c41070e2f521e9cc93056a19ac62083d3191a0b8c57b8cc7071e0b421e9c2b50cd6183464483d316da1ba43058c8519261b04162813b0eb21d1432c870f124e249445d88252ade4ef40ee83251ad10f4e15a813b0eb21d1416a8af7198e19ac1928d6905a3182c642813b0eb21d141928418856b1834644860b190a0f4c649859b191a205c648865b056a0b422cdc3d319261834644860b190a19642cd82d185a23b5405e839d0d4e1ac415d8ec905322db22cdc60d056b4a5c15a43d385a202f41ce813b0d4e1ac4306968f1022203457b8c8d17163b541648b6d05764a5c6a342d18c1618341688c931022203433f42d18b36182c3068819103619fa05ec0bd07a6206463d82d10b26324a1e9c60b017a0b44649860d19220f4c33f881b0b37164c63d42b58c16321409d86b10eb21a7c3a282b488334ec45ea43d38c1a02f4644860b190a196c77f83c51de2061c75642d18d3e5a3215ac28b064a2bdc6838bd4855b18343088239043504c601986110c1e01fc071802681f31834308823d043502f61e9869f0e8a166c31c8ee1248e04ec76b8759017a03e41a483c51d2a50dc5e181c710322eca07cc13b01f21d64a1b8b5e81f31d6476b860d0e8a0c941939297120902f609d87590e8a0ab472a80bd2d2e0c9a05ec131055a39545f283c31d9a03e406080b7017a3a5470b8df3026653eca9c811101d239cc9298a9281f304ec76b8131055a39541e18ecd046230c43058c1f0d821da45f280f911025e4c16740f982763b5c1e18ecd04625a5c71b812713922714305889b10860ad441783591de210643d382a5068e03e403680db02210ad64e28c1f0cba20ba156c13102763b5c3ac860b0c1a18443a2803d066e048475f821b043e0ad41569297044208f470b8ecd064a3bc405b89c5183e32cc32e82d0826304ec3068611060204c475f821b043e0ad494b806d1c2e38d46148e55034a03f4739413182763b5c1a483010c16184419b8e550dba0444036813103fe3aca36ec30102763b5c3a6860b0c1a1844307874501c203a47598e732cc207fc77880710c6a3b9c20884130a4a494c3e88da102aa336a31cc63907a61d6436e8911286e2a8e5478c3107222f92549c15518112a3e1cb838919b924465e2839716bd1b7609d860b0c1a1844b4788110402203433f8b8b1dfe0f0c6a3463987a604ec3ac8745064a18e40f9c60d0e8a04ec3ac8325252e1a9c358860b0c2207cc663820b12220e441c68ad7169a0aec409880d078a2ce45a586dc922324446da8b8292231d1409d8759064a182c308820b198e183494b86a70d6250dc15d8b051b4e2044409880d078a33345c586dd838e3ab22d6ce511cca18d472d41f38c1a1d1409d8759064a4a5c0ee83270d625a3c0f985ad27260e0cb4b89110dba053466e49119cda391c19b8e708dbb0e442ca8cac8cc72f141c88b828b5b5a3c305860d058a0b541718bb7178a))) (q (ReplayFast.packedGroup 6 0xc4058860d087e013c70182ad1c2218d454181631c2a0cdc63e404f887e001c05a804b017a386c1e8813b0b023894308860b2516383c30a80310162011409b816300e6385411c8e110c6a013c45c83e4809f0734027804d10d6219446482132d720d2433740bd800e04ec2c080b500963894308860b2516383c30a80b107a610cc230848d1c420124003860b2496178c05e8abd0a4a381c70f857109fa349205ec0310e9a1a9c3ab860b1c0614ec0b18e15055a384419b96df18e5012e02580ab891e1182025c13b0096001c021963f0eae22fc55e8031055e1604308860b25161d3430685412c8206047138e431c5e38c471e86150c6a14446ba404b808600c403b931302760abc2c086110c164a2c02580b10eb210ec05e80ab052a0aac2d584610cbe036c00386af0eae18347238e4f1ca2396c2d681cd07a20844652857f02ae21a2230c60d0c1e118232fc077006218e631c96908b5704ec03b843b006216042d540bd887600c403b813b0b0202f42d5ce651d1618e40b48e44817b184409d860b251601dc23c8493091e16ac0588197055e001c3a686a70d621d643068e6d1cd639f404681cd0cbe18d446287fb070a39dc652886b017a0e9c108465f8562029a0abc007005e182c30681cd0c2a20840ab8d8c8b5704ec05885ab1d0d160622085808b57065405382b11df510ee0c8819d2a72124c743413b818222bc09d804301bb06040b78e332c7e39ba003c0dd0876001a2a9c60b0c225a1c94593ae8953182c30684a88977182c30684bb068d001e06e889b000d12ee69e8682800f19ac00380dd08ce12ec06181871dd112ee06e85530b5601ac02e860b240212ec2338007006e5904b4888e92d461d5c72996630e9a182c3068abd07f614f4b36968f120a234c2ca8d771af2293c32f865b0135241647481812d0523a60c08e4091a7182c3068d1b1a3259a468f8d170cb2205468e45538aa6552c46948d98c16183433386611505233e0b788ce8c73011431c48d3800e05bc00388cf830e39ca2a9c55301b922c621484b711da1542457c0c1017637ba430c50f106120ee0618e1c905f34cc32d8d30901f0cc45f6428d9e265ac4784400781ba0a34003855301921a9c357860b0396180c2fe880f24021282407c6af0d3e54e423947278c1a306c39380f90cce3082003c28d000e203c700818d1c2d203e1e28e192d2e483c70181a71c0d155e2ca88d8898b205c34144bb954a0372146c00701ba182c3078e0b2c22226c756880f1d1a08bc0168043006e18343088ea308560a3421d8ea70aae3a4464a883b018a12ec43088e91c96038498980771aca58a474784c5254112ee06288d308763a9c2f584ba8aaf0a3421d8ea71d463ab402180370e9a1834308860f0e8a0abc7478557017e37a403b80270bd6038472583c91d261f443d48337052e321c3028ce51c51155e4078e8d055e3a3c0e680cb051a10ec7538ead1d4610ac117802d008600dc308860f0aae37a403b802701c2392c091941906720cdc74c83c11d25155e045866a851b3ab4751842b1c5a155c6f480bf051a20bc09381291d26577c753482f901e3a341578e8f039a3ab4117802d006e4ba41578e8f0196010c03f8c6b1c96506419c82b51d310a3675185571bd202fc7168ead0856203c746822f005a010c01b86a70d621a7c7488c950e5635941468979105e31ac725811d270520be6a68de88aaf38b42ab8129115d155e02180371c5a3a8c756880f1d1a08bc2ab80c51d225a84158859918d65a022ccce991d1a0abc74781cd00ee031c71686b10eb21d147258339041e3a54195837d10ba0c34111838d178d155e756880f1d1a08bc0168ea3085616649ae88ef105e234c21d8e2d0856182c3068ea70bd613fc25d942d0aad166630580410b3122be21d8ea690773a4c756874d0e8a150c3d487d11075203e4078e931d5a226c3a686af0c161a7c308874508763a9c3e887a910764a2c239483b8d4e1a7c64a872b0ce1203eb4587fd9d2a063471647278c1a308c60d4599a4023a7a2c0c60b0c1a1c9c9ee447f9036072a003c47f000e15be733817b1d29001e23f80070ade379c0c78e728adf05ec0bc8df289030cdc4ea4007812e037435386af0c1a033c2338007237a4bdc25385c50aa6072a003c47f000e244406e40a1814233f42c68d088143164c2c38d00800f037423384810b3210ec0d687570e9a14dc3ac87450b021abc3538097094a182c3068e851cfa39fc28580b90bc233c46798ced19de16342b788b1115e33e400388cf2d1e1ff4407883b161202f467a80a10d86093436f93a912391666743859902ea390a2ccce8708ce3c343a68757087614dc78881a52c4e398a240c467090239fc0bd8ee88903183423c91bd08fa39f40bd8ee688ff025c06e86a70d5e183448289c508fe272423384a7237a12043a689c9157a1d5c30680dd0d4e1abc04b8467094e46f42a083ff2d1e2b045758599017a0f143fd4aeb9c86063477645998fd2183406e91bd0a1a1d5c35785790c021662560c6a70d5e025c25387570af233b42c68cf8939327246f1818f1c6d27260c5818d1be5166605e874d0eae18348de85410b324e849d1448189023c3423e8f068a1b590c4e4850b0a1a396a4e4cf050a22398244cc13329c911fe4e28905012e037435386af1d5238b44e484a71d46) (q (ReplayFast.packedGroup 6 0x524c4d6924d072a07841a482e90f8d0cbe20c82b104460aac3b087850faa018401b80630d06253c479846906ce0cbc51489dd13720d241ca84890f5d0cbe2348683129249ec20c82b105560cbc0f489a907525112279c035006e5cb2197c035006e0cbcb96448991120d2417484f70622140476c432f88d21a0c4a788f30562088c15587610f0a195c3d5832f0a8e273ca1589ac865f1a0c4a788f304460aac3b082b10f0a195c3d585430f5a252491b895111fe0cbc20c86c500c2004424483491396277c4e98265076619cc3d189e10dbe5f54ac7859725624df2244c68305560ac42348949246e0cbc4d489bb0ce626f41d7963688d30aac01a803729261b7451489dd054a27ca197c22308321b1415882ab0ec21e143ea8033006a1824234895d12b6256448a88f3104a49343f2838f0c66142c24487ad0f560d0c19189a9135a0cbc279446988d21a0a36ec6d12b011a0e11182ab0ec2106431bc6c507321f92319c9b9292627ca234c2b104460aac998839d00be018c03080650c664a4c20c87850faa253c23486610a162a1451489dd0dee0b7415282bb04ca27ca285c609006a00dc32b86610c5a18bc36380df13c228b44de839512a911a64a788f312a22454158822305564cc49b7859700c21d843c2800f0f5a1eac31b84890a860fcc285833313a6044429c4419855a084c4b642ad8b2a088a155c2230b2a28c2111c22305560ab4107897a855b0aac111820f12da0f4c23489708557088c018803512fa096c36c890a84470aac55b8683138228dc1588061006200d401b8063083227ec3f082650dba256c41d836706a6088c37b82dd2a12352495682ac8447018c03289e505622ab4a548a8b0c16088c36886fd257a1adc22882ac8dbb23cc1558a37156e10644fd868313820ac43c28765006a00dca1b874913ca0d4ca1587af0cae222c31786dc88330da420c483b806200dcbea8a41155a542450a43d38daa00c401b845108e90aae155821115120844514980907a511a6409858316690aae15887e910ca20ec43588690b2e11a4bfc8813055511a63b182b10f0a1b0c1088033006200d4031806510220c8c234868906861b7c33395b1295609c41398f8090d3219441d886b10260ac444585f710d211a6408949308d121aebf889ac9077219401980352f8e03dc41d89ce90d320444de4865afe226fc0f097f1137e0e4c5188033006a498242ec031006a00dc8d58f7704e6476241dc2111452084c4b694a9102228b2410c2bf25c60ae2341c68305611ff64fd81e913c91b7640d86cf9516199c556468393ca07a4a4989fa8cdf1694520466b8cc22a0215ac2b508e9197e30389308c7309d48d145b1900e2ab22d6c1ad034a43322d5cfe903523ea22ccd14b061a45a229dd10f29e2430a158c2b1100a14ea2b8c5a32be514ee158834f147e202c2c88a7c82a70e4c0a996728a4b1ddca29434fa7922b1a15ac44d09a90ac615a834f05611446793904b02d640da21dc12b20f90d3e1a7843b101229bc3ff858f156d11a64fa82a513c110ee1a79391056a0d3c2c787ff0833279415289fa87cb09dc4b343d3877a0a941e8c9f3042227ea1dec9dd042227921a7c8090ffe288c2c98a36856b0d3c15a436b8d821b144ba434fa69a0ee413283810ffe1c041dc8265069e0afc16e880914b2019402f8031006e173c26a847686a727944e08349156d0d3e02f800f001a53cc2e780a8856b27a455f8a3f2926271c1a4806300c20d9c01980312e7e3c940c79078856327a451f8abf054a280a157c607123621b49f442ad942a16c452f42ab938e26d42ce89b0844700d401b86d12eae18b43bb868684270b54b8842118ef61b3a107c25b0dae5a7a0e6c5bb0b7a281a0b6c5b50b7a2822004c61500120f920b1c29b059d055e97194cb042d04eea8280df2dad04c60368071020a03fc06f95e081db0c2c84440db8d3e1d14923807a809f001c1ef83528097012c0268603009e013406d80b1012a1a9c234869f0e8a491c05e40dbad1e01ec02540bd975e03b41a740bb83d22f62026c69f0d5e001c1ef846c8097012c2b7804f0096001c1ef860b0c1a18440268ea3017a106405d80470092382c05b8e91251616046d78e29150502f602580bc809b013c025804d0162182c30880b9018a382c748813125160ad42cc40bd81c61ff205dc0310c22183c36e40b58e9a1d5c29e84332ccd02ae09c81ca809f001c1ef8446809702ec05a804b1bf637840278de5015606446f340ab917e06746fe404f8176012c09d8dfb0b0237fc05a8de1055e37b40558df90c6a013c0218c6b0179013e003860b0c1a00d40278a80817b012c05d813b016a37841578ded1bf616046ff80ab1bf218d435887590c1a379c6f98383194a0dac6fa82b1259a065c6fe404f8c2a37aa025c13b0186012c41d8043055e3ba4762804f017a1844305928b1d6e58fc71f822304de218a05ec0c300963ba40b68e7e809f030c02586110276182c9458eb710760abc76281cd00ee0134058885d017a3974107804f066e3bd41de8edc817b00c455e8638809f01340588339041d012e09d82ad016a012c02780bd1c36001c09d85811c4a1844305928b1c1e185470886350792387c712874d0c1618343a287d11c2a1ea46e0404f816a012c05e8e1b000e04ec2c08e250c22182c9458e0f0c2a) (ReplayFast.packedGroup 6 0xc1c184906689131e14155830513ea12244de4469855e08443c28419060a085423483d1137212261c4852488d3018c1558065055e08443d386890f0a0c1437680330ec61aec33395210e1e52ac1d38927135622ec076861888330aac18286ed042a00cc01a832f06260c8c1a184190f0a11a44f083bd12d21d8c35d8667059252aa234c2ab060a08541d681e913ea25acbdf83d088330c4c1978489060a1bb44bd89e313ee0e34bec42af842a00cc01a8419042a270434182af0556054c02f803500c611a44be82e515f64672234c21508d22adc3b382ab155a0c1401a803709ee2a2c36986290c5911a634182ab02a6017c018803500c61b3c172971308d11b3e34182af060a0854019803520b24674184919b078227941d6919e8d0708541558aad060a18ce162842e8c53195ca3d89e4855f08541558aad060a054c02f8033006200d401b8063055e0b1417283c92e260c8c4e08469156e1e143b384f715161b4c316969f0cae097c4fd83a70a4a0c1ca9944f78ece0854a4e89e488d308541558aad060a1bb4018803709ee2a2c23486bb12461c4425684718db211c2157c21505562ab418282af085f0b2431442af842a0c142178ab70c660abc49146338c6608541558aad060a1bb438784f30d9d18ce10a82ab155a1afc314d71112f913ce387865709e510be10a82ab155a0c14376881908d2248c2178a8b0eee13ee01a80372eae18bc35c958688d308541578304885f1aec51b8a7700c200dc032870f0e22195c32c861509662a7c50a94df14a2158c2a291f2862b0c341858f74855f23ec4f242ab902e204410a82af05560c54030803100ca2adc2178273103628dc2b5888b1ef910be10a8811055e10bc030803500c60d9c1a991a6855f08544088315006600d440b8ab7055e270406f926f0ff90abe10a82ae8557204410a8033006a0aac4e0841981be0c8c93789e506be27ec0f48ab6855708541558315055f0c0457d42ab860a0c541268707042a11a440882af08322a2c15584fb153d1496175953689f7085455b878513821bb44f28353075a0ba4ae442af842a204423489c1060a0c5412686ed0faa1b0c0f082af088a00c401a8037233a1ca4390847088d32044217c305062a093437682150626279484b89fa87a71d8c01a885d233618543d64315842a00c401a8811125625f2182c31506090cbe01980350dca5c4218ac0df02a600cc01a926f130e262c0f48489133d0c160a9821513420c14408899a860b054c4c681531306054c10a89a10422265c35d86df0e0e1dc40198031006a018c032831512ca0a24162880d133e1a2418287850cce52ac076c30701d90c560a98215134208444cb81e1101a0c160a98215134208444cb86bb0e0e1dc430387d5006600d401b806300ca267c34487850cce56c430c90672372241c27d8304842b11a41978215062a10bc9e082c907a6272a217c315042a11a40a9842f13150c560a983150b2a263218ac215065e1af418a89cb072209e218ac469065e1b7c0188035075a0f4c83182c5051225ac0f4831512f511a63af876b0ed2142c51443d3865e1af436f8031006e4cdc4ae88ff2ca61c4210ac46902a60c4c314821513060e542924215865e11a418986290d7a1b7c10a89cf135a1e441d683d2842b0cbc3838469062618a4164805f02a6018c1728033006e18cc10a90728c6711a418983990c530cbc35e86df02a625944b4896d12ce1e441d6876b072e134a292c1530b2a26344d6876d065e02744a49237266e4f1a234c031006a097cb0b4279874e09e2217c42f130d0cbe19785250c524eecada84688c5300c401a97130e7514962ca8a2c89b7097cb4f446992e216144b9427984a609e2197c595065e037c0a9898d0a1628a43b48313278227b2197c595065e4f1a1e9c76d2fcd0cbe0a989ad249a252491b933713190aae36382aa862b00cc01a93cb27290c4e01980350563037c93742ab806a00dc9f7422382a600445078a4b2f0e2a5a109c2e90cbd054e0a985950555083e82a909b0be2427a0a9c2ab056200cc01a81530766524c109832f138225f41078a8b03c203dc82e83af13c9083e11187770a15054e155822305621f540a983d113f6181c3b7820f091225ac4d581e113961e44174839301ee0c5444283d31066136c4f741538626054c4f2438792ba23fc5dc41538626083c4b483130446122415583bd13521dbc07b815307a6275a189c2130c661a0c15584690ede181c31482b10f2200cc01a824f065e27041c381e10626149427d905a88d3088c20c821108d11a0e4be881112ed18ce10982230c6620344be46338562081c1588959249e5fd2314c489044518264be821112e914964be89c1212a23e4922442f8f2210ba285c035006e1b4431845018dbe1c3a27bc035006e1492244c033006a4f2a234c8111509106601b8a8b0c522ab2155c2ab04460ac4030805f006a00dc0318065139e28a410886290eee071451b8a2d0c5e18c494986bd0dbe195c34e86a50da625b420c89ad249a0e543b68951294a23fc1ce937288330ac4a4989ed055b0e64bec42ab806200d415582ad083228dc9de88532c2e0e644b644199016088a197c80d04450ab651182230b26203451b42ab8562252491b82ab139e536c2d48a2285572064111c2b104460aac3b08419065e0ab44e781e913da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xde0078215100a4f22018c1e1001a037c018850b13e500c6006821502a6018402f80330062004401a803700c60194187821123c62a54b88821713ba0c8c49582c5073e0d0c1af9523150a23f437183d115010846187800f001a0854030805f006a00dc0318065060a0844ac08a9512ea0e3c4ee8d89114e4dec47f895304462a244008a850dc60b241894223ad8a003a108c00d01be0844285897484230c141878253001e00341c78211275a0b9c11186e305920c4c492924f10de0dcc0bc827c8627003406f821500c2017c031806509f6201454a4223801e0e3c187832f073e3624a8d937b12a61f941118a288423003c1c7830f02a60044031821706262494108832f073e36249bd89530fca1d841118a88865f277436389e08423003406f821500c2017c03180650e0e1b8c164870f09f6195c54a8a8911fa0842189c00f249e20946c487e50ec2278a187c00d01be054c2858996860b003c0068035006e1ae4ac0836a844700d401b800d01be18bc32b95810d8e003c3988761180219c44538675122a27849e28a9683c30c4c00641159f2a41a414f9074801f078410a8ac7001a037c28585b103c2054c4d0863303c22a2c383806300ca003c34481e102a626843718215158e00340088063062627ec10b89e504a60e7c47e8879153d003e0f08215100a2b1a006c05f00ca0034182800f10121354018803708ed003e10a81e1069d003610a8153001a26941828ab1022a2604164800f065d045610a800d03c22b1c08a859314f904560188037097e1134238400f83c2085456386bd02a62694371924d10ea254454888ff09e500360a9800f001a20144cf400f801a088c1a982c505922014b88897a801b088c1a9800d058a07840a9842f134100361e9832f06a60b140a98061001e00341da97112de2259408a8991072a49344a78889065e1d9c3d3815300c200c40318367130e0ba41a4810d061e09cc79b400d844600340a9805f014e0f4c1a982c505920ed4b8887a7065e054c030801100c6085c1b3896906920eac1f243d384460d4c16281e102a600c401a83d313420b24144897c87a7088c35e832f0ece0d4c0a9846905d20f4c4c5838b074219921e9c6bd08d20b14018803505920f4c144896a88d3054c4c397a113950f4e1cf945a84470f4c18288050ce20784556815313360d4c23c832f00c2017c006801100c6029c10b89e106ce0ba41a4878b07ca0ed44fa838b29a2221c452889304450f96800829b23890f4e182839d2de2292c1a9815313360a644028671065e0184008806300ca202410b89e106ce29a42b4834929ce47221a9c479065e0c140a9835307a60e741f2899b076a27844fa947f0716534404c88a504464e640868797067a0d2420cc8050ce10f9640283530d7a0f4c1ce832f0eda054c1f28419076a261c4c582e90716199220cc6bd073a1db4a2d86e302a6004403183b5042e272c1a4878b2bfa52ac652865711f90f961ce8153133e516c1da89f687a720241e9879906a64e141f282aa87a75e242e496f106a620141e983e5148d0f4e030800f022a054c19783e514de264c4ec834907a50f962c7858514390ef60cf81b121790d4e0f083bd100a0d4a1dec1e1060a2ab40f081531342018400783bd0ba2294408a87f913ca0f4e1d5810d21b60f2487143bd83c200340a9805f014e26843718061001e0ef41ce83b513ca04444fd83d1153e1e7c24a83c120090f463ca95d0877b07840a989a1100a479455b8809153e279453b937f146d0cbe10a89c7101226d40f089c10b1e26b2182c1e1042a201c1a742af842a054c4d286570cb623f44cc42ab966a29ba04cc25301310846155866a83c31ffc10882151522203455f876310222ac433386bb02a62694371806300ca1a2401982af138e07844c09711058a0f24387892711761864076c0ed23f60c3483f41e182a6017c01a806304de0b240f082e523490abe10882151522203455f876310222ac433386bb02a626943718033006a0cbc1918981068627a4164878b29550aae333865b152d085615783bd101a085420c89bf0dae5a7c12f89f707120c1415783bd101a085436b969f04be27dc1d3821115120aac33886bb0d5a092cb8882c5083226fc3768525125a1e0c3c688a7292a2a6a1dec215055e0f4418282ab077a0abc10a82c9101a19c21dec2af083208541de880d137d0ef610a82af077a0f46406897a877b0aac1578215077a017c0a9806305ca00d40f0839323390ef6108880d1511085620c82af04220aac182815300c2017c018803500c61e9c1de8367042a0b941e88a8512ea26e4164834923ae466c13b8f6887a30aac182876307a20f4c164949d12cd0f4e03180610f4e0d9c0188035137a25dc0f08349234e09d47ae43d180be0aac0a9806305ca0c1499b895b11e601843d38367075a1e14a9089bd12ee0d241e94215877a07a418283ad08320abc10a86d72e225a7c162825f091254841e843bd855e11a41de86d709b50ef61578215060a1bb420c878500c60aac03282110f4e1a2427b805f02a60b9430483bd006200d43b186bb0cce4694a558f7323d60c1c1f246098556278227bc2ab13c20b14b888305059225a2234c0630556019415782110f4e1a243c28419060a08540198035091211a416282c92e2218244b589670ec6199c1d385252a66) (ReplayFast.packedGroup 6 0x234e00693209193003453a48c5801a5572179c00d05e522ee00697268817003420548b9801a495a457c00d2abd1476006851c8f7300343dc45f3801a17ca44dc00d129520f6006883c91270034b204887801a57e2442c00d2b5521e600695e490eb0034a1244e9801a13a2437c00d27f521b6006937090d700349e14869801a4e02432c00d2465218600692d090bb003491a4455801a1152429c00d2645211e006931e8d0300343404845801a4a92013c00d004d01ce006807290771f843ef81609067048c4304421841a1082414caf907222c32400c28f04c2097c0ae43e187c20eb41d38c3c8b6f1f74bca44218842244c2db47718c0e1dc4174892e895f1d5c3a787530e8e238a10cc4af013907de38086f9043104c6098806d00e203fc082802303ee0fc23bcc3a10ef11ff606588288fe71b0c91f47c7875652f2157c141055d002611780088f5f0bd460e47ad8eb6243a334c3310cd11eae2ca94d68c5f1bd431747998ea604ea3c4c7e1289112ee22084ba8f0304cc0e5477b8eda24f23bac5af26b5137e1cf84de8a4b1d8c29242ab819a0aaa22cc2f50111018622c80608587173c1614081876e02023b7c6df2ee513de1db84f68e77037ca2f446f81be11ba195c0df06550c9e06f83268e1f037c3c046e58b9a250a36ec0df25951b3e17195508d07037c9ea466b81be3bda332c25b2f55196e06f952e8c6b209c95b46338d562112317c44d2e910d1636583448c531d9c486460981be560a2e4c7a32bed0bbe44582ee8b63037c5d54569876231d2299c7632bad14ae3ef95548a4b1e14a9e450b8ece527227dc0df2ba913de12d8b3289130a0c4314375801a5dbc9b5436b907250ba0b6c043009205b4251859706ea0dac24485d508ae129445e86f50df613dc535899d149a49d41d8893312b623cc2c98aaf09b60f1c5178aab2f6a2a1a27bc16d06d6122402480430946175422b84a50df622f427b899514ce13ec53d8595144d13ee524893512ba245427d83c714c913eea2a89da89ef05b424480490086128c2ea845706ea006402e859308da13dc2c88a3a89e713cc55044f792521dec1f844f38b1e28aa26dc775248d12260b6924b0912296c2c58a26891305b4925848909b616142c18a3a89b7287c2c78a60891305b4226804300920dd400c805d271e491a1b5c16d14fe1224925836a891329fc24485931591122626d84890d56010c024816d06ea11b437d8aa90dea2acc53f805900ae016c02e85eb0bde203456192410ad219840e5919689b712243558043009205b41ba846d0dea1bec4068a5715522acc53f805900b6017456192410ad219842a4922e8913010c024816d089a12921bac69d0d4612920b6c16d09120dd4564448982da164c53f4375878e0dd21b9c19f036243220b6c16d08a20dcc02b8013003201741f881e482c70894a04816288e31d043a3853c86eb05b400c805d08a21b54a86437386ea164c1b9437588e20dd40b6805700261b44ba6834b01290dd61b98471078e285c2d2816d009227fc1d489e703d248ac1768abb12b252bc9278aa10912139c5fd930d06ea268c12787b112fd122650b8049008a176452a810d07f243fa238c37308e212242d2816d078e2aec40b8aaf0966136c27981c70a5513ce02480470f1e1e3452a8aa10cea23aa26dc049008a150c26d85d914aa4404287922689b70124022848f89ce10ba244ca17101a284a238c471078e285a238c3730cde256c47993990b4a1e143d3816d00b20124022805b078e270c3b3847109ce122429e87a313ce0d9c55083af069250ac17487af067618d42f5920489131d9c2a187af0692279a238c7a700b20124021805d0bb229542b4854903cd0dce1b98a26885f1e7429e43d38f0a5774846437380162fe43ba892886af012402284e7108d05b602180450bae0dcc0b6835714b6282c1e983d1085e1fcc4ac932708e23ef40c896e5144d11c60248045033211a687f847d220110be021804507cb067c0cd8fbc87a701240238043079a0f1486282b9076226521abc35702da0124023804307a628242c28a1686af05b4408880d07ca10bc1e38a130f0a28441ab8a0c885f0ebc4e643e58092011c02183d387a60f441e683c5057243141d783b113110f4e02180450bde406c0cc910087a3012402191911fd211f48c543958bd646421b9ca7f06d7161c5314353897e4ff425189172ae90d3eb1194ba865f03a4af694168653037c19443258a4251da189c1350222045c2999598861f11d42398439019a1352182c00d25110abe9a485688557123c054429180d601a434342238ec21dac69542158f6e1f0412a413b827a04ea108c6bb0f1215249d941e191e64e643c5834928560cec32b9376838b01fc726415385aa532c15c81cf10950296006875527024d42044c0df0649019606f82f90655018e03c96c880c3099c052808880bf099415d403785120a3c0e881fe806b0f04a2340339fba453c14d915c80631bf4b5583fd03890046b2b8474801f1a743568290801b00cc0078391006600c40078215277a252493d8035001a20244f4400d806600c400793bd129249ec01b894f11e600341a1806302a6004410b87691b121e2c15787ac806f00dc0a9899f1b12278a01ac037001e054c155858f139e36244c6403383c2003c2ca89ec801b003401a80330645)) (q (ReplayFast.packedGroup 6 0x3fac57b90ce95f310d49f24af783624612579d021209a06c47c74aeb95d647fc87b833723a12bae57590e50666435a575c3350672471a4fdc3350672453a29dc9fb0a7515663528558959f183c9da4aa9807a2aa2563cfcd033242ba523c1a11f4d075e0eb802686e73ee41b990f693ef1c2c7cf40c18182291a29dc53b13ee3f040d890a4955b2ab48284ac1866642ea531ca63148d2afe853819721bd2ade0c8819b033a450253ec12514f92ace7dc870b1f7d298e0628a62956308cc1158231046a46b2116c22d046b0884b188224845b08b411a91a4955b411c3859056955745743859172955300fc01d8faa896b12d49ae4a9f953e434418690e08b331664184830b2299030e05c80c31f1d2a968d6830923692a7e184830b21a52a763a796c695372a6c89481b1214d2a6e0d581a521b510ee4f4843a952f42d40cd913e952b049c092811d217d271e02189c693f727dc4fd819f03363e9a548c3a116d92a2e22a927c950b2a147f24a89a3b60cd48f64a8586e645fa540c199033a3ff253ec12b023e4092063c043018e01ca523d28524b63fea518c5ed23e91c565238a311f151c4e7ed90bd0366459a345c7150d161c4a53dd069053e3e5253bc6df1772272cbb84a75a77a1da49d34a6fa0a240ac0cc8f9e94d7409482481991f2d29a637e973682530494094408384ce020c15e4a65a9720b3a531c0b71fc9298679e827521d9297e0cc90b294b717bc2f6922e906700f44194a59834206648824a51834206648174a4f86be2072094c129023a432a525c11f025a40b2523c199033e40a251fc19b1f7d28de0cc819f21f928c60cd8f9a945b0a6414e8f92945714c408c4a298d965642511c5dd0fbe1f6c05e4a1f8fba1f7c2ea431981be0c643ae4227807e00ec7ec4225844e287c11982252395287e11391bb04524772113c227046a08c48e04a1d86120c348d44075845a01d250ac239042d24163c789048eeb15243ba47ad85fa1eb2509c00b1a6922862888183114128463d1853c941f2514bea87e686770d24106833a92170dfc1c0890b0ea21ab4b9b490ba6a649cc0064789876650dc3c4961d121528367ef910d034a4302501c17302ee3c8a288d3b70a2127ee856910f03323f2a4fbc9f7035606540d38fa893ef14ec0c981911f6516b62d585ad0322065c7de45ab93ee16b42d549f79f8242940d99118890f08342dc83f9090d27d633f8437237a582a4f9c7ff017927be423930a93db096c44ac60b0da61ada052c75901491dfe37e94c88ddf527c99b469981c653d2243c09f0dde4da43bf88950d32121a4f4c129025a04bc82449e580fe021415f49e381925af424d961893c31104aa049df8dfa5aaa2d6c1930b5927760368da493b721ec60749d99f8a44240cc90a693af5134928861693ab1e3c2dd927e937b40e4887817d1e8d260600e89bc874f0e9c4c049d383ae086a4e7cfe522aa0a6c8b149cb8f221e343c78c5e930326045824099859202624e4c17102d641324e3c0cb00e5271640285d4935705340a78cb89337266c4d58d730b5e362a4e0c9c11e5a05d47a449c182f2062c81f49bf889a1bec25249bd80360bfa4ddd251128926e61f994ae936b011c11e80729363093cc0549ad821a409a4d5c5b51ab518e68d9863904e209dc7b846398c723d924d4cbe107462f424d2cf7f210e05f48bd4999875226624d0c06b00e20b924cfc2731ef92676a1783af074200cc66b4999933231ea4cdc5a90b46167c6b34999874233324cbc3af07622d3a4c0cacf075a2bb21d3c3a7130126561d283b11881264e5c18991875e2d8219dc791067526362d385a319f5262e2d49646930f42dc0cc8fd4930701c403685628c2b260c30a908a9307424c185920293032bdc1cf8ad6874f0e9c1d18acc81e7037c17a80f292fb1e3c2dd87ee92f746bc8fc830b210125de1d4924292e725cc59f881316621644589497395e625dc5a085931662206440d8b3d16761d842c68b2912e6542c0bd81870f8a53bc590497985ee07f24b9c97712e62d024bbc97710122cc24bbc7ff0b262cfa4bac0af015a007403482168c27116c30949738b6a16a42dd85bd16522cc459095ff161525c618f80df00da0904b6b832692db196496e496b886e1a1a4b3c6e92f0118a612f92708067203440983c712ce0c043ff8c110c52097c36b92470e9250dca238035078a0f0c98d9271065a5a842c88d5718b22e6c1a481c7006518a64068811078e259c3ff896b1a8a354c58d8d57072618a41a48c5892d7203440987ff0b2230424b4d06f078a41124b3c7ff2fe2204c60a859117ed25961e0808892ab5cdc54e4953887a0f5e1eb83f0919b23341d183ad16a1252e04482f7042d250e06496b685a3048c20f850f05a124f62c8800a926b182c3bb875c91831b4c4604565821a1592499c26507660afa498d20106a524b69ed96a12e0d19163229296924f4bdc252491d85925b0248dc0d92c76506c26a4913889e0f72488c6d10fc21adc985826b25ce009a487c7b5027509ee35f827a8e6b1b0439a490d80f20572485c2fd08a924162dd810d266623e247dd2d92d2510861d6842091f316ec94347358ed2186a13dc029005a09ea006c00d0e69156e006855a91eb003447a4613801a184a029c00d00a523ae00695bc89c3003427048e3801a5d7a447c00d111d) (q (ReplayFast.packedGroup 6 0x45ec2f692149b1716346c54dd99bb2332a6fbcfe9036243326f4c7191bd131166228d529beb07a41528d529467161c2c98a329bb337646df4df38f4624e266bc3a919ad37c66f88d479a8e0a6414e8f189a8f351c78e4df1945a05c46f88299053a3f0a6f8cfcb05364482516ca2d20de0a6c7cd46ef98f236c43778bb09bdf31e41a48c129bdb1b2c35a826b0ab211d426780949bd711cc38c86b69bd31c7c35b4de7a1523f1c0cc910a9bcb44040cd921c9467367c5198da29bc7001c213841b1e1137863c28767259e0d24a474dd983d231e26ebc76d17d9374eaba872a9b9b1b2cbbf46c18d8225ca6e2c01d2e61370e2c88d5099af0ec45be4bbf99ae0e945df4db99b7237742c78d529b831af413c4d79835a3f8254dc3a1075a264a523ca9b1af1261e86381a5222516b62d68fcf033242c22d6c19303223eda2d5c5ad0b56261c0ce8a469b7736d474481a11c1136d60c981971c4536ce32987049aeb35d47558e69035e3a6a6d7c76109a5369607494f49b2f139c93442198dbe086221dd6f32de90496092843a8b5b051c2d64a758d8229d203ac12700e926362d4898c981716cc605491d8d7e24726cac1391525292e0928a4a9b1b113cbd847998e9e1e622adc6e50ab507d633e81f48f0f1b8ca4a4163807e058a002c02d0009144e1d485128d071e1c34148e38f46238a45dc7df117522be06f88ae9af33fe47d681a71f8935d66ba8197034639e26bacefd032a3a221ded421077a3eb40cd8fda86df0ea41b74d6d87620ea44c94d6983f6340a51fcaf7146e28fa4ddcd6923e10dbe4dd836e9ad35c2c8b04d6581ae13526adc7c91e3d10d614b8669182108d62a08435082108b611a822c9a9f3ccc0c590209a9b3c5c0c58f8e9a9335242c38591171d35265d1858b1721351e14d8f669a7b11340f24cb3996616542c68ce09a6f45ec0c6905499b7061c84343e187c234dc66d839f192134de1f08bc29a3754e4b509229089a251a280d307261e1402484c9092451341e34e86a5057534068cc91670e16464267ed10922361c2c88a4aab955645b2643cc8702f6061c88c4c87a2f605bc89c4c1f99fa321c60f817b206133f66438c1f209533ee83b90a30e16426a613d1e9242e1c2c9094b4b85fe30043858b4a97f3061c0b78e7485ff2fe461341d9adb60bfc0ec828a99f3243454a49bf86ee0eea493c9bf124d2db64318a9496b71efc40e489391263ab2460c8c116da4142460c18116b507d60fa88c099eb00ac9df41d780925b3c20481d693971b7c4e58cf3ab461c42678c6bb0d7e25ca635c17518d533be00e81d525353396939943f0701249e2269575124e11da66ec0cd282d334643596229993110c97f47c380f205843e1815c998f332c1c48c12996733a42c58d0094b32964b8a461d8c3a19fa540d0dd23ee06cc7fd471395021c4a4d2c9a52dde5bd24d2c9a5030605fc5288f14934b43a48b889a495032a04b7190de845f08bcb7e4b4392e619645a14aa5a0160664876430d861a2a9264ec6d90c69325603c890d2ab2057a646d08f09e1322617d8026890f0eac2434c87831a307c0ba910c9903075410b4c7d88a251ba186c30d20e20c1c82c4c759a9e382a06ec0dd1d2131ae0c5818d1e89317e82081891e9530a636c828e94c71a74a7140c18182298a52fcc2918be064c52f4c5f9fa206447dc4c25984a42cc7e881b12279309662f8c251f71317e0d581a521ed31067fb9127034a4362618d0ed2016069489a4c279eaa063c8bb4ac79fc62b1c0c981911f692ede6138bb720a127664ec8c2f985e064c0c88fac985f3f6c0d290bc985343247f281a52229309e0c0816f207930960d3900e9847066c0cf8fb0983f06040c3816f206d307623788fa983750fcab24c17a2fe43240d39114982b45840d39108980330040c3818f1e9930068af81851ed52ac622686d508e5296652c8ab11f7d19deaad931c88a711dc00f84530ced21f643e821a9717061c5c54bfb82f6063c7a04bf9830e06147bd4bab975622825ddd13b211205c47c04bb9a3d2457c0ce90d892f325e41934b45968a45f24bcc97906452ede0ba9114975f1ee4193430d954a0c34184919a957f017402c8562940720245014ab1833a407a501c8050ac108be55f819d032244aa116c22d1562466c11791dc9143050c1b3451191421444501976120612eae038957895f72bec63e866119012e2e0c2816f1e89271e12389c696db062c7aa471583021c525adc1851e552d5e048809303c92d3609592de850b09fc14286b696972d2c0c281871f012d2e7ad818f22f92d065a08187030242225a2d15f0e1645da5a0d17d031a415a59fc6a328f92cf634e97b2952b2cf454a818d031e3c8a59ec187030206147934a959ea2062c8254a7d94fa2a5259dc7dd2ed92ce636c8472966b1c0415e4aa5a33a475c185907281db03b45529066966731e42598c4a95132a2486e4287a1c247e419c91c283bf0a1c0ef4b318e0e51843338c168b3316648219049060e412a594c1a30342403a235d75d08d6370a573cb29059225cc3338ae696532d5c3338b5a8083010401f803b1fe52c860f780269627066c0cc900e952b2a54810812120912c2e58581950322436a585d1290336429a116cab104592c268b09167036a42f2582c01f2e092bee32c8667190d07860f088a495ef) (ReplayFast.packedGroup 6 0x15d401883770f86073c6fd8dc316960fec9a38dc8870f28c4590916280630c7c0e780d9103a0e542ec83c3073a15d42bb85971bf6051c3ef83bb2e1a16841c384cf117a00c4071954b121a01bc5a58675082500c63bb970d19f2144c07780310f864bba2d0c3950bb2165c40e8dfb028e0e1c26788bd2402159407780e30f8637222b2c90d08ed144e67c801b175d133eacb846580fe236c54a43879b7250bc481879112b623842b2866d07322bfa15ad54b16d9036618f82b5103a0f3c22881cf0fbe4cfc06c85790eb613bcad3883d2c761f3c0a28703280e59ec0ae97c5011208fe00e86d10415036618f82b5079e073c2ec80d9047e0e1c3688788870f07d43ef8b6d01c61b44be2423f856a0f3c18f81cf01b20b642ec848d03ea22fc2ba8597267e20741629685095a1f7c11f8b6d01c659ec0ae97c5003a1ae40fe85e10cae0e1c20b868b124648dc26786df0fd64cf42d0872d18c6144c61a44179a96385a1c3cae3082d08fe0ad81590f1258741c340d9903a0f3c06c87cf05ca2774b9d823f011203f45b642b5856a073cb42831f08a22074232955b0af213bcad386750cfa55f43a183b302ba007403f8a8b13c2019caa58a948e8711442bc875b2ab60eec10e815b06f217cc0ed861f0c4a11d2232c2b5039e5a143ef81f5152a038c3688634870f009c2328912856b0c7c22881cf056a20741d983870af21d6c27795a702ba0074105808909f50e1e15a83b3063e20741ce81cf2d0a12b40a38597152a1d0c071967b2a9633c40ae806d003a07f42f08657070d1d0e6dc942f12061e444ad895911c2493c2b2858f194e1d0c58a42b5863e20741ce8451095a073c1dd89b50e7626fc2bc95a712a6552c32b844100ce0fec15a86b91b860e1c2d48dda937f073c4df83bb02b20c7c40e839d095a1f7c2cb857503ea176431a848d0d724fc46e18ddb139629dc2c98e2305922d0a4dac3bb06f2056c4df831f103a4cfc22881cf192a556c2bc85f32b4e59ec22095cd028a076c4da80d3152932561dd83790fbe07d4ab28a8facf62a5227dd67b19f1073e0e783cf05aa32546fd8cb71c3e1f7c27d815b02b2587444744fb8da62a3c31781f92b5e13ecbe2890d001d38961c48c9a9c3f0c7c0e78c95072a15dc40e83cf0fbe176470f86d9167211b413f843d257a4f7270fccb71bf60f3c16a973b288e2ce414185e1153718bc547ca9b151d325618f81cf103a0f3c70f933f192a389441e8451028a15e4b3d875b28053896ad3943a9c3f0c7c0e7881d079e1f7c22886d91c3e15e4ad38953088258ec9ee847504fe4af270fc1cf079e325622887df0db24cfc2ec81f5097a4c2cbe2886b01c605120fac4910bb1073e18f81f5103a0e542ec85750aee0f0c3ef8b392b2a565c70f80e3193a24344258377039e1f0c52d8dc3192a388e2c985911731325664a8e21939e28c42f691d50536406270fc3950fbe1764aca8575103a26fc3e183c31bf638766e18dc9831a061c5564dc38b26370a64ac70b0bde2c862f591648f871ef43d9875c83eb0c7c3e186d3103a0f0c3bb81f51642038cb3d880108ce478a590c4510da61f7c64a955b0af213bc400846700f22c84a294c958bb2124425e84c30c6a01cc07481448f870f0c18f881d0db211446e4857509de569c40084410f8655dc64a95430df657026e4c7df0db211442bc85d909222324aca83ba870f376c1c3894496c301ac6e44a9b9c2a2a6c1c58b609c2f5264a174d4b875e50ba2b2cd7d0aca354266bce15074e2a6c1c78b61932a2d825dfccd7177d32de70b85eb0bda45fa52dca5b232617ac8cb4c658daa0fc423a44cf996e054426783a118c932de2f68992939733c44e54c65996e15146564a9195223dbc13b91a0952309d41388f629327066c0cf8fba919b0b245cd48bb9522264a317c997119a2f52267cc590a8a3192252c1212195105e8ba85ed24110c7e3ef831f094a0e5443c85d9082e1b2c1a2974c894b0c7c267885c87cf09941d983e6882f0b8c9a185d91c1d0c7e3ef831f072a1b2cba684a5068a17621a7d5612c450d1636586f5068a18bcb66834f082d1296252926909da13bc3a7875b08a21b2c18f846d2e9a1f7c17188610122212c01381ef1c025afc60f44a58fbe0c7c365974d072a565c22888bb10c61292681cb19071a32aa45dc7df063e1b2cba683952b2e114417184a58d9611b4b8685d90dea373425296112976105a264c70f04a90c7e22886cb099e132440b831e89931bdc45d431f899213042679269271213bc3a7875b10221f7c60f8103063e1c8c321854f1bb6164c49e8d4a899f13042ec84c9099e1b2c22887df2ab615e438c87231bd21d1c2778827004e09740e883fb1a0652fa70dc43908660f726a5cce91a962e62360c6c50d81386604495af0eb6184c2bf4cbb8d6e5b3465d4e17a43617bc8c04d4b9a42315c2108d4a95b30e6456c4e15a72e0ec45c04e0f8fbe15e41ca86ab1c1e55b2591cb2317012c7e2dd8b1e9bfb06148ba45e1ae7602221cac5e1072937e66fe8df89c27133c26480729bf737ec2f685ef2421384612e80269c1f0c5c59f4e0381c65f121cace03072a4652705c7df26ad381e3ef84572e861bd42bc80f12f8917862ef85e30bc2463a701c5ed0bde48b2700c1ed063d37fe38c95649bfb177c2f191789bf745e42f591769bf3)))) (q (q (ReplayFast.packedGroup 6 0x34c45f6850b172111d6018820b018508fe3b186670dbe5f54a94895d068623fcae283ce8417203421a41d983b20e641c88afc83b32cdc1c68cca8187030c05e40d981b20a5a0e7c3911b8103666ec8d8b0b1a32e40f48c668187030c01887df10ba036421a845124d21d1c3ad874f09de13b43a181d9183e0d7c70c897125aa5abcaa3806f00ce073c26a846d047e07920e7c20b08ea298c23b86d1258212340e7420b812a0074105861f08da1244b664743818600c442e8498871f3d440bc910c81b3030c42e87df006210d493487470eb61d3c27784ed102e07641af8e012806497cad3802712a60364048847683b35ca460f40c3871e076406185d92e0e1d0c54a954b2cf65ba4036806729260b941e747438062051c061838f267e07642ec9707068a0ecc54a85952a962c4469a8b9113ba0b2460047358ec2542a1c7c1d90186051c2cb80310bb24cfcb8383450b2a0e3a377c721079d19f64cc8ccd075e30e21d3c647124d076606180bd0aee07641d380c30fbe15dc36c8b3908ea10e433e82e310d658e41ae84912e1a5f1441380e3175d19f654a80e30fbe0a2459e831b193a0f3a1d3c0c3151d07660ec8b38868b35c46df8db718f21b7c0868839030e213a061c0bd00621f7c06183a72d0a0fec2f182f50bb24d1c1a2925f10390e9e06187df0aea15dc2cb80310dde0564a49846f04be0d2c2ec87831c160e9c6ed87330db2556495e8b5703ba1b6c1ef87eb0cfa25749d587350e5b1654698467d8cfa36fa377c0c30062178e48680ef01c6497c21a40c38fbe165c01880c32d0a0fec03394e501fa17646ed8345096e178c2ca8bed1a6a313c3b683af0431178e6b88d39182631e407b89ac896f12dc1cc8595162112de59b83931825126640b843485a334e47c3823681871f7cacb85770b2e00c42f1825f0bb24cfc23c83a71bb659ecaac86d9257a126406182d10b2a3e1c5f68c4f0eda542a168cd711a72304c6d88c7909b21dcc37740c3830e0634810905320a2461c82780c3096e23b416846ef85d24d3a33ecdb71b621bbc32c8da88bc700c40fa8ddb0fbe051c2cb85d92b2a15f42ca8d711996304c5d88e150dda275a0fac1f50b2a331a2efd175030242021c7cd3919422c441c7857d9a7232844bb8d3a880f1db4175840683eb34e4650838b17d900c6018857d1bf2321c2f185df0cf900c62be80311bf21cb40c781f48e5b178c2ef818f1ead00c62be80310d3237e40c38df91a6e177c345c18d20a5159609185648cfb05ec88b45e183be16860698c1a8afb00c42ea4565825e42fa289c12b023e439a267ca912362267c8f34413a232069c86643e1870e38842f785eb1fce0a6c8ab43d58e5258e21d3c49126165a1218fc70710390ad61e7814510d507d67ac85ed1f11042e38182be806300c4933810b0062217418f8ddb0b2616446e186df19562c644ea8d20839f451c32a410b8062499c018831f183e042c527965482170c7c0188c1f01b220743ef845124d21b6423687470e9e13b4ad397292a8e386206cc7df08a215fc2be87470e9e5b5c037806709aa1b64248886080630c7c01881cf01b207d41ca83c10aee0ad40ad8159021658742ec92b3004e0e9c54a42b583ea0f246fd880d078e5fc420992b307c20fec5b08dc883eb5a14b748a9481b3073c40683c700620c7c0e195690e8e1d24b7483c90782383c01a8a950aee01e406c8dfb196e24ec0f282b51b9210f4a9140d98aee5ba454a80d3254e070c3a480350e8220341e38cf90bb207d40108947097a548cb0d8b4101b21644b3e43a78fbe565c36a87d308da1ab41ea42d980de0d9a0e7c031063e073c6fd881d0792293c3e592b31c39073e018831f039e5a1454a8a4f2565073e0188451039e07642bc875b0069076622881f52615073e18f80310fbe20741af92b3152a034c18286d9097a08540e785751bf2376c2c9818d030e4f8c82a41cf86be0f243db87c103b21d72018c31f0062073c16c83a7079e218c209c6d52e990e9e1ca8577074e0eccb86841312510e9e1ca85d9078637ec40683c70fbe0eec1bc97f10daa4af4b3d83a68827037cb3d8a95271e01ac1fd43e195ca2bfc1c98be085b3073c1ca8577006220341e3831f0fbe070c36b95690e92104c1e7944705c20b541f042b5856a0b644d443e1996e59ec1ca85d9177e5c3454a807904fe079495e961107c2296c2c8942c882755a4b3d86d7072a37ec40683c7078617644a383bb257e1bec1d3c67f14b6372406c42d98b225a6215acc450ce1073e0e78031079e0b6415a8b6c85b3073c01883cf08a21f7c0e186d70e8e0ad42bc81f50d6e09fc54a41cf88a200c40e782d903861b5c3a392bf078607d470741cf88a200c40e782d9ad0a2a5415ad7f12cf5073e0e187470786383c0fa94c90775036693a80f90b2234fa018c31f039e207401883cf05b2036499f82b5079e501ca49973b2cf619ec0a2886e81b30b640e7803101b20c7c40e8777196e0f3c1ca85771bf61f7c2ec970d074e2db4267954b117a01bc20996d32b950b6606c8031079e0e542bb831f103a073c289933f05b20ad64ee82b485b3056c1e782db05b2501ca49973b03ca59ec0a2935e8a27073c06c83951bf600c41e78cb70aee1f7c2ec83a716da133c07188bd240215921d3ccd71b4e0e9a018c0d907861f7c18f881d072a) (q (ReplayFast.packedGroup 6 0xf401d8fb08137026c7d04be7a26e3df40b8908496b30f3c49d8b5907f52b0656090be97bf409c85581711e712d665ac944697af1d8cab8836682fb409c0be8f38943b0c248924307943a4174183907a97a30a747f84bcda40214f25dfd135210605c47bd4315862a09cc88e4b5983a6550a5aac24303f52d468b4818120f10aa65ac8bd10ce22fc461082a91831078e0f18d50901f203c14b4831885220c22aac4290aa92d0e4cc8be6966f10cc26a4163816e058a591d6211fed2c8689c908702e23dfa58fd6790ce12c6e8398f6b02e2449a01bc6d9006d2c6609c96d4960f050c2b14aff8b0e164468a4afd97d62f741528bca95f342640c0918e8f9759ec08184ef24d115162a287ca903f164440f8caa813333645a486711782323c04c8dd4933f267c6574ad987222b62466c8cd163526d64da8b8095cb2fdc1528bd495bf2c8c1cb839116a1272654b89c917c52a5e1c98389072e2c0a548c9c7094d298ea9d910e93ab27540c28a6293ab27548854a8b951606040b790349517442c0ba904893ab05e47a746fd8f1e2752109c7970425029637e80a491ef137447b97d294ef2f9c1c98b0c94cb0e641cb8ade94c705bc7a14a5b8dfa0afa518cd9b0b2a34a2509c2e10fd909f635f82c9049a09f247bc95902f623da49fc93f1b4127b65838d2a93ab1e143c88c60939705e489949c987120e3457449bf8b1a165464f49bd97a607a4616481f903e35524dacb6b03d22f024d6c7852ef926a62ca8d1e933f07a462d427987221af49838279131f2564412898e8cbf1654654430391e61d9c35d86670606197a4ccc39707222f5a4cac39117b9137e45386f90f0d07866658c13176231e46f784df27360e7c0f08d889317262c5ef44df99962ec46d884df18f1264e33392dc93172f345aa84df18191dae3b58dd692ef04f457c4971817223524a9c7e11839251eb488e94924f1d44acd491384622992481c1851e8d23b64de89c91ea605a479448db853a0a7c8df48bd917a4832468d133210205c47bc48bda276069c87948719eea41e40b8912c90df37c4b804413a21a06a4860423f882608fc8c14861856a443c0da90a4909f337c2a68cf68fa7292c09490528e671ccc82647cfa26a481c0d390ec805300ac0148f268f97339c2a48cde8eef09040fd476380de019c26a43159e4e0c547af42938526305a3a1c7430a9a15145fe474397d215245f947339f1e06ac818472dac0a12120f8c1f1222e46040d390ca8cf71cec5828bae8c0f181c33d90f9034a404233dc1a703563eea2f1c5e30a56069c7de467593da096cb24466d8e8a1d343e8463383a232620e2c1c52302071488b81ab1fcd152e2a591488c0f3f4c89f81b12169178e0d5852a8a97427c0b99214882708fc209452ba02645040d290fa897b1b2c6e944af875626520a8c99302a1112e4e8810d14350d161a2819508950d168a0819f1fa908fe11f8ab7216e068c85643058d4a1ab439542b5835206bc8614293852606540c890f6852744f40cd90b2847f06540c890fa8417064c0c88fb083e3522c54b41c5838a44fc0c99010838b06540cf8fd2818729447d14031801e1d1434f9247017a003c35886af0d3e1a9c295936b0bb2001c1ef80311a1e5a142234031a6d6001c1ef87450d3e491c3a686b10eb2343c2238a29012612f455e963f103a0c1492f82b50fa20f0cb30828a801f00c400780c3101a19b2061c031001e203414b833110220f1c061820b00661f543c281f11a46345c7c38d351a62137464397d50c0e1d8c11f8667028e07120f8c80d052e00cc3c2833110220f1c42e815b02b2556c0138f871a6a34c417d97d50ec6199c62795290cd60d245f641c58a96256c1bb95290cd6241c46897bb17d9003e061803103e2071405e829301c6051c061800f03e21f84018815b2ab6226c23a9627004e115c17d8579286e59ec6ed954b0e9e5d2c0338e01012a505c58f8345073210ea149c0bd0186003c0f8815b02b2556c01382fb267e50dc54a96a1087606340c396f883e3003c0f8885d017907c600780c30062178c05e949305ea051c0ad81592ab6114444d80270af2376c399837d0e9e12bc0ee864303da07c41ce861f2a9601bc03383f1012a505c23b8a632d6a52fc255834505261cb432b956f120e48dc4818945285d187e1e0873a8bc7030cb3d87431a6e063466d457d84be5c6227dc2e10c65094680990fb0332460a0e2c99b2e8611d2007c00f0186581c05e400f817a030c0a38031001e13ec12881c508ea115c2bc875b09de497cb1381d902ba01fc21d41c589f600c400780c303b2178c008d17b030a3dfa007c61f0186556c018881d09f60d7c2f180112942500c0fc86750cf61ee4b898289001e2ce40e296388023556c22886d900222ce227dc031018615f423a84570af213bc27d457d8062030c0a381f52cf615f490a84ff210d187e0a380c30062187c40b82518cda0a5c60883311a7232841288b108e8745ecb3d8181210d19b614b8c11066216ec68b461f8c3e11d440b829718220cc469c8ca1075219b230fc6cd1c0d11d64c58d730b72342a061c031018611d430f885d0ba9187e2ea85d92fe215dc30f8033101a0a5c1988811078e165c5098b111f0e34c45f68667047e0e4ca5483b310e22d9a30fc033101a0a5c1988811078e55a44a38a13189e) (ReplayFast.packedGroup 6 0xd0c7ee81a5217d0d0e0c981911f5d021e043857702bd0c36b2789ea840729dc1cb839915b507563f083b506f207520c5ca8f06860f3407683c528da4d2403d83c70d12062c4a196090a46127c132940705761d44a18923a831703b41e2946d03160994a0382b914b648ea0c5d46d01da01ec31483c7040600cc3ff83cb2ba60f140c5961d0b2e085c4ce87e7132e283c4ad88f3061a0e4c4b997592a022bba186c997061a1f9c6228bd1069224f45b1418b831606340c78f288687144c54742d98e2e1c7431a42858e321c7c31a41d58c42175a0abd16b066e454a076c0ed02ae2ac414281d504120e3a0eac28501da075417182d924ce20742e687f726d627ca16cc0ed02ae2ac41c78285acf6055a141c69122d109fe80a8a372309055e07683cd183e03b40ea8a950fbe5c342bb85751b8a2434431801501d20a0c13f82e30792055c2e687f713e622543068e352d4a1c9c5a0415785c60b7c16a80d10fbe2074b4783c703860a143a0821702ae2d5cb53862d0061055e9538ecf092236ca076c0ed091a29ecb2a8157183d0926037807106cd078685581991f91055e24680ed068607543ef81470aee371403c890d078209242e685cf0ffe201c3fa87f72a7224ec5d58bd707f6079427b815707be478432a800708c6092c0f081f507c22b7a0f0c0030bbe37ec4c58bd1052e07845d68b770d7a101a124c0ed0782123448680e91b8a24ec1fd84c1103a346c1e3892902ae054cb228249086a1d044258b410c9e0ef42c8967d082e0b645ca44c1891a03b449d83fb0782243400a807903aa15dc3ef8811098207941ef80072b2e544461080310b9618542ef8dfb0cf9130649d83fb121a371445f84c102ae30b430a80030bbe19f45e88593136918560fa8adf0c2a2662345c1870d1518560e3809f099306347c742d9945a060416c448d81da0f2c61a92b3071d0aa62648bbe81db03b424680ed0ff20f3a076c1d501da499c15444c996361c2c5dd42a994662072076ca3309924d24a36970d1b8a31541ff80ed15b22072076c1d50fbe315426483ff28da243400a9393019e2a9c6e2857714664d2463c8d6508ce4a9c62f85cb2b2a178440e81c3078e1d041e286892c3610d42c882a92cfa1854076862e8c2b48340c690928553105c1548d3f1af618548db4c5f8922359262ac1d50aee5c3451984c9269220741e38c64980b401c87581a522652f366358f2702f240da519c4c90a27204403d44c998f22a540ea84c90a26243400a85cb0eff1584018451398f2307a264cc79152a132440e81d50a2615dc2ec890d01d21dfc62a80d308e11dfe48680e900f22074b8684e7079e1dfc1fd806b271e24a23bfc81d078e301431681e500d64f9c29e84110efe0eea316d6a71799132663c8a9503aa144c2bb85d918fa119cb4287190e461c7c48680e9002a20443ef83cf18be132414083171466520c9c944c99ade18b42644c7d90220f3c63e83fb0abe4f9c6fd843498fb1b343ef846d07be001c9314a4b8e2e292a289c1d5094b365c2ec412d825a144c252916e845708c411591a698f31f2c0ea4c6181c6243262fc3bb0e9a5dd2558c0d5015529ee067813e93e7287c63e828483ab07544f985d483ab31e40ea8a1da7ce2a9a0eacc7903aa12363ff807a83ab31e49a4946d0bae327424681d50a3a2ac2438cc6110e1075663c83cd078a0f2c64e848d0bae51b4b3f8ab127da124c24880590daa11343ed80b50d6e058450e932f195632040ea806109d128760b0940b292228746a448bd98be22f250ecdf116365c0453d8a1d0c5d123606787810bae1b542269247078e1d043a3853d091a5f22655c40d1421327603d8c7982c20e3c63c8161183d31e605e87ff0bae20449408c790412040c0829505004601bc033844d0386301464e938e96472f4459142d9a2a60a6c7f0424984920b643444ca9a25e41ec0b991f882eb42040ba913298af097ca1f428798ae0a1c875833723993276953853c98eb31d47484c9582ea3f02643c175222531e63a387530e9e1d5cb944c67acf62db2630cc6102ee062481a4c619e4a05cc7a14c5f98be05cc0bb8f2e98af0a1c19a833321a90826082810300ce08220c5cf7903164202622d07903163dd261ac3cb1529308693c88a1048230820abc23b02ad26d64da8bc494671c6405a956481b328cc06c4c2da71a50fc9c54c218d9a5a6a60ec3c5071d0ce6812906b067241ea5e8c29917a1306e3f08a4b2a8530668e691df0536401a093c12f024e421205bc0b7018a402a5a1d4230c8633ba525d66103bd04a65258128933326647128b42966f33441e74471966e1b542389246921311dcb6189092dbd305e23b884716ad30366068c4d0b1a315a606c5952f2130163a0879d038620725fdc80d1717206405e4b598b2a1634b3e8d28871f2e2c5fd838e95b30f1c0e181ff15b10dc61b885910b0e34a21b8c3711a692bf6887817520992b66ab6938e952f06040b7903a93d3061c0c0902693932bf460247d388fa32ca2b2c07927ce0252216cb4515560c24556412982521f4c0919020884f2d641e7893b19c904ae095842d245e109c91044238c820a42095c4290845049609289e90255157e4e48a9715b104b6096856482fb05f4860412ba2de049c09590528847108c2159224885b109421692228abb157c2ae807297fb))) (q (ReplayFast.packedGroup 6 0x1d14b2d966d03fe106c3e687c90e520c9c116929b27064f4406e4055861a0a7c55e80551c5a04747254055823e27a2004c30d009a0a7cb42826f157a012c0ea843f1032001c01786b10d3e1834308860f2e462afc4c18563160e59b40ff93930236106c0f985812586224c2a9872910560154abb8009118e11e40468eae83ff3a7c0c08e3c83ab088433681ff03aa038c07f88172c7908860ff81d506be4aca0ffc1ff060a08843364305879607fa110c8190c1618349a4946d098907fe40c86af0eae08840ea8579061a07fcb4780bc84430884182830d03aa20143a687450fa2034c0ff968f1032205c3588a4f2cea0f24b704221861a075455e860d060a02d420a966d117e034c0ff826f0252012c00382b1084a206401792990b021c8c4f084bb2ca2088411e882d1106271435386b1057a0c3406e85cf06ea0eec1678c75030228b2182c30d03aa07fc00383df0d5e2d5a0eac819101a0752004c85f116a0022158c8e91d4d0a7e4a396911cce05cc716416583be32ea020c041001a037c0b287e12d2e0c4c39d416580825a5c0b28c1f043b03a44864165ad2e2a52020c8070081049614b8331105d036600a816480830104092800d01b20bd4b738383050e1ab42d09597001a037c14f8d970439036614f80411022365c06c428797f239a40bd8e968083049414387e12b2e003417a836900f21c1c06f83010b2e0ac40718699010e15d42378783008214649548a110b62552cb748489252e01bc036805900ce315c04a92d704de070c36681f911d60e7434283dd044a119c0608305052e0cc46088d331a7234c434187ee860b0e1c6fd82d310fe22b42c9839a80830ac407180870fc2565c00682f501be176437a8a6d00820f8401842b1801a0ac4244873b04820bd41e0803525ae5874b4281fd1bda1894182429f8bb229b43bf4287886a20441434285a2b60a7c7f5426d82c2551496b4125900e0e3c14283c9001a204414282e305ba101c18a8a9501c61bbc38d8725104e09b404481252a96016445c4125993218ccb0e812484db209c17b82f504da049218ac7e10629101e1e18285850a0e3a16ccae31bfa3de2142ca95050a5ba41e74285952a038c41d828505b212f21f0c51912ee1cfc2ec434780ba016c1a34367900e17620b2c05901fd04960928164862b1f7c06c42e5a8ea50ba145c0df124d0a1e6ed8593103d087635a86ad0d66024ca6185d484131ab435986a51c0508062a2884e824b1f7c95a400d81da003409286110c1a1a7c30587590d621a9c1c1837d2cee082410083ff10c60fecb42806b00d21a1439583c10aca38d4407872719d60a1c7564209824a1ac43ac80ed06fa0e0c35386af0d3e0034b4787f907862074aa18c1b267637340ac85d683ff001c1ef96851a1d07569b580bc824b0034092820901da003c0478c1f078a49aa092c0ed001e1ce4047c00f001a03b409283b519ca01ac02b8067011e033c49d8b36824b003c00680ed0fc220740498621089a315cb068067020a307a06ac3b50a75024e25285d680831f84b42825f2ac9003e00680ed001e0ffc02081c3078a4fd2020c0ed001a003c1ff86d9019e315c549805900f201041da944701de21a43fb92c480832074076800d001e0ffc0678c5715260164a3680790fc21b3c40386210bae05641e28dff2c3a223c0ff400f8082003404983c707f6019c02b806b0daa1594b4287ff248e003c3a0874701aa0fc49008023116503569b081d508d9024e02086d701da097c40887ff078e003403c87e103861d043a49447286e0f0c1458643012603a499f8a2b273a057c31a971d0b9636ca049c6d701da097c14593d103861d1c3a0800d00f21f8406a8093024a003c29e920103ca34f40eac5770bad049603c94832d66009401096a7010e079206ac0d32aca12442ec8c4308e1010600680ed008220741da87f701aa218c3f683fa81ab511c07780872615010600680ed0fc2565c2cb880707ce010443183fb2d0a01a449d83cf06f2075495686db0de24f9c10e82d1096e0352020c0ed0fc2003412f8dff0d9a0b8c403807902da0104b0e8427288e03bc447404181da1f84006825f1bfe565c1f386cf0c860b8c137870707820b94b1280e9250228ac16c822516820d9c6fd8187070e010409280c1230e4e0c2c9831515690d9e14b8315862a1a2c0c3818d0f52412218acb510f5245e40c0908485cb0f0407683770fc2003412f8dff100e1b34246959707ce1b3c32182e304de1c1c2cb81d50aee292c5ab82e50a3e089455480c12cf629f418a81c71bf60e1c969868b270600ac2f58a6e862b0a5c1988c111f0e313c4078d39072e1cd2172c3f70c4e1c3a168c3e11c450a1e0bf909d0be242820c5ca850e162bda06ac29706620b44608400d801a1d640c580ed0d620e0a006c00d031603b424f813902020bf41e2837e801b0c540c580ed0fc2101c9a4946d2b1a4d4ca32821705ca1ffc1da927306fe0e040fd80d50fee1d2417e86a528b25d445238367050e51a400688fd0c5622f4235839715cd0036344868712820032172c407031603b418a83c524d6207206ac0d505c9130659e8289167e4c0c0ff44078316144218ac807080d0a1e1438b4f062a2b3224fc18b071d12362ea93350bb1105e5858c152179101eb8385d90bae139c0c5926886cf37c452343439bce) (q (ReplayFast.packedGroup 6 0x34c41028667068243f444892ab125e142487a47458ffe34e46278f87100a0a5c3b097c28d6f201414b8c4f1f0e093c3ff8d390ec25f922adc38b17da051c0aa855b1a45126683087e906d212621c5c38b1a721ffc40688111a760a5c69a83a91d050e2e3a28f872b4a252491b838b1a760ea439f438b9f0e56944a4927b129e4e64bd08b9107161d143a686b716211d361db978b1a2e020410284e5189d1d1617583011f0e348c0aa87451a721dac1c588e50742313a3a2cd230ffe34ec1c488aa8e831e741fb473fa662334c6998ce31ad625f468b47398fc602f4395c3b52709023e4a49237129e23cc4a88915052e1d843f18331144e338c627837518220ed4393872b011e345c2e980df05ea2ffc43c929d1a651cae14b83310e4e479468b8bff1a651c9e14b8331189e0a5c19883b5144e1e843d787ff1a721c9640782970ec21f8c04794150ef5023e14b8331101e023c1a491e52e5e34ca387c7e301791bbe3b087852ef11b5e1d78f9d24551ade175824f19451ac60f686348d5f54549c3453f91be145a1f0c2f70a7d0c561f083148d4f05ec7a3469f8c86252a190c76d07160c84175888c8d23063c0c396ea8d1716345ba4689931e0dd2341c2611c2112be25790551f1e06b481844af895e3e8c0c9903e895f06840cb8f8c873705340a78cc086772b4448093fc847708ecb19423f873616d42dd8d6083ff12bc45d40ed847e07fc07642c185820cec2da82c08d0331bc6cf82a5197d115622a8919004d0c361d8830c8a7f07b4044440184961ab435a853f080119b6b1383268cbb1e2c57046358f3a13a4237463393da327a15ec2bd0ce118b67a3819b1e6118a62da8cc4826b04d49ce837e868b5c341a24413882636d4755433b8b7a0cea313c3af18b505f69e7817d1145003e0669400800f001c007408f800e023a310c0072ea1082600382088517001c1454041800e010230ac0071631184600389528633001c18c460f800e5ee21a7c007069d183600387c28c17001c70045a1800e1682304c0071bd117fe0038e0a8bc3001c2f045e3800e583a0b2c00702c9177e00397c48bab001c6f541df800e077a2dbc0071675160600387888adf001c4f74083800e020a18bc007062d159600388fa8aaf001c4874553800e2442189c00706250856003821488c7001c2314547800e333a2a2c0070b6d14b600387988277001c09d43f7800e0fda28fc0072bc5138600384e08a33001c9964513800e5ca2286c007104d1416003976a8a07001caca44fd800e4ab2279c0072a21136e0039558856f001c15b446f800e11ba265c0072d9909560038254898b001c96a44bb800e14b2254c0072b31127e0039596891b001cace4471800e53da236c0072ae5119e003956488c3001c9244447800e4aa2213c0072589109600386b68837001c3ae441584be12c2209cdbb1cd1101e1d5973285470b2415143e187220e645804345803e009422d868082fb06d40be422184424f3a182c30506890e6e6ce85af1afd0dd61d792e086cf053c0a68cbe80ab1cf402a43478a8e40721a2cd830b5e368a19dc5bb19d90c5666c838d16910c361d78b648187030cb7643058b6a36b215ecc531bea329a082d697020a040cb3d8067003613bcbd480a90b550ad615a96f7034206747dd42b5a8ba4652110c2211145062e52c871303161c2c5948de485631fa46b6429f8826065c0ce90aa81db08fc0768861156e42b2146d1e50efa5bc44a6422d8c7e0af2110c1a3036e35320ffc1a310c107ce0f981ff035e068c0db8fc083ff07cc1a2911903563fa20f9c1f303fe35e488741ff832e06847e541f3868a460a0ebcddf2dfe35620eac4bf1211047e0a385e2811b0ba4046411daed2182207cc5fb18bd03b60cb82b481bb0bb4a1c40db8b46520205ac2f511e902361d6833a80ab1e4c282404f883e20ca026cb6d183d012e3a881d680130ea44eb40078012036c0034009809e001e004800707be182c30686110096013402d804700920d1c02a8e291d5a299c5418d0503fa5a3c2794055809a0364026805900ba012c004856b011a0ac42f68a26809b001c1ef8d0f009a10fc025800900aa001c1ef8d0f009a10fc02580090d5e1d5c3ac869f0e8a15ac0a19247064e02f42bc837501d9015609e856a809b012c004860b0c1a01340928591009a047c408804b00121834305804d024a596408f800707be28a422386af0eae02f49b58579157a02d41b3404d9126002400383df0952343a025c055009a17fc2ee84cb00120d1c0248047008a001c1ef874d0d4e03e422385530096047c46c84fd1d8e2552025cde30096001c0178f131cca047478440559026037440d804d00aa12fc2304055809a17e402a874d0eae14dc357857900121834305867f2d2e14342ab8d2116b2224a02ac0090c1a182c33f8055011a047c0c08e4481f3210c004834700920114305860d149a2a1c54c80f9051905061e2837c80ab0154756811f8012182c306967d0012182c3069766823b13f4419408d811a001a06ec00707be1972046c4fd0a06390202ac00707be36f2004c81903aa00240a093ed0099002600481d52576233c2b7400990321abc3ab869f09b602f42bc804d061a075421f881900120a7c34f84db017a492cabb870700aa5a141378abd009601e40698007005e0f7c35887590c16) (ReplayFast.packedGroup 6 0x4c255949b24e6040404a89c0802f012402280b30a72581c0a3844b056a204c4048357002e165452a4017a8761d6c3a79607028e0054009815d1032112c15a8057102620241ab874701b2114401c80170032016c02e81c10d0e0f1430183cb288e07941938d68838307040598049008e010c32a8a690db6150c50c8ac3068e269a2a1c8390b2a279a1abc1c10092011405985391436290c3e289d0856b03640248045016614e402182b50186060427f83568897012402280b30a7220240e643579436462c28790cc8167015c024801301660d5c19d844a86af016402e856b06ae158a225c54f016653bc0e680b329de017402c85671016150c2258a170b2a2812225c05d00b202cca77856710160054009960702ba03640248043008a4444210883f089603dc2ca89c28a87150c021804526a915c601c8a2f0b2a2aba2a7c0b300b20174372856710062afa059c05900ae00540098043008a057c05985aa839b073450c85b914ad130e0d890b687eb04ec19343d1809201148c590cd232a0f4442043e780160272119c7a508dd00e640d80390b2611a20f4c19d1fc104260248043058615b402284c3139a15c4503408d8de6109201cc81103d2153c4f3804307ce268c4038ac9075a1e445368a170d9e09bc4b1870700b2015c0238039008a027c2de922b12ba245430b8aa10d92259c9e2808d12ae3eac1fa823315760424b35881503963f6230bc01500261ce437893d109b6057cb73408d92b64e644ae89152a260234546834b1385153e4038ac9008607a41f389a30762205c55d87850dda25fc0248047002e1d342a787391be624e432b8a8d14aa1d44361861712ba4eac96e866b13851d364f3897f13462a84a838a6d142d07a640b8811100e07a456447458dbe33ca0f4c9e713fe07a455d473f8092011490c90fb0a1e487a39cc049008e19cc2a746c98d92268a370c9db12b91b26550820d13cd05462f581508d5f5f543c286ae8987250402480430b4e1b2480b901b0966201c26183f915311b260218049008a10840cc81b107a20f14862451b8da25d32261ca4d0dca2972255c043008a0f142d544838dc2120a251c4e70fbe1e7449a444381de32240ae43a38f0a5774b1b423d8e72537c221932f047a1e8c37d973707461b2409b80730956128c05185c889570e8c364813729be1e8c37d973708864cbc11e84c300e50e8ea6f8d5b0a3652cc9eb94df0e460ace3a9874729be4cbc37d971d089a1b44255842505660e8a39cc6fb27f91c9e06f87b90835097636c825d08491c96021804914e11ade3768616814b0ecc05294068d632fcc2ca8591262d1a7e0d781a921d50dce5428b1306e51a5e38189328ceb05341c49138886710ccabb40bf817202fc7e095391e8107fe15881fe899743f40d2901480c3132c030455b819202aa0c9d1611ff2064c8944527a1e206448bd44af8b565a5c2574509a23244e40bf8183207e3d24b4b849f0b55138ea2c94fb0f4212a211cc2390a4e51da12bc6bd0ec20e4412b87e48933173450144698b2a027221fc2f9064d04be214812f10590a261448b3d167e19d221ac0e928b110862348fbc876f0934164878687471bec9978425265632021c5c205041a4cbc6ea4351833206cc8ac43038f3e195216bc2d711bd09e6086865c841742ac10590c0847312a49cf420784721a7a092c29706620272079c43f2a9902760798d3b0ffe023e0798d3b100a09e45c882071942023c5888c4f0756027493981251a6a34e40798d3b0e721c9c67194051a2e521ca8f409d81e634ec10383b51941023e69c83991a7203cc69d82071942201414b8761024a34d404e8739011d049683080f3824a03cc69a8811017903ce0928d23040e3284181953f0b1a34e4ab483c70cb603ca181cbed024a348c2da827917220ec437687d5144228943f8895d12b64eac2c68d39101a0f1c14b8d310f0a149418195212b8613441a8823109ba0b344184125871634e41038ca1024a34d413c8b9107621cfc4ac88250ef62fb462782f501be257448a8a27074621e423783b70f3a1eec14b97d71a650ede1038ca1071634e40928d3504f22e441d8873f12b220943bd8bed144e21740a38c4f0dda1fa468b811d107204340e089e9257600c21d1c2071942289c42e814708a209e45c886ed0fd229cc2bc8d1709ae20e448281c10a8600c21c5c6d52ace2034156c00d2ff1049613c8b910dda081c6508a27102234e4156825f09b617fc2be86cf0de2338c62796a10122190c69985bd013e4a1c210820d12ba345c7f88915072e4f145f6834b0d620492156c8111a7209e45c883b10dda3e1c588881707320a5c3c28dae84f30e8c1c58d3904f20ab469d8bed040e3284132860f1a6a1dec4a4923706ea313a1d1c0bd071709e41568d3b189e0ebc5f6880d078e0a5c69883490a4a4192156c20719420ee413c88050ffe34e44038d350e4a313a13cc20729263282103c36907162fb424c8d35189e0edc69d84350dbe203469c8207055a2564588882504f21ec42718d3084f30edc69d84991a6a313c1b48435101a34e41d1879104f10ede1db8d170ab6201414b8c4f07420bb47c387ff1a721d841c888e4876f1adc5888c4f100a0a5c3c583a105da126469a838b17da1f64283810d14061ffc3a28d39023a1a5c129876117220edc3d8808121f2))))) (q (q (q (ReplayFast.packedGroup 6 0xacc4098b8116e611841d1c98f2e490ace1d18b8305660eb21d1c3a3056620445c043a387462df41dc83e916ee19bc4ae88ff17de2de415983c717010e8e1d183e98566204c5c043a387722df45bb83e90cc22dc43b2854d13220e8a1f4cb7716de0ee45be8507194a2dec6b5865716ea16743578b708567131c1f4423d8f461744206823d0b920acc9be44c7a9de1a2a230c80917050ee65bf83b92b7e0fa62c98b76877320345c043ad8ffe2e021a6c17322f505b6048816c867b030c198c18d08750bce9b28afc85df0954486410985de159c08442ef8df62e4a16ecb310d61088e2e285368387088c0e1833c8447131c00385f103871ffc697880d0c66001e5fd82dd01be088c0e182dd1a56001c5c78223102234a462682f31a5e0eb4b1b895d122a5f5c69382ef2a7e0f1c32d422385e634bc0038b8f189a0eb46958d2d044626b41988959161e209431b42f385ba001c5c787e9076a513c96b8033069a313458794911a5a349c1cc820d0756473216ec2dd05e600cc69642f38fc60b74697880901790b765f58007171e1bb41d882f3101a34b41cb876d06622c3c36282dd09a50bce0038b8f07621bb45f58d2b077234b423082f28773001c5c78d2b17d60f1c69288111a52142c62642dd8f223132073d39910ad001ea4980e71a5e0ee41328381269a2014404800681cf31341d782dd1a52524c1d99353286e2fac98e801307d201e403f8d2d01ce1db453294a485bb0b7417e943685bb1bdc1d9935305ba27940af43e997d6203440883c71a5634a469283490a490cf63878d2c85e70cc458742efa9262e3c17a80df29365b9c1c1958d05e604741ce83b5161e313435683e91a2a0434697878f0dda2e5c26b88f90f36256c695939911c213c432883f30a2a145c177873d067a204c3d48d2d073243ca278c95d11fe2c3c32b84f1123a34a2278c657102219cc6968d250d8219aa26bcd15189a524c5c783ad0f221bb417a80df0fc211bc26b8b97021a23e44ad895f11c2216428b83f30e6e313468a810d171e051c12a81bf09e2027c012978519c10d36a4982f501be1f841da879f253a526c1a68255191917c65c586328663313419880bd101a34ac1e38d250066097c36c83af29c25302198c8130662131e4048d2e866334b4626833117d61db41cb83af294a206c6944331adce510419880e30c3d0cc6b73931d0b6207b41a586d9008e057c03c84c6811f0cc404745ed8b8a08f22e1c0e9004d11863b387850dcd08f6206823c819b1ab435280cd08c116061d9949305aa054c2b8c49f051112a6254811083ab24c40ea436d85da0db2221c5610729004e00984428adf004c39340a5802602922b5c0130f5d159e009868288ab004c22a4563802618d21a2c0130689157600988d28aa7004c2ae454f8026305a2a1c0130cf500c600980308a1f004c70944e9802657ba270c013175d12ae00985808903004c2b744638026154a225c0132a9102d600980b48843004c309434d80260d321f8c01309c10f46009888e877f004c46443b780262312179c01305e50d5e00988b8868f004c457433b80261ee2178c0130be50ad6009883683cf004c44d41cd802620f20e0c013110d05b6009888482af004c9af4109802621d206ac01309d101ce009886c80bb004c435405b802621a202cc01310c9015e009885c8093004c42940478026211a013c013004d01160098072808717b42f58fe4807300e44fd815680732b0486140198032487c2f8921c8033179c178401798ae561200ac6bf076d004e01c805900ae012400a80130086011402e80190396016c023801709aa0b0c0af80d4802f016c023805900ae00640e58017002a004c0218045021202540b6853b279a15d454a81010fea11ba0b6c0470ff2005a084c047002e1fe402d825f008e1f8402c80570032072c00b80150026010c022853b2882021c0808a9503ca1fdc23140b3900a0032023c05b0fc2006400b803900ae01740598c570212011c26a4109803205b206cd7f1149e0f3a059c01900ae01640e5801501fe2a5202dc05900ae00640e58015002605740e640478922119a00cc813002e17e40098057002a011c05981c1039a021c0f2815d02121e3c40c859700b2006402d805d01b20fc454a8d8709b60d2c36d87eb12b220940f385710ef616544d741e7957628ec6c289e68383011c02c80150026057c0e040b381662b240598595148504260848047039b016400a81c181fe307a084c813002e4f342df8a550b2a286a059c0170b86011c009801502be010c02280170ff214ea023c5fd002f005c023805900ae072c15a4017802e012402b80130675011e00980570092005c19d80170092011405985390e4a011c2dd85a314fd011e52485a914ad005e0248045016614e401c805900ae010c02e8017039613542d593cd008e07340e08a49038e04220e0c5b90b46282a023c05700ba00e400b84d500b2072c0248045016614e41e881c71492282c0598049002a004c021804503ce1084287810d202e027c0d281b1228a1cfc0ae83b31311005e0248045016614e400b8047038216bc2dc8a088383281c2d98a44808f01140218013002a005c0af85ab009202cc29c804703820d1c8a490b7228a448c7ea850f036214ac1df848122610d1e0a7814d13e107060098015002e057c02b8059002a) (ReplayFast.packedGroup 6 0xd741ad8044802b201c17a813107064b5c00a80f30fc2524c9ce87190e461c7c40d83c10c120224321970307b214e424583bf0bad04c6394825f05ea005435282690286074428780690261074603884410872235c4b241318d5a1f8412f85a10d6a0054022835b0e761c8c09894be82870054287801500d211fcab5413d91b63fd414c8ffc81f722fc03f82ab0a7100561ae806d05ea1cec04480fb0e3e1c643f083170e461ca42be813d03fa235c1ab826b002904f60e884fd2a7d03ce17a80f3064e050c19582410a1d03ce09e881701e50bc609e803084c711bc1a2856e80a353bc2e084570fbe1b44b03943b2b420d4c25f84732ab601e407883ef08e20f4402882632d410ade193873b12f203bc36385de84cf1c1c3b1408384ce020c15b82be851f13fc0da81b7035e3e9a144c5fb27d9096eb0e84c084770ae448b82ba83d701a411d414184b60a3c350828880b7016c406881900f5016e12f8413069e033c12f96e100b607ac1a7807904be0bc498e801302810bc622882f080b70d3c067825f2dc201e41e2805a87db10a40b1405bac3a5104a2395570e921d6c17e805b2606009c1f68d8d0c4618fc38b896a88270f141c0440580d21302196c32d252e1e6c23743e787ce30221a4cc0718de0d246cf43e798e20d246d042f1a4ee556c178434f84be30a216ec2dd163d0676348843a81875bb45288f8b033a030a1a6d61d1b8902363ee808c85c7205c40d880707ce0f3440b881b00820b8c026872914460e541a792bb071d05a62098509095e05a41a640198032460446e918286eb038c63088008583465c8c6804f219d07060e0846e847f359c160899b0b2e08fc40a8d63089a24b42a3899e847f359c313899b0b2e0b041a98d67047e12fc22685190df610141ba96df2d42191a28cc3f31abe4bdca8c95a10cb21b446ae437585821c0c6b3823f0dbe266c33784ab0a321ae436a86d118b616bc1828d5d06ea1e443b4895d09a61fcc40c8d628cdf359c11f899b195e20644098d63060a0e4437745af8b5e16d42dd8b1c8b5f2cbc2d78b248cd71954a87864e8cc316540e1465ba3a647c414d90128ca313b41ee416b89e205aa1dcc7df07710d3e390834e8bbf20ec2ef4611a936242a030c50d00c1138e3ee84e288c714b430840cd8d660332145c75505150e9e22683a6808f011c2314317862e16821f3c3e71821192e1d88b6b072e265a31ac6350722208a31acaed073230fa309c4350c2518ce5f882a517c10ce61d583a105650cce19c833320de0cdc8144333866a0ccc811461fa88e49ccb0a80128c330ec41d58c908c2f0ffc672461386fe0bf4a2c4307860e25ea305c4d10a5606247c28f1d03663cea21fd697087e51622fbc14f029a32f22f9c1ff180917c66478391187917be2e490f12272069c90545c98d3e44cc0da90aa8a8b06d40db8fb081d7044408b84eb01d615122d2c6810385167619d856f0c160352080c0c90272526c080801b05fa53b40534583829e05341d78c3680ef01dc229456d8c0635922b3c7072ae1090e12186250c96551a123c24702ad14ae848902903663e6a268d20b21d606cc8034191998606040c6917482d705ac0c884d10a563d4c630967b28824d1c1fd454d8f3a11bcb3d452b82d65a5c0c884d10e1a066441d852b093e2b8c7bc452b830e401a26bc4d70a5606740d08f3b093e3eca295c251093e3e1226bd18321863d4c0d9849f1fc113460c884bd81162b8c6fe41c5830a430a0c8d20f02d70494268816b03225a5c1794191a21e12f429d849f120505ae0e284d711da5a5ca9d819102d63cea0e2c14d097a127c292852b28da4d2406782b50266142c0e28ce5180a32c461c8173021a40a2295c4bd093e0bcc292d6971b2a14ea25ec7e10fbe12f2285c52b09ff13fc0d681a91f6513fe7e581b32159071626b850b038a06540cf81811f19071629d8521038a1ccc27f809c8a17135c17944f189e20ebc1d58bb289e32d9c1d88c7a89af0494268c80d00f5131e1e58326897b26ac73c4487831a40e2047c08f052d1186402812488bf0bf424043e9a1d60f0c86c4055890e04342dc83f900a90ee627395eb062614f21d6c7dd01be138a1b8c4ef004d0c369a580b485cf162c5fb82e7195a16346ac83891022354c62c8a79114a23cc40695011aad0b9e2b6800b0b1a3562052c5c50bda579a021c043203217bc7f340158baa117c25e400b801600cc0038813101a161c1f3400b8066203400a8813001500561b880330bba5fc41e380151116160c052943705ce0c345e58c03075e5f72186c5dd11160c342d485f6861b378463440a5878e0dc4019830d08c20fa46f08c02802b160c01983710dbe20343ff87d7098e1fac4ae93ab2fe21ac41e387db1b1e1aec00a80a51b2619641d6896d19fe140c5954015901a5fc41e38d8f00660dc436f87ff0fae131c3f5895b11c2257448a86b10bba2e941dc83b128aa036c6c98d630f460054595825f096200340e380f721220f1482a401590f6303c00a86fb19fd131e40684c70065029636a80a4898f1e442c18c6c85470b241518097185d0dc6409881106e11186019830d09a2204c445800687d358dc4ae93ab078e2f2c63487670d76264c333952115e25d4c30c43b9901a31b21d6c4b30f1a169448f42b385662ddc2c88b7085670acc40d8b7c8567)) (q (ReplayFast.packedGroup 6 0x201ca2b863304ae2d4a072c00b17ea1ac405d80bf01c217342c289c881c31ac45e480bb017e2fa40868809024a15843a185a3001a440cb13933f0a9502ee35880e101762f22070c6b101c22f1c0728d8517b5039600580e117c616244e494ef0b1e0492070c7e900161ac405f8595137902fe5728be4800b17e42fe85c50b7e0c441059539000a05bc0c381e1001614c408340058b8a17f4188820b2a7202fc002817b183e0384081404f88fa0f4a002c3110bfa307c00585f50bfa0c4488b85f9222a10a42e2820b2a723f0405c803b0b2e16fc0278349017e0a542e380e101ca14ec852839d024609d440c881b07820f0ca1b910d068627642af9473046209bc002964b072e0e244fc42758016039406f844712c232ca105c3110bfa0e3a05fc5c50bf202fc18885972a720ea4a9c80ff00de019c22980a8817f0c4402785f90bfa17d42e285bf0bba002c05f820b059e041eb4b8275020e32ca167c1870891082e0c3816f0a62078205fc59706920efc29785310a52297c05f817b0207082c7ef40bf8016141c88b80bf214a10a40918c1f059e15442aa85950b161e9c081846f0b490b3e00590a50a760a5447888ef110644341d983c107860d0c4ec95630462441c167831904de157a1dfc00b077e3f0488987d322290efe0bd8c1f1fbe5a5c105c1a504150d263f0874b0ea6381429e83bf08f639a41a4814d029e325a23dc16f03025a5c71543bf9d0205bc75243499d4211f47064311801617142df8cb30b7e11d400585c70b7e0efc6d185fd02c2013c2cb881929260ecc6cf8c0714821d9c4ad888918de0d241d782e908f603d434c8ae306210efe00585bf0bfa0584027858b29260ecc1df967b181a11ee1d78190809f002c2df804f08f62e9c2c58b9888f716fc23ac58d0cc10f4e04b85ad130d041e04b8bb708fa2a5c64393d2809f002c2e285bf0b2e013c1ce8475299e257c42c810707a6002c2e2847f2a72041c2df85fd08f63f040bd8fde88ff013c60e800b020e165c2df85c5009e11d4a67895f10b20e741e9c14708f606ea083c04f0bfa17140c28187020e3074a028a951e365a5c0cc8f38820f002c0b785970b7e17140278475299e257c42c839d07a6041c0df847b813e32ca1e9c5bf0302061c2e2953907a611260b781e087a7369434c869a877f002c2e38d58809f013c2fe85c703220eac1d8800b077e324a027c5c5009e4bf42fc85fd0b7e5a5c29d883b296e4c7434c80e3004e021c1e9826d01fa2ce44ee43d38e361c84286404f8bfa17142df804f04ee5a5c54a8da505e640cc14e827584ea060464a4277aa7250141c7404f8016165c23a94cf12ba21ec1d885fd0b8a16fc40c881b009e16542c58cb31462303c596868128825f7c0c8404f8b8a17f423a83b108f616fc13b800b08ea0ec42fe85c50b7e013c0b08367221e14ec0c295391e8d013e005881b1032165ca67895f10b22564993895d11960ec42e285bf0bba001c6598d55146a35440a7809f0892302c7c882cd05961c2c0df8573009e1cbc1e9447ba5d60ef223ac00b0b8e16fc3d58d59001616fc2e387ab04ef16340e142759f1e05bc7c6427380162bd42ca8aee80f7002c03d427184e609d47b682711ec109d613b8275233d09ce8d791df04e63de2005c8130015020e3808082804b009400e859c88e3263423a444188f6110a21cc5cb2e81104e2f183268097012c326415186e6054465b40f781ee0272163c14f058d08fe2dd85b5047d02d634c80e300f21d3c94f84b100ce02d41fd440d87621b8435b43f5a80a3f7a1f7c3b302a50f661e6805a805f429c0c3818f217a0ffc79a4021822e046403680230042085c3354005812e00f40838707222e44548878123017210a41e083c307760d0c4ec8cfd052a08c4002964b220e00bc95c8ac6878f20d46ee43bf8b1a53bc63843a9938217f4288436f9646306209ec13d0cb5047e08f850b09863f520cac19f032a3f121aec9bb06ba06dc0d18fda86bb3ff40cf916686b7019c9ce435789b652dc2404063a67e5a5c074806315290d4e005881c868b1e6c32942ab8e0e509a019c7b50f9a0fd2005d7f1101a0034bfc800b00660aac33481c70b525fc4406800d02c224f41a281c3029e45041e28628868b0ebc1d48c3285572034bf882aa85cf492c0184105acfe0412156c5350c760b0a019c7ff00660d4c1e38d4480670b9c3ff881300660ab4660858719990b9e3ff82e6858f071c16342e7855a0d14bf882e6855b2034bf8881305590d4e40688130b2204921a2c80d127e070a005c80d00165fc435842eba28644f4385912880172034409829705d6161c00542eb9026203418082ac8017204c4068301001a0a5c3ff800b02c21f5c33a880d001632f2145c6a914a50906145866c80c31c0c03041d183a21a9c7bc41d1831e272a004c1d10012204463f4009801232143ff8c830482164c6394241801220246424009868a2f3c1208c3b05d61b7c1c48009029a0dbc4558c5d0b5216f46348c732bfe311a1a2d7f103a109061208c730b26320c40682ab855a002a120cbcf0482256441288130ef6320a120c2411026320a120d72518ba1634a778c6883a3320c0a1c59518a104c620685ed2f0e14e4ac9860481e712b410785e90bca414a00ac015078a0f2ca4d8089a41e1cea00ac81b100e00540798030808b) (q (ReplayFast.packedGroup 6 0x1c1c01785a50a5e094c1d2814d05da037445388a5115221ec9cc88590366202414b81c7109217140dc85ad0f4200941c5823d0ba2125410f82a70a720d443ca8340837304342d181b88367169440486b107120534297822904a603744548859114e21ec1d287dd005e0a5c00681c71092171437f81b3037606e414d810d089a09742d69787043e473a0d9c3a50b46167c2d6857d1ad614e43ca81b2845314a43618228832f0b148ba829d05323f7c8a891ef147100be0178b17005e16542e34099ab0a4b5a01fc7e70c322f0a017c099005e09ec164803f032e186412686e305921afc1cc852f0a3e4cdc36b895d0b8a21ec47f84071b320a843888539012e0e2c25686fb0a6a16b418284a70afa111447b41978e0e0d4c1e283c322be2ee403196d0807f026413d8619059200bc1378197007e093437182c90d7e09bc1cc8315072614bc35893370dae4b5c4ae85c510f623fc97c8400832f02641b6403fa3be482c1e6803f032d09ee04c8229978614a43448b68807f477c25e88631ef100be04c8707005e00141a9402f8e0e02642d6839f059200bc28f8c9107320eac086835307d217f499f9697183d00be04c87070b5a0e7c12682c90b2e09bc35f8a0f0fce1bf4206895d0a024a3c3a2887310f610ac01f822904f6366401783cd13ba045c1e480b906a617d42ee812d11a900be12686e3059216b4383826f06a617f4600808b04fa0e641c9852f0d62043408e82a3005d0e7e5e183a30a510db65da851e8133120c1b48809052e09bc383836d0f3e0e342c9809886db120c4048297071a164c24183690972093416486bf04de1c1c2978099073e137c1b64483897213d440482970ad6120c36485272f125b1c006949b29d211ba241c2970daa0b2435f8483124621dc2c98ad30a5d15ae14b856b0d93164c2d2456bade21e842b586b1052e1b5412682c90d7e120c04f89251246209443b924d0d92366236ac5930b891b261d5852e8d87202436144b9901212e414b44f5876a0f0c40483c5052e12e416486c90b4a0e6427a46c985920e3427ac1c722bd12e62c98528841b173c54e84f48367094c374820d097206cc15346c78a4e3642362c52726711b0e2c982968b5b26a42d646c185e65a1454a4195a826573ca084193832606548848193032a06ac7ed405589fa50bc23d847f00aa102a293c8090e9e1fd4a1d80bc89970ed4a234385899650141c24055841a1ba402a45099d1214220f4c1b303d1132e1329442867b05a40ce833d0d3202d4a1d426d82c209b4071873a807700ec4b843c7888e0bb427c42eb984a291c38582eb078e3f5c0d38ab2878f06c40d590b885d7291c612870b09960baa186c2f506190a7e14f852722710dc63ef83710add07ce1af81f28017002c1e346b980162a6a2f8c00b0be11ade0058daa8c6b002c31a46af801628c21b3c00b06cd192e005864a8d4f002c5ad438b80160e2a18ac00b0629157e005855e8d43002c41a430580160c120ebc00b03ad1a7e0058ade8d23002c4cc468b80163032341c00b1369078e00581e28d03002c55142038016080a04cc00b013119ee0058dc28ceb002c68141d980160762339c00b1c4519be0059472896f002c25b446b801611aa336c00b166507d600581f48cd3002c41440a180160282330c00b1bb502f600580bc8293002c0a4465b801648f232cc00b29b9194e0058b268c9b002ca34464780162ad231fc00b157118ee0058dce8c67002c5624629801630fa313c00b18dd18260058c628bf7002c5d345ed80162d722f4c00b173d178e0058c9a8bbf002c6e545c780162d222e2c00b1a2116b60058d808b4b002c66c45a1801636da2cec00b1969163e00589fc8b0b002c4fc457d8016367a2b9c00b197d15860058c2a8aab002c6094551801636fa2a6c00b16d5152e0058c4a8a8f002c649453980163752297c00b191d14a60058bc08a3f002c6ef451980163422287c00b176113fe0058bc489fb002c6be44f98016322a245c00b1b8d11fe0058d0c88f7002c5de445d8016344a229c00b1bb9111e0058cd48873002c6cd440b80163742201c00b180d0efe0058ae88773002c56a437b80162c321a4c00b16050c7e0058b468633002c6bb43118016350a178c00b1aa10bbe0058ce885a3002c51a405980b213e4a6c838508b6117411dc2fd004d07ce3ef87c10f9a0f2c402881906ca147c0f9820b887200c20f9c7c105de206440287b70bb21d040f9820b13021d040098d9683e71f343e087b7102e0f041e583c9100a206417785d909ce0ee43a087df06c65874b01961500ae0dec20580270a9a48ec0f98c350322127cabb823b09e2002c16842ef86ca206440283cb0fbe1edc3e087cd0a3e54b40184275983e0bbc54a4257a1da481c0d8900a84171f7c2768ace83e7100c1dc41e1a40e17ac9044197832e068c0d7910c832f45d40cb9132838b35d40f9849f01da05e6b4b8510820f332496483ce820704e417840e5897e003a070d0fb1cae0394081920f01c1040e72b828f215a127c0bc8f3a81cb40a40c690ea81c3071426b40bf83e6243411040bb80160c7a047c00b017e02ec092808f0b1e2f8a05fc00b0d62023c05d8125054a163c5e940bb8d6202ec40480be811f002c35880bb017e0384404808e81c3002c5e48bd907421ac405d80bf01c21e841768bf501ca) (ReplayFast.packedGroup 6 0x15423f40218042002c2df867b0b41008600584e70af60084229808108fe1baca17928712b2493c1d78147012e111c35094790ce2002c3ce84e70cde10849b34097815e11ec0a3802108a6020423f86eb285e4a1c4af8859001653bc2d083af038e06ec04b949307de0ecc326920a815f051c00594ef0b420084229942f0f22020423f81c708390206925800a8043002c0108055ade2201408340218042111ca17800b29de16843d085cd28ae11ec424847e8043002c3d085cd28ae11eca1783ab076a1cac3be934108fd007ea7785a0801713e427e808108a620242d085a3003e111c0058418803f02042298809003e039c9a6401f8102114c00f80550a4e20242d083b52f1202ba00fc47b0756020422988090b4213f4086801f0042173c057c5870871008627e810d0102114c23d83ab0d8a007e37c847b0a4e13f440485a10b4611fc010809f01b63ef40578975003e19aa06dc7f90ba63ecca0280588103020440c8154810313f42dd8797010211eca6a895b11c2168406d82f0810304dc0aa84fd2926111c1e3814d01020ebc92c883910aa1a4caa9413789fa05542b082f105d20ebc2dd87d5021a1e5c26c8773269e04dc205847b0292059c102936911224e64b16895b0d1e052a0b3c79b0f2e277c32a848b07e61dc429f4155875e13f42dd867102aa158413c939912b6087a0aac1550ce2524c350415589fa19c423d85bb0f2e53544ad810d11c2529c178413785d216ec3ea810d0f2e53544ad939911c2084c3e38517091626e42054081838e0202073c80501bb524c006408190321682005d42f05da0da427e8549026e002c21c814d05da04343cb80dd0a2a0fcc040847b04a61de404b809f058611fa040c3f307421c04040831f049e26c43bc88a5012e4e6416184e508fe08141fc8303081502061d0810d09ee020404b8205037e039c27240dd8b460e8408688df11ce493c42d8897261a03744d881bf09ca11ec125831f012e081416a8b34826f0e842d184dd0eea055416b41078ce20ed40f140d581aa09f4806819f241503568ba8fdf036e45ea029c1c501aa01e43d096f12a7220143fd86ab0d5a479440487dd053e041ca4193e702ce587496b837d037a1d241e785650912014cac4813704b9059e4028809053e4f9cb788c43024a11040e280d50f42083c03c91e502ce2c14074823484bb296412e82dc853f20240e296f101aa2014092820f2eaa10cc1ca420f8eb613ac27394472e3d035640487a12de20a7c3fd405381aa0b7c170805d00a64f7c2e1854081e7083c07990990bce414214fc4fb16790a76293940c85071bfc156427d83465eda0ccd00321ca06648b6425d84ba10ea13dc59905061a6c1858a9f03323fb212ed0050612030a120c1cd152108ce70d96388337127c14f85110307060c24f838f0cee01fc0718013004e05740af834d03364aec3029437076a0b9ca02419b8306127c1c7807f01c619dc0ae8013286e33720c1c183093e063c907817b1e9230740da81d083075a5c24f8183241e063c0bd8f3083075a5c24f818f030e3cca0bcc54306c2098a065c0cb1dfa1f743f081fe819705e424280cb079e0714a02819b2d420d3cb0e832f048208cc1398183049b0ebc1d58ad6846718e43bb831b114506e6013845508120f6c119419b8a4e5b1a0bcc1792d42071466e8851282e0f3c03581b90482066c0c1cf850306460a0cdc1ff100e4794172940f1a02066c0c18f3e848343c4905819b22f505e6b50972b02f108f600d80a6845301fc074961d08aa4cfa10fc94529d619c20f6c6012a05073e2d48b9c837b154c45041b983e60854b8b41b380f20792051c2db01461a5a0cbc5270ff62014a4d800c82db112450640078b2a16340034133826609020a1c0df04e9044e1d786b6816b1b64a1e816d004d00be23c82952f46044ca0294f903e1009601782c504521b8c01281430756065c0d980bb037a4b844ad895912be4e6441288590ef61ac4b738147016a00140dc85ad0e6220e40c394a4837b065c5da81b2816b5b9c12f834f037a116439d81ed01c602d41db8698837b0bd401a41b3832e08a40a183ab005e009412f87e10a3e4b843c8895d122a073cb73834b028e177ca2a853903660a5c0e3841d07c617120d9c025005e073cb7381470602050c11483ab032e147c970895f10b2256c47093990f2218fc32382cd05961b8c16281b3037a087c00281b90b5a1cf408688390a2e24140df841f05362d3419f421f84be0d3cb508168839f050c11483ab032e147c970895f10b2256c9cc802f004a097c16286b105d202ec0d981b9069e5a840de816982d2018c19e41bd8b6a16ec2be94ef0b5906e61d58597000a16b40869369053606fc0b781bc836717f402d41978452050c1d58025005e0b1429381971012513c1da8297001a016cb6381c72306169c2e24197804a00bca278025028608a401788090d620e5c1d582c5052e00340e3805b076a45d20a1c025045200bc162852f02862024a2783b50a4e0a5c00686b12d8e071c02d8397032d050e29786bd0dc600fc648858d18da06cc35896e70696051c0ac8143061a1da43a7878309a6061c2c9841d052e495462441b38e0e0e5c3b683532ef253bc37e4025845200940d981b90a5e073c64841b9829a094c371893706d906ce32f85a4804b1b0c3ee82290dc6)))) (q (q (ReplayFast.packedGroup 6 0x1a042d48193020a09e4284403b84fa097413c827f00761a442d98509025a02cc13e825d007609e413f86910b661424404812d8bae00142ed403b84fa097413f803b101207d405982c6807709f412e82790abe0a3401d81f5038e39a4142403b84fa097413f86810b6a09e4146858b078614242c684790abe177425f838f183e0a1c24f92810a06276452f869f0bea0f040c382cb025a445c7e0842905a200ea146c27d071e307c143849f250214ea13ec27d00f50a1628183ba84fb20242fe96070d0209e413f85b504fa063c7a4427f84fe2654201427f872e0e242b9427d9d1206341e2849f207e45047ea9281098509e60a6814f06ce0e5c5ee425d820a02b41c781050abe1f7c24f82790d2209f404f869f05aa09742df8355183e4a04167817b0bf2445467e847d2a1e0f4a12ec27904ba07d213ec7df093e061c0bd8fc084f304142e0845724a615fc60f852d0061097608285dd0949096e24f8510820b041460f4193832e0032025c1930095096628282b284a7165456e40818e0e0202024c7070091001e383800680331c1c00c40538e0e014a00ac7070c39002e00a800a811b0234005424f856e002a126d74f0015092e38386a684931c1c219424785c6002a07cc70701f10916383971c80830104005423f985a002a11ec707084508ee3838d648473183c00542358e0e2d82119c5ff001508beb8c800a80430084005421f8e0e310a109c70713b9083e38389a0840b1c1c18741f78d9e002a0f5c707052107a61f8800a83c75c1c00541d58e0e548a0e7c4f30015070e433800a83831c1c95c41bf8e0e50a20dec92b001506ee38392a6833f1c1c3434197902e002a0c9c71d0015062e38c800a83131bdc00541678dea002a0a5c6cd001504d6365800a82331c1c3824115900e002a076c81b0015039e403801881b30934139408180320d4a024c01901b1001e02480810b6a001c2fd85a929de143a003c5b5000e2e242de94ef170d001e2da80070b52492c5d1400786d253bc00340818032012404094ef175213fc2c48b9a81032ecc2cf85a71752492c5c640498032020427f80490103165c04b81cf0b7616f40288b84809300642ca8b9a8033020400c8048815b20240594081a69a2024073405d85f608ea024c809008f19cc234850e8033202405683b5100a0f341e480ed008e0a54040885100ba0564b0e804902b6009c276872b046604548f285270ff61ab41be87490cfe4a4400584610032118c979825c8033071c00c828507562bea08ac0ad100a20241e480ed0019020605683c901da20141da8809001a0a7202ec047015a0f2407683b52c3a4c7402e825f0996004c03c94cc80bb02b41e4829510a203b41da83cd100a20244ee886301fa00341104047876a202402396030179011e05683c901da0f3440283b510120a54293805d1342132c93987490102011cb6380531236280c09a408189961d2436983b524e6097c038806f2c3a20143f0872b02b6012430f842702960fac37c862313ea020202ec0ad076a20141e480ed022a5874404805d0e56056c02483d5004e046498187f70ced04661da80ad2c3a056c01383c901da218c08c837d0e924b9a0a5c4250c6218ac37c8291048d0466352974c822b5874939837f0702184477c87490d4a4bfc315405d876a02b4b0e83c901da0f344028527263a55141be8749008e5b1c3fd91e508221a7497f87ad0c56280ca438ef900ba5f7c0a24047aa8a0df43a4961d0fee011a076c3b50a4e1b1ca4d81c104d903ae51f827e815b03ac1da8809015a1fdc0cb83cb100a20240a540ad901203aca3680ed076a587405682950a4e5b1c3fd829d29f207dc90783ff06de04540c48d4681db0ed4265927300b60bf43fb835681d70ed4404852701da04643fd86ad06fa201429396c70fc21d2411c80eb0ec604d61ca8124823303b43f083cf06261d2409a40ed801602b407682c91012046429386c723ca5b1c402800b079e092449d940f09aa062a08cc8051012149c3fb81190ca60704006411989960bec22f40ed90120a5429380ed0fee065c4028527280a173ca7980f108de0032076c0ed2d8e5012056c809052a149c05681190ff2059c1de8417280a173ca7980f108de02ca0b3c7f910120a541e58167019212120b3c805148e052e907873b001904660568809052a149c0058119269251b41da86c7092a587402d94f90ada085c540836f096e12cc1014119815a0a54293822f0e264ce4a0240ad852a04640a583b5015905563df8238815b02b41ae414b8ff204644048295064a02b40c9933f273a5bc42308763070d04661da8612822f48e425d40ad822e5bc41c280ad0e92019c0754117822e0464033823c80971d440254149848a07aa09bd44104b504565168114820f1f842c040db90120db2057c1b503d1020e3ee8082800f001c4df40978fd208fa040c45b0ca101562e6828c80431b2c2ea400b80421634005402180aa0084040809710120af204bc02103860da44618081012e347400580550ce21d84a1788091aa604341d794db12b625649cc88250cba18dc5f88b1529260d2cb73868d1a7e051c9de818706d50156010881900a9025e35794ef0103008402ac2590015014602881d480431654005401fa80201fc2b787fc8017002c21c858b05e1002e005801f0042002c2d485a708a6) (q (ReplayFast.packedGroup 6 0x17f42588c1e828f1f8424f8147183a49ca0a3c10700fe50140a385c12a7d051e06d87e1093e1014053413d808a0a6c822818720d904be7cc81871f1d043e0f783d0820b0414084c181030e1a6a082c4c907e9036eb73810502b2056c12f92d705ea00d41e283e1004e036c07680410ced036e12f92d707865b9ca4980e7017604140ac830d0e9e4954a0283c505ea00d41f083b70bf203042fa85970ede53bc3d284590c86077439d96970f060e740a3834b09b6153c31e864907be036c00481090bbe16546a041098212043c35e85950e6a19e468c410f8622361418c41099a8a165431d40db844a02ec2ee86590d76186c4839237128a036c299866703ae29d42ca8187147a0b02082c25f25ae0f0c17a96e7263a00d439d80e30169035e287809f0a3103164cb8bd507562d7a05bcfe722ae0a6c8b24045893a061c0c69046800300a4123814b287a09bc9a4946d042e02dc0228a7b2d420ad4225843f06460c9c08d8aa905021d5417c81e9121a035c08a83c503fe3094303850b148e32a406284290bb208c416993830a0e22040158001109a40a4199810e81af062c18b4045816e00a4123814b287a51b410b9349045e2cf435982610c42041406b851d008a065c270970d022a0eec0ff8c0510de1a0c1c882b2820b052c0148247167a08bc3598621037a07e413080b728da4d24a1e81c3022a065c1e583c503fe1a1421f84e1064e182c011875111c604242ec40b7848e052c6ca8375022a0f140ff81d081571a546118104811f023c5c485bd0b7616d45c394ef1709023e5c685b90b4e16cc5d08bb329de2ea2029c053072e0e4c1dc405395960e642f6402980a60f1402980290bfa01ea014c053079a00a441d808f0abe02dc055810b8ae2582205bc053005237140b0889901d2139c1db40ab811e157c02983cd00525c346e2816101561a4482f869f016e51b40fa80ef0d0216a410b813c81df4794b788282816f023c0558691005201440b040ab811e02ac2d385bd03ea202434040ab811e014c01495d30156063429540ab811e014c01495d30156063481740ab836206347d1408f80a600a40478523015602b6268854521e206c480640ab805210d4029408f80a600a421a802900a60f340b084570af24e14277959f02ba1344042810b03fd014e077808f00525c340b080ab016e157c056880900a647940fa81c7025e0b54428869f0506507434840ad8052023c05580b70abe03bc0b080ad079e4acc0f980b1017615e40c892550d461aac33286b8815b00a404780ab016e157c16a88510d7259ec41d80bf044203a4045c08b09ad02ae04780ad025e02ac026819105aa07fa097c029011e20ec1e792b3186a087424f812f030e063457940ef824e00a407781670312501408a808f016e1a0434885690d3d03be09380ee825f20ec54a8191043a127c38a8105abf64302077c115011e00a441d80b70abe1a040a582470a1a0dd49ff80ed03ea071c2d491831146127c6fb40b790760354acf972b093e038c0be408f80522a3c0148161016e15dc1e18dc510762434630821d093e023c3fc812701de077c2f08b55000503be014890d01de20ec24f821d00f231840b085770aea371408280030c1a22dc36e81e504ea18f40f541058bf21244069800d0bb2092410f842e811f00a448680ef1076127c10e8c6102c202dc2ba83c30782049c082855f2d0a09ec001860d011d04161e1884b0209049e0cb80ed0019041605b87f9005220ec0b0857708da0eea001cb411b92000c5a2870b154902de014883b016e318410e849f016702cc21d40b7816e119401440b787862a540148dc5250203f421d806d0abe5e941ba40b3831a030a058c83b0e8e1d3c13a40abacf600a203ad2f108cd01861f28df6807b02bc0d181b71f5100ee0c2816f0c5900a6014803b007a4a04016816c807b00a460f402d871e0a1c24f4029878a00a401d803d22723bbc90585ef03564a04016900c807b00ec01e81ad036e0f14899403d807600f47e48e75093e0f142e49281179900f601d81af078a17248038ee32502127c468402d893e2c82014c5fd007651b49a4800d0052065c1e28805007a00b411d851d092617ca01ec03b0fbe39d477182b1073500b601d800d032e0f141e6802d179a4a042ad86150f660baa016c03b001a0f2c0148197016620141e287a7269251b41e680cf093e0ad43c0811b17fa31046188105180a181c05b8429046218bc19c82b118ee33d4016863306422802014c00d269251b41e6803b032600a4144823b0a3a124c09c83c520be30140308bdf0362069c7e44029878a00ec006819301661e9c1e683cb00ea03242ad81cb0f02046c3e780ab17ce00a4468842917be00f4438833518ee2c6a055c0c90f02127c18e874b0ea614f450f4075807600340c980b30f4e0f341e582b90162072c055878102362ff46208c310c0e02dc03a815300c10416870912d034a3ffa030c3cd2c6a0a2c40296fb00c2024a03ac429052a0504014887107fa08c40978075223902c61e682b905160f2c01d800d032602cc14a87a700ce02c4067814107fa04143d987bd0c2a2efc5f38b1b005221c488e84290456049c2548bfd025e01d6b25889f00ea54aa082c03b05d64a0415440b3879a07b4553852101920f143e482ea807700ec076807b0076045401d80ed03ea) (ReplayFast.packedGroup 6 0x127ca79851b1696014411a80a8802b008c00a8b4b268e011200ac02301c6021c002801502c21a6400c8477025a10f41d3401580a24d1c022957508ee11cc28d91e1002a070421e83c10556091432a95af01f90116630803507f5008e002883b152a127c03c88090bf217d41e0802302be021c486837706f200d41d983fb267e01140be8b41046a07ac36883d100e605bc121864103b5008e1e08a9500f220ec24f802301d2000c270802906f200d40ac83fb025a08d4bcc81ea818721449ce80aa816f02b400794f2809b013407e838e801f030c019815b02b2003c05b955b00b9003e1e2800e8187003c01480331b8a483c00783cb064e1d6c17c83b6816f079c1be400fa9de014405b95390066003ca00806b2876146c1eb8476816f030c05b852d287502de05b80b2818702dc2d586051032033401a819d0662318406140cd8b565a140ce40b7a67e00ca028c5c100a102be4288036814b0ec41d7854c813b195ca50846a81170584045409b85de0a942a5406190120a5c2c988090b3615f201bc03700c1025e13180288067022c1e280330116027404b81af035202940704033811601d40e4809d012e06bc0d6809b24e602bc019969702963e6ca1f81711e3902be04d807501160724396409781160f1405b80972d2e02ba05bc09b0bde026c0198097093e02740bb817303063cb204ec0970136027401980b7019a060c89c40b7816e033604b809b013a00cc24f81d10bde06d40c78f30816f025c04d80af813a00cc24f89c0813b022c04d809d0c2600a204ec09d01150296014809d879610fa04bc09701370f1404540978fc21f7c3ee80971dfa3a242c1839a812f1f843ef87dd0ea61d2c0458075013606bc1cd814f029a025c2de8819192e18042fb8223014a0fcc652979701d9026e3f080290fba1d543a986b30d52022c03a8e79036a06dc7248e09079a0f2ca7d94592d2e07fc00d832905765e7c052929681170a1c06a825b2d2e066a03ac0bd00f61f7c03a819b0b5501d696d855d023a00a2031c59713364fe4238403d8d5a1ad4a2180cd094100de01e80af1f6606848614033851e047a015c0350056022c01b87cd00c60f3c1d9803280c7097c3f083c52c12127c96b8140806f00ac04580350fc200dc41f8063078a042a031c075003200d401b883f0056022c03183b3280a505c19796a100d21304105953e80c700ac045807f006a511c1e7805d03e64c7201bc02b011600dc17a83772ba6018a045c2d510a1018e01a83cf03e60d8c34c8136806f00aca239437078600ceb50834e805701d400c80350fc2018c1e283c106ee02f40ad802b00660f842b18030805702f4031837700ea00641e283c3006a1f840158575011e00c43ce84a30b9659ec04582670ace4e7401b82490a79022e01580bd00ea006403183c50fc200d41bb8575011e00c425183c301160cb436c9542811f1ed4125841a81171f8401a806306ee02f401585750c1a15dc0ac807500320f041e283c307de00c42e5808f01162a52047c26f0211022e00c803504be1f84088853100ce0d14b70811903bd00ae05e815900c60ddc03a83c1078a0f0c1f780350f4e097c3f0834f096202cc99f811102aa04f4283879d07ee139c29b806702361ef408b96e10256190c015842d0116071c07b408b99f606847d289f71f2900ae112808b005637ec04e85950aa9022e0608aad19f603cc0d089b3136e026a015c225018200ac0bf822725be2aaa031c07504be4b5ca23961d0e921d4417e8063079a0f2c02d803504be4d24a3680870982033c22596e109021f4445b80f90365018ea2382fd2c3a097c96b803500c607cc1e4836302be01e4260406380ea00641e782e105be511c3a480630ea200d43e8808b04be4b5c3f085130eb61d440a288450a7a00c2031c25f00ea006496b83ef2c26018a045c07507de5a5c00c806380c6064203ac19700690186030825080c719841d88046806b097c3f080db006a165c045806307860d3c24f80f5096201d46d280b280eb018c1d980db006a165c073808b07860d3c07a825f0962041c0fb864301da1f8424f8233011e11c408784e700ea273c05992f3016e179409241078fc2127c05d80b3267e53bc6d240f58fc2018c01a859707860d3c24f808b01ab12bc07a8c1e80c7018c045c0350b2e0f62031c08b020e49cc07380350b2e036c50983cf282e091c06a80070176018c1d5814680c749cc01a8597020e036c5099417015e018c070408b820e49cc01a859701b6097c3f0893b079206541e59417069e00f4045414b886a573ca2c413d9b4a139c03a403581b604f40068005006a041c1e182e1079a121493994870156061c0c6967b15e5051e062864b072e151a09ec03504be039c083824707860f340658169017504be1a1849f13a904a6940933f151500d606d825f006a003402d84b1001a34dc087c1c7024900d612f87e1006a016c1a7849f02d100d607680db000a052c99f814704be17f42fc85f502ce2a5403c8129127600d4b7082fd021e074a094c107008a2a54137817d16820604084c109008a04a4097802b031a3f7c8bc917707da4542097c3cf073a0114094812f14d64084537905312d204f42148163066e26120c0c643168608f4ab69303046905f6012870b03321ea457c416fa6c225bc2ed416781b610520a5c0db04be))) (q (ReplayFast.packedGroup 6 0x5c402803109ce005c4028031152a02f42288c1f0af2172c003824904ce4e742174007817a1f7c00b880500621e7403a846f08a215e42e58a95093e307c003802b007612dc0298203013e010a00bca95017a1f7c24f8451183e4bcc0598575017a1f7c2bc84990f6a011c00b8074800f02f403d8007100a1f7c60f8a9500624cfc24f843b015615d4023cc1f011e1efc3da8072800f01ec273879d100a1f7c60f924b152a01c42cb80750076001c00b837708361d7c02f8a952a72011c33081050432027c06b859105dd01d60a1802880e31f7c03c849f012e10ec02fd39d00ce00ac1fd405d8066003c0b0405b817601040198c6101c6567cb4b819c80b30a4c1b9883b093e567c07188c08097065c020403f807e19a2024d6e7082900fe1cc838d0bc500f60bc807900fe269201dc3b3002d00e61e584e0803f01d46e2808500f201fc05181ff0c150076bd38461022a12cc00f84ef007615d43a78747095a00e422887df0ff2280c00c8805040200740f8969704e900763fc9459079a181cbcf94f92a72081400e80771a0e11dc2188071087a21f200fc805022a0064014803b140612b401c811d003e04942598201007a0f34a368115003200a406f87df0fea0f2c1e2841b091a181c17b83232f3e53e42829471010500f63fc81f0803f045400c80290076047406f8a03095a00e43ef970d007a1fe43fa87f70b6e007c36c80ab02a2076201ec03b022a12b401c8a030fbe0494a3683cd003212ccb868dc50052037c3fa87f704aa16dc48680b50da207f42f58593099e0dea01dc805095a049403d84428073173c9ec803b2e36201401c403b8b9e045400c87df0f42494c273807f012d00e63a785cf024a12542214027878a005e01c80170016009c907883e804f005cb0e8039007600ac1ff83cb28da0f3400395d303f609c41838253077d005e01d800b002e009c01c80070fc20f3c07a82152566057c03c93ce804f01240cb4017807600e4003802b007d002e01d80e7001602ec123400b807600e40268027002e0f3ca09800b008200da005d493000e5a8400580e3279d002ea4992d704d6501400582690d5a039c02081b90079005e013804d0072005c03f961d079e1ff4a0b80a904ca58cca1b8189095658a417e804a802f009c01d8039079e504c00b4027879600e401a83ff009a022401c84350076001cae981270c16009cb04404d810200ee01c800700760f3406d803f90c60b6201dc0db007200ec003803f07f617f416c403f800e07241e796e9032100ee01c803b007e00dcb4b92f31032181401a80070d8100fe01c807f1032013401f96a1014e02643fe403f807200ec3f09493093e00fa026c0e5007100fe003967b279d00ee01c8677007601fcb04805d286d00ee0e48039086a003c0038819079600d430b860b04da574a01cc039000e0134019803f00b21f8424f81010076298a02cc5970fc2127c1d4404d80720354b4b800729f60bca01fc039000e142c2fe853a8073016405e4017801a00da003c0e700be0294003859309e1001e02f8007002e00ccb0483cd001e0e7407388190796016c01f4007802e003c02f839d0066001c3028cdd006e03a40264007873a005c019805f015a02bc1e7839d002e00dc02f8033015e03b401c961d01965a240d181b5000e42ec14c8b08815b005c9798032809b03740af403981da0e7401c801700be039c40c83cb079200d40e2804d282600da026c39d038a003c065940519ba068c0da80070df604c411490bd059216ba01cc017001e017c1ce80e7103200d401c81c9090a00cc01fc26d007e0df4aa280e9015a03641c980c4807f00d4007839d05fa184c05280e1016d00e61ce8819006a03b4b0e801700be0f3c109820f007e030c3a8804d070200e405740c381da206401a805f041e084c1ce961d002e0dfc1be804d0f465394057404d8d6a1ab4b0d864f039a271c1208605124200da01fc39d00be0f3cb0e8a148073504c9ce8213079d005e40c80350bf203b42fe859700be0e740738005014a03dc99f8039002e5a8407994f301c62a5200bc0e700be029435e803f006a0e741b983bd0b2a1c2438580eb002e03141cb82371199005e96b80170ab208d431285b08073084c43183c9018601341038399030e00e413940f781ce017c0528597073a526c02c80c50ef6252491b8a0f01ee0e7429d95f1025216341f340f7ad420e3a02fd49300be0f3416a8c6726a503862c68a6481bb01e403f80e081ab001401940cd9146068c0da8d4e80bf0e74a1b93532c3a0bf402f80cd001e057c03c807f01c258d430184e8819b017c1ce8027a6a60994b0e8027014701e403f80e128da2082013d43705fa58749a98677004d017e1ce961d04ca039c06680dd00be175c07a961528da5e7c410405f81ba0e74066943705fa1d6cb0e935304ca1c0c05186970936125c4f2805f004e0f7406a870302920d940ab80f681bb0e7406e80cda86e0bf4b0e93532926099440c85fd01fa033402894f281fb0f3c066893b2801033606683ce81f319b41d785510966117207bc0272e7a086a07ac1f3079d038601b96970441029605280e081e703ccb0a92e481e702ec028827681c313fc1d5854681b7206401a40d580f60f3a066c1491041021e79981b11e2d01ce1bb82748047206400ac83b0046038c2fc801500fe) (q (ReplayFast.packedGroup 6 0x40038003032e0104015883b001a01e424f8095268e002a006c0070006065c020803b000220ec54a819d01c601fc0c1940502be004492580310a5a018a005c001152a02cc03c835b0129002606693ce8003000c076800b0026000c00a800900165b9c0004009802e002c0018015001a00240e79353045e00a4048844f0071005e3f080290eaa002c00484c6802b002400c8511078a000c08a8019001a005ca518009179a005408986348033003400b94a30012000c00596fb026a01f404680190c6a1adc1d783c5002900660018247001a002c09a96fb00fa023400d9459019e48a400b94a3078a000c602823f03fd005e0198003024d0036002800c8027009c014400d802e00cc006801d0026006435a800900060f2c08a83270eb615fc0f185d6802f005c009c00301da004a00ec009006a307c00180ed0d661ad400181cf00010066067943e801300240058d950016005e2fe80328017001c005401380060104019400b8006012c01940098006078c0198009022a024a004c003101209340964007800603b2002c1970007001c004800b000e000c00996970bf20e3c143849f14be0b3c0b6817b1f8202e485285f5222e14ec002801700a2015c93484ed09de1f2c07f83c3016a01bc01f840f009d005e0918007000a20242ee812d08ea1a2c23c865b021a162c45840138066002e001800701c6005c99f80090016003c34c815f00fe0672005c0070012002c00380091032000c0718045121a0344009400b80160f0c011400b800e002440c800301c6002cacf8017267e0b640558187031e021a00bc0032d2e001c004800500064aec30294ef0d3203ec0ce4003800e0024001401582ea05ec24340098bfa20641e2804d00b9000e0038003001e022c40c80168007307c00480070bf2001499f8015002e00a40b0970d00a215dca008a9500f224340f280650912551c0014017983e002401a83fb1529005640c80068013001c266800703922a540678c1f00d601a403380c701a2033c9ce80090166004e0038819002a002a004c067273a20ec03c806b00d2031c06880cf000e2024014805d02c23714b86890d000a15d42bb83710676104c270832b00061e941e081d50c8a18f436882b902c9001e00383c5002d001e01680190052037c00b84e3005a006401480df0fba005c1e580070eb61d3c2468326800f00240038017005a018400985ad003204942d183cd28da4d2400e8029079600943a887f50f3e0c9c0cf855b0cc6309c0218a80804b00240038017005a018400985ad003204942d183cd28da4d2400e802901be1f74bc4841b005e08ec18a85f1021a2a245759101004a010c4e987b113c606fa009c01900521e842e683ad143a54b2004c02d003200a406f8007024a005c004801300924d24271823b008e1df43e784b30141012600b802d0012004c1e58019005204cc017c019269208ec01780478a46058400e8256805f00cc3e7801d0ba5004e00b8007001200b400c802901be0494b78801309c60abc106802f0a922bfa017d13721de069c9044009805a005c0048013041a02f2004c049000e00b400c81250052005c02380530012479404e84b3269251b42d3823b033e48c2004c049008e014c003802d00320494014801700aa18a42c38627079a173424c86090a92084401780092fc6153202ac049008e014c00b83cd017a005c9a4823b005a006401480df09c6001c09284b30b9a126402a82590b3a0a5404f810d29f23ee202ac3a11092053490d913d0a921fdc29194cb0bd1014e01680190136178a024c007024a164c003802d0032049400b8059002600fc1ff84350c6a014c1a4804909660f3400c93490476017c086859d0b9a1e8402a92ec80bf298486e401380325c340b080130b9e03ba02cc033000e04942c9802d0032005c01480df09c60f2c9a483cd0c6a1f74029834900b21df42e7801d0b3a08ec6128a89021a127c5304059805a006400380490249014e01680190c6a0a9433a40498b0e15ca023c0070b260492021c02502a60c52009c027005201fc064855b002604fc193402d800e02ea00bc02d000e010c54a80e32d2e02ec00c81612b3e00740ce82ff0b9e005a021c02d1076127c00380bb0032318410e80750fea02ca016c007006602ec143838f183e1fe424f8524802f099caa54007800e005c402802d020600c4296954b2d7600ca016c02d000e5a5c00b804300660a1c1c780d30376155c24780bc808700b40039697002e010c0718c6102c2567c0ce85cb04ce03fa016c0072d2e005c021802906be20143d3802d079e0eec14a804701c631840b0959f2e1a3714104819d1696139c2e587c9085e10dc20892b10459011e1e78c1d050e127c097816d059e011c0bd81212149011e014830102da27641a180c114be08c4489835904de0e341cc889d03b2163c2c284b4805b001cb4b8017008620141e180592d2e011c016853a808f31840b0924b05b219f42c980f88087010c0038047009259ec1a380bc80931f84003804300a61314033801707060124a1f838e80a7001c02187e10e920bd428940478086005c00c87e1000e04ec0184043802e00643ce87b50061005e1e288050796001c09c83cd28da36542ad93ed004e5a5caba958518520afc0b581ff03a2371495d821703c218d4575818f0bd63e0a003c07b017a) (ReplayFast.packedGroup 3 0x1800101ce002a000c0010006004c1e5873a8003483c0004003800e000c08a8004800f000c1238001086a20ec0b081150012003c9078007003e021411c83ba801300042bb80030fbe002403c808500410026000970d005205740718038800f0004014815d01e2038c1e58178800b001c0058009000a016a004c0070006012c0058009001a00a4000883b01620f0401e40098002003441d8037093e0022006c00100164ffc042939d00da0874a09972b01d200a400180bf077608bc0c4824e8017000400380030056065c01d8041001a5a5c197800a801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38866 : (runProg 6 (evenMask 217) (s38866,get4 s38866 0) p38866).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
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
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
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
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h46 h64 h78 h79 h91 h94 h96 h102 h106 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38866 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 Z3295 128),Z6983,(R u1 Z5 1)⟩,⟨Z915,Z4417,Z7700,Z915⟩,⟨Z1790,Z5390,Z1790,Z1790⟩,⟨(R u128 Z2499 128),Z6030,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u65 Z213 65),Z3547,(R Z7128 u94 94),(R u65 Z213 65)⟩,⟨Z1108,Z4674,Z1108,Z1108⟩,⟨Z1995,(R Z5496 u91 91),Z1995,Z1995⟩,⟨Z2714,Z6272,Z2714,Z2714⟩⟩,⟨⟨(R Z490 u106 106),Z3758,Z7280,(R Z490 u106 106)⟩,⟨Z1288,Z5112,Z1288,Z1288⟩,⟨Z2151,Z5730,Z2151,Z2151⟩,⟨(R u117 Z2847 117),Z6610,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),Z4186,Z7456,(R u46 (R u14 Z665 14) 46)⟩,⟨(R Z1497 u94 94),Z5233,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2347,Z5814,Z2347,Z2347⟩,⟨(R Z2998 u106 106),(R Z6846 u94 94),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3319,Z7038,(R u65 Z31 65)⟩,⟨Z970,(R Z4561 u106 106),Z7803,Z970⟩,⟨(R u4 Z1828 4),Z5408,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2600,Z6090,Z2600,Z2600⟩⟩,⟨⟨Z304,Z3589,Z7165,Z304⟩,⟨Z1151,Z4704,Z1151,Z1151⟩,⟨Z2024,(R Z5544 u106 106),Z2024,Z2024⟩,⟨(R u117 Z2739 117),Z6324,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3823,Z7323,(R u4 Z554 4)⟩,⟨Z1334,Z5159,Z1334,Z1334⟩,⟨Z2222,(R Z5759 u106 106),Z2222,Z2222⟩,⟨(R u128 Z2900 128),Z6732,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u15 Z714 15),Z4246,Z7507,(R u15 Z714 15)⟩,⟨(R u15 Z1565 15),Z5284,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2407,Z5836,Z2407,Z2407⟩,⟨(R u121 Z3037 121),Z6896,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3413,Z7066,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4587 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1863 68),(R Z5430 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2646,Z6150,Z2646,Z2646⟩⟩,⟨⟨(R u4 Z351 4),Z3645,(R Z7192 u94 94),(R u4 Z351 4)⟩,⟨Z1180,Z4727,Z1180,Z1180⟩,⟨(R u102 Z2059 102),Z5565,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u53 Z2758 53),Z6414,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3862,Z7367,(R u68 Z590 68)⟩,⟨Z1367,Z5182,Z1367,Z1367⟩,⟨Z2241,(R Z5776 u106 106),Z2241,Z2241⟩,⟨(R u121 Z2930 121),Z6764,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z758,Z4306,Z7576,Z758⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5310,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2429,Z5854,Z2429,Z2429⟩,⟨(R u128 Z3091 128),Z6917,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3491,Z7088,(R u68 Z165 68)⟩,⟨(R u117 Z1059 117),Z4644,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u102 Z1954 102),(R Z5478 u91 91),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2671,Z6214,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z415 65),Z3719,(R Z7238 u94 94),(R u65 Z415 65)⟩,⟨(R u96 Z1222 96),Z5081,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2100 57),(R Z5709 u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2809 53),(R Z6534 u94 94),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z3886,Z7425,(R (R Z648 u78 78) u79 79)⟩,⟨Z1436,(R Z5208 u91 91),Z1436,Z1436⟩,⟨(R Z2289 u106 106),Z5792,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z2947 57),Z6797,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z882,(R Z4354 u91 91),(R Z7644 u94 94),Z882⟩,⟨Z1726,Z5336,Z1726,Z1726⟩,⟨(R u46 Z2456 46),Z5954,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6937,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u128 (R u96 Z3300 96) 128),(R Z6994 u94 94),(R u1 Z17 1)⟩,⟨Z926,Z4524,(R Z7736 u94 94),Z926⟩,⟨Z1803,Z5396,Z1803,Z1803⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6040,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z225,Z3566,(R Z7135 u94 94),Z225⟩,⟨(R Z1123 u94 94),Z4682,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2004,(R Z5502 u91 91),Z2004,Z2004⟩,⟨Z2718,Z6284,Z2718,Z2718⟩⟩,⟨⟨(R u15 Z499 15),Z3776,Z7295,(R u15 Z499 15)⟩,⟨Z1300,Z5139,Z1300,Z1300⟩,⟨Z2191,Z5736,Z2191,Z2191⟩,⟨Z2869,Z6646,Z2869,Z2869⟩⟩,⟨⟨(R u14 Z669 14),(R Z4196 u91 91),Z7469,(R u14 Z669 14)⟩,⟨(R u14 Z1506 14),Z5261,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u46 Z2354 46),Z5821,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u57 Z3002 57),Z6875,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3341,Z7044,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),(R Z4566 u106 106),Z7824,(R u4 Z980 4)⟩,⟨(R u4 Z1836 4),Z5412,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2607,Z6106,Z2607,Z2607⟩⟩,⟨⟨(R Z329 u79 79),Z3595,Z7177,(R Z329 u79 79)⟩,⟨Z1156,Z4708,Z1156,Z1156⟩,⟨Z2028,(R Z5548 u106 106),Z2028,Z2028⟩,⟨(R u117 Z2743 117),Z6338,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3829,Z7334,(R u4 Z561 4)⟩,⟨Z1338,Z5166,Z1338,Z1338⟩,⟨Z2226,(R Z5764 u106 106),Z2226,Z2226⟩,⟨(R u128 Z2905 128),Z6739,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4254 u91 91),Z7513,(R u15 Z718 15)⟩,⟨(R u15 Z1569 15),Z5291,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u15 Z2411 15),Z5841,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3072,Z6902,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3422,Z7071,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1016 68),Z4596,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1885 53),(R Z5461 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2656,Z6172,Z2656,Z2656⟩⟩,⟨⟨(R u68 Z365 68),Z3652,Z7196,(R u68 Z365 68)⟩,⟨Z1186,Z4732,Z1186,Z1186⟩,⟨(R u102 Z2068 102),Z5569,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u117 Z2781 117),Z6442,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u15 (R u14 Z600 14) 15),Z3873,Z7389,(R u15 (R u14 Z600 14) 15)⟩,⟨Z1398,Z5190,Z1398,Z1398⟩,⟨Z2248,(R Z5780 u106 106),Z2248,Z2248⟩,⟨(R u121 Z2934 121),Z6776,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u96 Z804 96),Z4311,Z7583,(R u96 Z804 96)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5317 u91 91) u106 106),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2435,Z5859,Z2435,Z2435⟩,⟨(R u128 Z3095 128),(R Z6922 u94 94),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3500,Z7095,(R u68 Z169 68)⟩,⟨(R u117 Z1067 117),Z4658,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u102 Z1966 102),(R Z5482 u91 91),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2679,Z6236,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z424 65),Z3725,Z7245,(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),Z5086,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),(R Z5715 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2819 53),(R Z6546 u94 94),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4130 u91 91),(R Z7434 u94 94),(R u14 Z653 14)⟩,⟨Z1447,(R Z5219 u91 91),Z1447,Z1447⟩,⟨Z2293,Z5796,Z2293,Z2293⟩,⟨(R u57 Z2951 57),Z6818,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z890,(R Z4366 u91 91),(R Z7649 u94 94),Z890⟩,⟨(R Z1738 u38 38),(R Z5373 u106 106),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2463,Z5970,Z2463,Z2463⟩,⟨Z3211,Z6943,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 (R u96 Z3305 96) 128),Z7004,(R u65 Z22 65)⟩,⟨Z940,Z4540,(R Z7754 u94 94),Z940⟩,⟨Z1814,Z5400,Z1814,Z1814⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6050,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u102 Z264 102),Z3574,Z7142,(R u102 Z264 102)⟩,⟨(R Z1127 u94 94),Z4690,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2011,(R Z5507 u91 91),Z2011,Z2011⟩,⟨(R u53 Z2728 53),Z6302,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z3786,Z7299,(R (R Z540 u79 79) u91 91)⟩,⟨Z1311,(R Z5150 u106 106),Z1311,Z1311⟩,⟨Z2207,Z5750,Z2207,Z2207⟩,⟨(R Z2883 u64 64),Z6678,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u15 Z706 15),Z4218,Z7476,(R u15 Z706 15)⟩,⟨(R u14 Z1510 14),(R Z5270 u106 106),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u46 (R u14 Z2361 14) 46),Z5826,(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,⟨(R u57 Z3012 57),Z6887,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3355,Z7053,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z987 4),(R Z4578 u106 106),Z7840,(R u4 Z987 4)⟩,⟨(R u68 Z1848 68),Z5417,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2611,Z6118,Z2611,Z2611⟩⟩,⟨⟨Z334,Z3620,Z7181,Z334⟩,⟨Z1163,Z4718,Z1163,Z1163⟩,⟨Z2036,Z5552,Z2036,Z2036⟩,⟨(R u117 Z2748 117),Z6358,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3837,Z7350,(R u68 Z574 68)⟩,⟨Z1344,Z5172,Z1344,Z1344⟩,⟨Z2233,(R Z5768 u106 106),Z2233,Z2233⟩,⟨(R u57 Z2918 57),Z6748,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z722 15),Z4282,(R Z7526 u94 94),(R u15 Z722 15)⟩,⟨(R u15 Z1573 15),Z5296,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2415,Z5845,Z2415,Z2415⟩,⟨(R Z3078 u64 64),(R Z6907 u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3430,Z7076,(R u4 Z155 4)⟩,⟨(R u53 Z1036 53),Z4614,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R (R Z5467 u91 91) u106 106),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z2662,Z6182,Z2662,Z2662⟩⟩,⟨⟨(R u68 Z372 68),Z3690,Z7204,(R u68 Z372 68)⟩,⟨(R Z1207 u32 32),(R Z5063 u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2073,Z5576,Z2073,Z2073⟩,⟨(R u117 (R u102 Z2785 102) 117),Z6458,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u14 Z605 14),Z3877,(R Z7413 u94 94),(R u14 Z605 14)⟩,⟨Z1410,Z5194,Z1410,Z1410⟩,⟨Z2264,(R Z5784 u106 106),Z2264,Z2264⟩,⟨(R u121 Z2938 121),(R Z6783 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4332 u91 91) u106 106),Z7599,(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),(R Z5323 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2444,Z5864,Z2444,Z2444⟩,⟨Z3102,Z6926,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3530,Z7107,(R u68 Z173 68)⟩,⟨Z1087,Z4663,Z1087,Z1087⟩,⟨(R u102 Z1973 102),(R Z5487 u91 91),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2691,Z6250,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z431 65),Z3730,(R Z7254 u94 94),(R u65 Z431 65)⟩,⟨(R u57 Z1253 57),(R Z5094 u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2131 u106 106),Z5719,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 Z2833 117),(R Z6562 u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u14 Z657 14),Z4158,Z7441,(R u14 Z657 14)⟩,⟨Z1471,(R Z5225 u106 106),Z1471,Z1471⟩,⟨(R u46 Z2299 46),Z5800,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u57 Z2955 57),Z6826,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z899,Z4392,Z7657,Z899⟩,⟨(R Z1762 u106 106),(R Z5378 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2472,Z5986,Z2472,Z2472⟩,⟨(R Z3235 u64 64),(R Z6961 u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 (R u96 Z3309 96) 128),Z7022,(R u65 Z27 65)⟩,⟨Z966,Z4552,Z7779,Z966⟩,⟨Z1818,Z5404,Z1818,Z1818⟩,⟨Z2582,Z6066,Z2582,Z2582⟩⟩,⟨⟨(R u15 Z289 15),Z3581,Z7158,(R u15 Z289 15)⟩,⟨Z1134,Z4696,Z1134,Z1134⟩,⟨Z2020,Z5538,Z2020,Z2020⟩,⟨(R u53 Z2735 53),Z6314,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z3799,Z7304,(R (R Z545 u79 79) u91 91)⟩,⟨Z1322,(R Z5155 u106 106),Z1322,Z1322⟩,⟨Z2216,(R Z5755 u106 106),Z2216,Z2216⟩,⟨(R u128 Z2893 128),Z6718,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u15 Z710 15),Z4234,Z7486,(R u15 Z710 15)⟩,⟨(R u14 Z1520 14),(R Z5275 u106 106),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2402,Z5832,Z2402,Z2402⟩,⟨(R u121 Z3026 121),(R Z6891 u94 94),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨Z88,Z3375,Z7059,Z88⟩,⟨(R u68 Z1002 68),(R Z4583 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1857 68),(R Z5424 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2635,Z6134,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z341 4),Z3639,Z7186,(R u4 Z341 4)⟩,⟨Z1176,Z4723,Z1176,Z1176⟩,⟨(R Z2053 u38 38),Z5559,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2753,Z6394,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z583 68),Z3858,(R Z7359 u94 94),(R u68 Z583 68)⟩,⟨Z1358,Z5177,Z1358,Z1358⟩,⟨Z2237,(R Z5772 u106 106),Z2237,Z2237⟩,⟨(R u57 Z2926 57),(R Z6754 u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z728 15),Z4290,Z7544,(R u15 Z728 15)⟩,⟨Z1594,Z5305,Z1594,Z1594⟩,⟨(R u15 Z2419 15),Z5849,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3087,Z6911,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3465,Z7083,(R u68 Z161 68)⟩,⟨(R u53 Z1043 53),Z4622,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1913 117),(R (R Z5472 u91 91) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2667,Z6202,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z379 68),Z3708,(R Z7228 u94 94),(R u68 Z379 68)⟩,⟨(R u96 Z1213 96),Z5074,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 Z2086 57),Z5584,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 (R u102 Z2789 102) 117),Z6501,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨Z644,Z3882,Z7420,Z644⟩,⟨(R Z1420 u32 32),Z5204,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2273,(R Z5788 u106 106),Z2273,Z2273⟩,⟨(R u121 Z2943 121),Z6790,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4342 u91 91),Z7635,(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),(R Z5330 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2452 u79 79),Z5868,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6933,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3539,(R Z7118 u94 94),(R u65 Z206 65)⟩,⟨Z1098,Z4667,Z1098,Z1098⟩,⟨Z1977,(R Z5492 u91 91),Z1977,Z1977⟩,⟨Z2703,Z6260,Z2703,Z2703⟩⟩,⟨⟨Z464,Z3737,Z7260,Z464⟩,⟨(R u121 Z1271 121),Z5104,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2141 46),Z5723,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u117 Z2843 117),Z6582,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),Z4175,(R Z7448 u94 94),(R u46 (R u14 Z661 14) 46)⟩,⟨Z1487,Z5229,Z1487,Z1487⟩,⟨(R Z2342 u110 110),Z5809,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u121 Z2976 121),(R Z6839 u94 94),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z908,Z4413,(R Z7688 u94 94),Z908⟩,⟨Z1782,Z5383,Z1782,Z1782⟩,⟨(R u128 Z2488 128),Z6002,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨(R u128 Z3247 128),Z6973,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u128 Z3296 128),Z6986,(R u1 Z7 1)⟩,⟨Z916,Z4418,Z7703,Z916⟩,⟨Z1793,Z5391,Z1793,Z1793⟩,⟨(R u128 Z2500 128),Z6034,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u65 Z214 65),Z3550,(R Z7131 u94 94),(R u65 Z214 65)⟩,⟨Z1114,Z4676,Z1114,Z1114⟩,⟨Z2001,(R Z5497 u91 91),Z2001,Z2001⟩,⟨Z2715,Z6273,Z2715,Z2715⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3762,Z7284,(R (R Z491 u78 78) u106 106)⟩,⟨Z1290,Z5113,Z1290,Z1290⟩,⟨(R u46 Z2154 46),Z5731,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u117 Z2848 117),Z6630,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u14 Z666 14),Z4190,Z7458,(R u14 Z666 14)⟩,⟨(R Z1498 u94 94),Z5234,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u46 Z2349 46),Z5816,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨Z2999,Z6851,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3325,Z7040,(R u65 Z32 65)⟩,⟨(R u4 Z973 4),(R Z4562 u106 106),Z7806,(R u4 Z973 4)⟩,⟨(R u4 Z1831 4),Z5409,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2601,Z6092,Z2601,Z2601⟩⟩,⟨⟨Z317,Z3591,Z7170,Z317⟩,⟨Z1153,Z4705,Z1153,Z1153⟩,⟨Z2025,(R Z5545 u106 106),Z2025,Z2025⟩,⟨(R u117 Z2740 117),Z6326,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3826,Z7329,(R u4 Z555 4)⟩,⟨(R Z1335 u94 94),Z5163,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2223,(R Z5761 u106 106),Z2223,Z2223⟩,⟨(R u128 Z2902 128),Z6733,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u15 Z715 15),Z4248,Z7509,(R u15 Z715 15)⟩,⟨Z1566,Z5285,Z1566,Z1566⟩,⟨(R u15 Z2408 15),Z5837,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u121 Z3039 121),Z6898,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3415,Z7068,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4588 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1864 68),(R (R Z5454 u91 91) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2647,Z6158,Z2647,Z2647⟩⟩,⟨⟨(R u4 Z352 4),Z3647,Z7193,(R u4 Z352 4)⟩,⟨Z1181,Z4728,Z1181,Z1181⟩,⟨(R u102 Z2060 102),Z5566,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u53 Z2760 53),Z6418,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3864,Z7368,(R u68 Z592 68)⟩,⟨Z1394,Z5185,Z1394,Z1394⟩,⟨Z2242,(R Z5777 u106 106),Z2242,Z2242⟩,⟨(R u121 Z2931 121),Z6768,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z4308,(R Z7578 u94 94),(R u15 (R u14 Z759 14) 15)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5311,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2430,Z5855,Z2430,Z2430⟩,⟨Z3092,Z6919,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3493,Z7089,(R u68 Z166 68)⟩,⟨(R u117 Z1062 117),Z4648,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u102 Z1957 102),(R Z5479 u91 91),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2674,Z6222,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z418 65),Z3721,Z7239,(R u65 Z418 65)⟩,⟨(R u96 Z1223 96),Z5082,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u57 Z2102 57),(R Z5710 u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2810 53),(R Z6536 u94 94),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z3966,Z7428,(R (R Z649 u78 78) u79 79)⟩,⟨(R u96 Z1438 96),(R (R Z5212 u91 91) u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2290 u106 106),Z5793,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2948 57),Z6801,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z885,(R Z4358 u91 91),(R Z7645 u94 94),Z885⟩,⟨(R Z1734 u38 38),Z5338,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u46 Z2458 46),Z5958,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3158,Z6938,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u128 Z3302 128),(R Z6995 u94 94),(R u1 Z18 1)⟩,⟨Z928,Z4528,(R Z7738 u94 94),Z928⟩,⟨Z1805,Z5397,Z1805,Z1805⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6042,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z228,Z3568,Z7137,Z228⟩,⟨(R Z1124 u94 94),Z4686,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2005,(R Z5504 u91 91),Z2005,Z2005⟩,⟨(R u53 Z2721 53),Z6286,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u15 Z500 15),Z3778,Z7296,(R u15 Z500 15)⟩,⟨Z1302,Z5142,Z1302,Z1302⟩,⟨Z2194,Z5737,Z2194,Z2194⟩,⟨Z2878,Z6654,Z2878,Z2878⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),Z4198,Z7471,(R u46 (R u14 Z670 14) 46)⟩,⟨Z1507,Z5266,Z1507,Z1507⟩,⟨(R u46 (R u14 Z2355 14) 46),Z5822,(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,⟨(R u57 Z3003 57),Z6884,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3351,Z7047,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),(R Z4572 u106 106),Z7825,(R u4 Z982 4)⟩,⟨(R u4 Z1837 4),Z5413,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2608,Z6108,Z2608,Z2608⟩⟩,⟨⟨Z330,Z3596,(R Z7178 u94 94),Z330⟩,⟨Z1158,Z4712,Z1158,Z1158⟩,⟨Z2029,(R Z5549 u106 106),Z2029,Z2029⟩,⟨(R u117 Z2744 117),Z6340,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3830,Z7340,(R u4 Z563 4)⟩,⟨(R Z1339 u94 94),Z5169,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2228,(R Z5765 u106 106),Z2228,Z2228⟩,⟨Z2908,Z6742,Z2908,Z2908⟩⟩,⟨⟨(R u15 Z719 15),Z4258,Z7514,(R u15 Z719 15)⟩,⟨(R u15 Z1570 15),Z5292,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2412,Z5842,Z2412,Z2412⟩,⟨(R Z3073 u64 64),Z6904,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3424,(R Z7072 u94 94),(R u4 Z144 4)⟩,⟨Z1023,Z4606,Z1023,Z1023⟩,⟨(R u53 Z1887 53),(R Z5462 u91 91),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2659,Z6174,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z366 68),Z3684,Z7197,(R u68 Z366 68)⟩,⟨Z1189,Z5057,Z1189,Z1189⟩,⟨(R u102 Z2070 102),Z5570,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u117 (R u102 Z2782 102) 117),Z6450,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u15 (R u14 Z601 14) 15),Z3874,Z7400,(R u15 (R u14 Z601 14) 15)⟩,⟨Z1403,Z5191,Z1403,Z1403⟩,⟨Z2253,(R Z5781 u106 106),Z2253,Z2253⟩,⟨(R u121 Z2935 121),Z6777,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4314 u91 91),Z7586,(R (R Z806 u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5319 u91 91),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2438,Z5860,Z2438,Z2438⟩,⟨(R u128 Z3096 128),Z6923,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3505,Z7096,(R u68 Z170 68)⟩,⟨(R u117 Z1069 117),Z4660,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u102 Z1969 102),(R Z5483 u91 91),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2680,Z6238,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z427 65),Z3726,(R Z7248 u94 94),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),Z5087,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),(R Z5716 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2820 53),(R Z6550 u94 94),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u14 Z654 14),Z4134,Z7435,(R u14 Z654 14)⟩,⟨Z1450,(R Z5220 u91 91),Z1450,Z1450⟩,⟨(R Z2294 u106 106),Z5797,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z2952 57),(R Z6819 u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z891,(R Z4368 u91 91),(R Z7650 u94 94),Z891⟩,⟨Z1741,(R Z5374 u106 106),Z1741,Z1741⟩,⟨(R u46 Z2465 46),Z5974,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨(R Z3232 u64 64),Z6944,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 (R u96 Z3306 96) 128),Z7006,(R u65 Z24 65)⟩,⟨Z941,Z4544,(R Z7756 u94 94),Z941⟩,⟨Z1815,Z5401,Z1815,Z1815⟩,⟨Z2560,Z6054,Z2560,Z2560⟩⟩,⟨⟨(R u102 Z270 102),Z3575,Z7143,(R u102 Z270 102)⟩,⟨(R Z1128 u94 94),Z4691,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2012,(R Z5508 u91 91),Z2012,Z2012⟩,⟨(R u53 Z2729 53),Z6306,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z541 u79 79),Z3787,Z7300,(R Z541 u79 79)⟩,⟨Z1312,(R Z5151 u106 106),Z1312,Z1312⟩,⟨Z2212,Z5752,Z2212,Z2212⟩,⟨(R Z2884 u64 64),Z6682,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u15 Z707 15),Z4226,Z7477,(R u15 Z707 15)⟩,⟨(R u14 Z1517 14),(R Z5271 u106 106),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u46 (R u14 Z2364 14) 46),Z5829,(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,⟨(R u57 Z3013 57),Z6888,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3357,Z7056,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z989 4),(R Z4580 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1851 68),(R (R Z5421 u91 91) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2613,Z6122,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z335 4),Z3632,Z7182,(R u4 Z335 4)⟩,⟨Z1167,Z4720,Z1167,Z1167⟩,⟨Z2038,Z5555,Z2038,Z2038⟩,⟨(R u117 Z2750 117),(R Z6362 u94 94),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3840,(R Z7353 u94 94),(R u68 Z577 68)⟩,⟨Z1346,Z5174,Z1346,Z1346⟩,⟨Z2234,(R Z5769 u106 106),Z2234,Z2234⟩,⟨(R u57 Z2920 57),Z6749,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u15 Z723 15),Z4285,(R Z7528 u94 94),(R u15 Z723 15)⟩,⟨(R u96 Z1581 96),Z5297,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u15 Z2416 15),Z5846,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R u128 Z3083 128),Z6908,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3460,Z7077,(R u4 Z157 4)⟩,⟨(R u53 Z1038 53),Z4615,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 (R u102 Z1907 102) 117),(R (R Z5469 u91 91) u106 106),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨Z2663,(R Z6193 u94 94),Z2663,Z2663⟩⟩,⟨⟨(R u68 Z373 68),Z3691,(R Z7205 u94 94),(R u68 Z373 68)⟩,⟨(R Z1208 u32 32),Z5066,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2076,Z5579,Z2076,Z2076⟩,⟨(R u117 Z2786 117),Z6462,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u14 Z609 14),Z3879,Z7414,(R u14 Z609 14)⟩,⟨(R Z1415 u32 32),(R Z5198 u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2266,(R Z5785 u106 106),Z2266,Z2266⟩,⟨(R u121 Z2940 121),Z6784,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4334 u91 91),Z7602,(R u65 Z845 65)⟩,⟨(R u1 Z1668 1),(R Z5325 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2449 u79 79),Z5865,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6927,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3531,(R Z7108 u94 94),(R u68 Z174 68)⟩,⟨Z1088,Z4664,Z1088,Z1088⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5488 u91 91),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2693,(R Z6254 u94 94),Z2693,Z2693⟩⟩,⟨⟨Z436,Z3732,(R Z7255 u94 94),Z436⟩,⟨(R u57 Z1254 57),(R Z5096 u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u46 Z2137 46),Z5720,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u117 Z2834 117),Z6570,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u14 Z658 14),Z4162,Z7442,(R u14 Z658 14)⟩,⟨Z1472,Z5226,Z1472,Z1472⟩,⟨Z2321,Z5801,Z2321,Z2321⟩,⟨(R u57 Z2956 57),Z6827,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z901,Z4398,Z7662,Z901⟩,⟨Z1765,(R Z5379 u106 106),Z1765,Z1765⟩,⟨(R Z2479 u64 64),(R Z5990 u94 94),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3237,Z6964,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u128 (R u96 Z3310 96) 128),Z7024,(R u65 Z28 65)⟩,⟨(R Z967 u91 91),(R Z4556 u106 106),Z7782,(R Z967 u91 91)⟩,⟨(R u4 Z1822 4),Z5405,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2585,Z6074,Z2585,Z2585⟩⟩,⟨⟨(R u15 Z290 15),Z3583,Z7160,(R u15 Z290 15)⟩,⟨Z1135,Z4698,Z1135,Z1135⟩,⟨Z2021,Z5540,Z2021,Z2021⟩,⟨(R u53 Z2736 53),Z6316,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z546,Z3801,Z7305,Z546⟩,⟨Z1328,(R Z5156 u106 106),Z1328,Z1328⟩,⟨Z2219,(R Z5756 u106 106),Z2219,Z2219⟩,⟨(R u128 Z2894 128),(R Z6721 u94 94),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u15 Z711 15),Z4238,Z7501,(R u15 Z711 15)⟩,⟨(R Z1522 u32 32),(R Z5276 u106 106),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨Z2403,Z5833,Z2403,Z2403⟩,⟨(R u121 Z3027 121),Z6892,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3382,Z7061,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4584 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1859 68),(R Z5425 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2639,Z6138,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z345 4),Z3641,Z7189,(R u4 Z345 4)⟩,⟨Z1177,Z4724,Z1177,Z1177⟩,⟨(R Z2056 u38 38),Z5562,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u53 Z2754 53),Z6402,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3859,(R Z7360 u94 94),(R u68 Z586 68)⟩,⟨Z1363,Z5179,Z1363,Z1363⟩,⟨Z2238,(R Z5773 u106 106),Z2238,Z2238⟩,⟨(R u57 Z2927 57),Z6755,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z729 15),Z4294,Z7567,(R u15 Z729 15)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5306,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u15 Z2420 15),Z5850,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3088,Z6912,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3467,(R Z7085 u94 94),(R u68 Z162 68)⟩,⟨(R u117 Z1053 117),Z4624,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1914 117),(R Z5473 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2668,Z6206,Z2668,Z2668⟩⟩,⟨⟨Z387,Z3710,Z7229,Z387⟩,⟨(R u96 Z1216 96),Z5077,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 Z2089 57),Z5585,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2806,Z6502,Z2806,Z2806⟩⟩,⟨⟨Z645,Z3883,Z7421,Z645⟩,⟨(R u96 Z1431 96),Z5205,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2275,Z5789,Z2275,Z2275⟩,⟨(R u121 Z2944 121),Z6791,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z859,(R Z4344 u91 91),Z7637,Z859⟩,⟨(R u65 Z1700 65),Z5331,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2453 u79 79),Z5869,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6934,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3540,Z7119,(R u65 Z207 65)⟩,⟨Z1099,Z4668,Z1099,Z1099⟩,⟨Z1982,(R Z5493 u91 91),Z1982,Z1982⟩,⟨Z2706,Z6262,Z2706,Z2706⟩⟩,⟨⟨Z469,Z3739,Z7262,Z469⟩,⟨(R u121 Z1279 121),(R Z5105 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2145,Z5724,Z2145,Z2145⟩,⟨(R u117 Z2844 117),Z6590,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),Z4178,(R Z7450 u94 94),(R u46 (R u14 Z662 14) 46)⟩,⟨Z1490,Z5230,Z1490,Z1490⟩,⟨(R Z2344 u110 110),Z5811,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u121 Z2977 121),(R Z6842 u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z911,Z4414,(R Z7695 u94 94),Z911⟩,⟨Z1787,Z5386,Z1787,Z1787⟩,⟨Z2489,Z6006,Z2489,Z2489⟩,⟨Z3263,Z6976,Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u128 (R u96 Z3297 96) 128),Z6989,(R u1 Z10 1)⟩,⟨Z917,(R Z4516 u106 106),Z7712,Z917⟩,⟨Z1797,Z5394,Z1797,Z1797⟩,⟨(R Z2502 u110 110),Z6036,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u65 Z218 65),Z3563,(R Z7132 u94 94),(R u65 Z218 65)⟩,⟨Z1118,Z4678,Z1118,Z1118⟩,⟨Z2002,(R Z5498 u91 91),Z2002,Z2002⟩,⟨Z2716,Z6274,Z2716,Z2716⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3763,Z7290,(R (R Z492 u78 78) u106 106)⟩,⟨Z1291,Z5114,Z1291,Z1291⟩,⟨Z2160,Z5734,Z2160,Z2160⟩,⟨Z2857,Z6634,Z2857,Z2857⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),(R Z4193 u91 91),Z7459,(R u46 (R u14 Z667 14) 46)⟩,⟨Z1499,Z5259,Z1499,Z1499⟩,⟨(R u46 Z2351 46),Z5819,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u57 Z3000 57),Z6853,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3331,Z7042,(R u65 Z33 65)⟩,⟨(R u4 Z976 4),(R Z4563 u106 106),Z7810,(R u4 Z976 4)⟩,⟨(R u4 Z1833 4),Z5410,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2602,Z6094,Z2602,Z2602⟩⟩,⟨⟨Z323,Z3593,Z7173,Z323⟩,⟨Z1154,Z4706,Z1154,Z1154⟩,⟨Z2026,(R Z5546 u106 106),Z2026,Z2026⟩,⟨(R u117 Z2741 117),Z6328,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3827,Z7332,(R u4 Z557 4)⟩,⟨(R Z1336 u94 94),Z5164,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2224,(R Z5762 u106 106),Z2224,Z2224⟩,⟨(R u128 Z2903 128),Z6737,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u15 Z716 15),Z4250,Z7510,(R u15 Z716 15)⟩,⟨(R u15 Z1567 15),Z5289,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2409,Z5839,Z2409,Z2409⟩,⟨(R Z3050 u91 91),Z6899,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3417,Z7069,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1013 68),Z4592,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1871,(R Z5456 u91 91),Z1871,Z1871⟩,⟨Z2648,Z6162,Z2648,Z2648⟩⟩,⟨⟨(R u4 Z353 4),Z3649,Z7194,(R u4 Z353 4)⟩,⟨Z1182,Z4729,Z1182,Z1182⟩,⟨Z2062,Z5567,Z2062,Z2062⟩,⟨(R u53 Z2762 53),Z6426,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z595,Z3866,Z7380,Z595⟩,⟨Z1396,Z5186,Z1396,Z1396⟩,⟨Z2243,(R Z5778 u106 106),Z2243,Z2243⟩,⟨(R u121 Z2932 121),(R Z6769 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z4309,Z7579,(R u15 (R u14 Z760 14) 15)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5312,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2432,Z5856,Z2432,Z2432⟩,⟨Z3093,Z6920,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3495,Z7090,(R u68 Z167 68)⟩,⟨(R u117 Z1064 117),Z4652,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u102 Z1962 102),(R Z5480 u91 91),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2675,Z6226,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z421 65),Z3722,Z7242,(R u65 Z421 65)⟩,⟨Z1231,Z5084,Z1231,Z1231⟩,⟨Z2105,(R Z5711 u106 106),Z2105,Z2105⟩,⟨(R u53 Z2817 53),(R Z6538 u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z650 u78 78),Z4122,Z7429,(R Z650 u78 78)⟩,⟨(R u96 Z1439 96),(R Z5214 u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2291 u106 106),Z5794,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z2949 57),Z6803,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z887,(R Z4362 u91 91),(R Z7646 u94 94),Z887⟩,⟨(R Z1735 u38 38),Z5339,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2459,Z5962,Z2459,Z2459⟩,⟨(R Z3180 u64 64),Z6940,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 (R u96 Z3303 96) 128),(R Z6998 u94 94),(R u65 Z20 65)⟩,⟨Z935,Z4532,(R Z7739 u94 94),Z935⟩,⟨Z1808,Z5398,Z1808,Z1808⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6044,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z251 u38 38),Z3570,Z7139,(R Z251 u38 38)⟩,⟨Z1125,Z4688,Z1125,Z1125⟩,⟨Z2008,(R Z5505 u91 91),Z2008,Z2008⟩,⟨(R u53 Z2725 53),Z6294,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u15 Z512 15),Z3780,(R Z7297 u94 94),(R u15 Z512 15)⟩,⟨Z1305,Z5146,Z1305,Z1305⟩,⟨Z2196,Z5748,Z2196,Z2196⟩,⟨(R Z2880 u64 64),Z6662,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),(R Z4214 u106 106),Z7472,(R u46 (R u14 Z671 14) 46)⟩,⟨(R u14 Z1508 14),Z5267,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u46 (R u14 Z2358 14) 46),Z5823,(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,⟨(R u57 Z3010 57),Z6885,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3352,Z7048,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z984 4),(R Z4574 u106 106),Z7834,(R u4 Z984 4)⟩,⟨(R u4 Z1838 4),Z5415,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2609,Z6110,Z2609,Z2609⟩⟩,⟨⟨(R Z332 u79 79),Z3599,Z7179,(R Z332 u79 79)⟩,⟨Z1160,Z4714,Z1160,Z1160⟩,⟨Z2030,(R Z5550 u106 106),Z2030,Z2030⟩,⟨(R u117 Z2745 117),Z6342,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3833,(R Z7343 u94 94),(R u4 Z564 4)⟩,⟨(R Z1340 u94 94),Z5170,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2230,(R Z5766 u106 106),Z2230,Z2230⟩,⟨(R u57 Z2914 57),Z6745,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4274 u106 106),Z7520,(R u15 Z720 15)⟩,⟨Z1571,Z5294,Z1571,Z1571⟩,⟨Z2413,Z5843,Z2413,Z2413⟩,⟨(R Z3074 u64 64),Z6905,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3425,Z7073,(R u4 Z153 4)⟩,⟨(R u53 Z1027 53),Z4608,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R (R Z5465 u91 91) u106 106),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨Z2660,Z6176,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z367 68),Z3686,Z7199,(R u68 Z367 68)⟩,⟨Z1192,(R Z5058 u91 91),Z1192,Z1192⟩,⟨(R u102 Z2071 102),Z5571,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u117 Z2783 117),(R Z6454 u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z3875,(R Z7401 u94 94),(R u15 (R u14 Z602 14) 15)⟩,⟨Z1404,Z5192,Z1404,Z1404⟩,⟨Z2254,(R Z5782 u106 106),Z2254,Z2254⟩,⟨(R u121 Z2936 121),Z6781,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4328 u91 91),(R Z7588 u94 94),(R u1 Z814 1)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5320 u91 91),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2439,Z5861,Z2439,Z2439⟩,⟨(R u128 Z3097 128),Z6924,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3527,(R Z7097 u94 94),(R u68 Z171 68)⟩,⟨Z1070,Z4661,Z1070,Z1070⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5485 u91 91),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2681,Z6242,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z428 65),Z3727,(R Z7251 u94 94),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R Z5088 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),Z5717,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2821 53),(R Z6558 u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4150 u106 106),Z7438,(R u14 Z655 14)⟩,⟨Z1469,(R Z5221 u91 91),Z1469,Z1469⟩,⟨Z2295,Z5798,Z2295,Z2295⟩,⟨(R u57 Z2953 57),Z6820,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z895,(R Z4382 u106 106),Z7654,Z895⟩,⟨(R u102 Z1744 102),(R Z5375 u106 106),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u46 Z2467 46),Z5978,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨(R Z3233 u64 64),(R Z6949 u94 94),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3307 128),Z7007,(R u65 Z25 65)⟩,⟨Z942,Z4546,(R Z7760 u94 94),Z942⟩,⟨Z1816,Z5402,Z1816,Z1816⟩,⟨Z2576,Z6058,Z2576,Z2576⟩⟩,⟨⟨(R Z275 u78 78),Z3577,Z7149,(R Z275 u78 78)⟩,⟨Z1129,Z4692,Z1129,Z1129⟩,⟨Z2014,(R Z5532 u106 106),Z2014,Z2014⟩,⟨(R u53 Z2731 53),(R Z6310 u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z543 u91 91),Z3789,Z7301,(R Z543 u91 91)⟩,⟨Z1313,(R Z5153 u106 106),Z1313,Z1313⟩,⟨Z2214,(R Z5753 u106 106),Z2214,Z2214⟩,⟨(R Z2885 u64 64),Z6713,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u15 Z708 15),Z4228,Z7480,(R u15 Z708 15)⟩,⟨Z1518,(R Z5273 u106 106),Z1518,Z1518⟩,⟨(R u46 (R u14 Z2367 14) 46),Z5830,(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩,⟨(R u57 Z3014 57),Z6889,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3359,Z7057,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z990 4),(R Z4581 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1853 68),(R Z5422 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2623,Z6126,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z339 4),Z3633,Z7183,(R u4 Z339 4)⟩,⟨Z1172,Z4721,Z1172,Z1172⟩,⟨Z2047,Z5557,Z2047,Z2047⟩,⟨(R u117 Z2751 117),Z6366,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3841,(R Z7356 u94 94),(R u68 Z580 68)⟩,⟨Z1347,Z5175,Z1347,Z1347⟩,⟨Z2235,(R Z5770 u106 106),Z2235,Z2235⟩,⟨(R u57 Z2921 57),Z6752,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z724 15),Z4286,(R Z7529 u94 94),(R u15 Z724 15)⟩,⟨(R u96 Z1583 96),Z5301,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u15 Z2417 15),Z5847,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u128 Z3084 128),Z6909,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3462,Z7079,(R u4 Z158 4)⟩,⟨(R u53 Z1039 53),Z4616,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u117 Z1909 117),(R (R Z5470 u91 91) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2665,(R Z6194 u94 94),Z2665,Z2665⟩⟩,⟨⟨(R u68 Z377 68),Z3696,(R Z7217 u94 94),(R u68 Z377 68)⟩,⟨(R u96 Z1210 96),Z5071,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2081,Z5582,Z2081,Z2081⟩,⟨(R u117 (R u102 Z2787 102) 117),Z6486,(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u15 Z615 15),Z3880,Z7417,(R u15 Z615 15)⟩,⟨Z1418,Z5201,Z1418,Z1418⟩,⟨Z2267,(R Z5786 u106 106),Z2267,Z2267⟩,⟨(R u121 Z2941 121),Z6787,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4336 u91 91),Z7618,(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),(R Z5326 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2450 u79 79),Z5866,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6929,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3534,Z7109,(R u1 Z176 1)⟩,⟨Z1090,Z4665,Z1090,Z1090⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5490 u91 91),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2694,(R Z6256 u94 94),Z2694,Z2694⟩⟩,⟨⟨Z440,Z3733,Z7258,Z440⟩,⟨(R u121 Z1268 121),(R Z5100 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2138,Z5721,Z2138,Z2138⟩,⟨(R u117 Z2835 117),Z6578,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z4166,(R Z7444 u94 94),(R u46 (R u14 Z659 14) 46)⟩,⟨Z1473,Z5227,Z1473,Z1473⟩,⟨Z2334,Z5802,Z2334,Z2334⟩,⟨(R u121 Z2973 121),(R Z6829 u94 94),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z903,Z4406,Z7673,Z903⟩,⟨Z1771,(R Z5380 u106 106),Z1771,Z1771⟩,⟨(R u128 Z2486 128),Z5994,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨(R u128 Z3243 128),Z6968,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u128 Z3311 128),Z7028,(R u65 Z29 65)⟩,⟨(R Z968 u91 91),(R Z4558 u106 106),Z7784,(R Z968 u91 91)⟩,⟨(R u4 Z1825 4),Z5406,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2598,Z6078,Z2598,Z2598⟩⟩,⟨⟨(R u15 Z295 15),Z3585,Z7161,(R u15 Z295 15)⟩,⟨Z1137,Z4700,Z1137,Z1137⟩,⟨Z2022,(R Z5542 u106 106),Z2022,Z2022⟩,⟨(R u117 Z2737 117),Z6318,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3803,(R Z7310 u94 94),(R u4 Z548 4)⟩,⟨Z1329,Z5157,Z1329,Z1329⟩,⟨Z2220,(R Z5757 u106 106),Z2220,Z2220⟩,⟨(R u128 Z2896 128),Z6722,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u15 Z712 15),Z4240,(R Z7502 u94 94),(R u15 Z712 15)⟩,⟨Z1553,Z5278,Z1553,Z1553⟩,⟨Z2404,Z5834,Z2404,Z2404⟩,⟨(R u121 Z3028 121),Z6894,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3385,Z7062,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4585 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1860 68),(R Z5428 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2644,Z6142,Z2644,Z2644⟩⟩,⟨⟨(R u4 Z346 4),Z3642,Z7190,(R u4 Z346 4)⟩,⟨Z1178,Z4725,Z1178,Z1178⟩,⟨(R u102 Z2057 102),Z5563,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u53 Z2755 53),Z6406,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3860,Z7364,(R u68 Z587 68)⟩,⟨Z1364,Z5180,Z1364,Z1364⟩,⟨Z2239,(R Z5774 u106 106),Z2239,Z2239⟩,⟨(R u57 Z2928 57),Z6758,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z730 15),Z4298,(R Z7568 u94 94),(R u15 Z730 15)⟩,⟨(R u96 Z1637 96),Z5308,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u15 Z2421 15),Z5851,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R u128 Z3089 128),Z6914,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3488,Z7086,(R u68 Z163 68)⟩,⟨(R u117 Z1056 117),Z4636,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1917 117),(R Z5475 u91 91),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2669,Z6210,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z389 1),Z3716,Z7232,(R u1 Z389 1)⟩,⟨(R u96 Z1217 96),(R Z5078 u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 Z2095 57),Z5586,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2807 53),Z6510,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z3884,Z7423,(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1432 96),Z5206,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2276,Z5790,Z2276,Z2276⟩,⟨(R u121 Z2945 121),Z6795,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z864,(R Z4346 u91 91),Z7641,Z864⟩,⟨Z1706,Z5332,Z1706,Z1706⟩,⟨Z2454,Z5871,Z2454,Z2454⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6935,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3542,Z7123,(R u65 Z208 65)⟩,⟨Z1100,Z4670,Z1100,Z1100⟩,⟨Z1984,(R Z5494 u91 91),Z1984,Z1984⟩,⟨Z2707,Z6266,Z2707,Z2707⟩⟩,⟨⟨(R Z487 u78 78),Z3741,Z7263,(R Z487 u78 78)⟩,⟨(R u121 Z1280 121),Z5108,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2147 46),Z5725,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u117 Z2845 117),Z6592,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u14 Z663 14),Z4182,(R Z7451 u94 94),(R u14 Z663 14)⟩,⟨(R Z1495 u94 94),Z5231,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2345 u110 110),Z5812,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u121 Z2979 121),(R Z6843 u94 94),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z913,Z4415,Z7697,Z913⟩,⟨Z1788,Z5387,Z1788,Z1788⟩,⟨(R u128 Z2490 128),Z6018,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨(R u128 Z3293 128),Z6979,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R u128 (R u96 Z3299 96) 128),(R Z6992 u94 94),(R u1 Z14 1)⟩,⟨Z922,Z4520,(R Z7735 u94 94),Z922⟩,⟨Z1802,Z5395,Z1802,Z1802⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6038,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),Z3564,(R Z7134 u94 94),(R u65 Z219 65)⟩,⟨Z1121,Z4680,Z1121,Z1121⟩,⟨Z2003,(R Z5500 u91 91),Z2003,Z2003⟩,⟨Z2717,Z6282,Z2717,Z2717⟩⟩,⟨⟨Z493,Z3775,Z7293,Z493⟩,⟨Z1299,(R Z5138 u106 106),Z1299,Z1299⟩,⟨Z2189,Z5735,Z2189,Z2189⟩,⟨Z2859,Z6642,Z2859,Z2859⟩⟩,⟨⟨(R u46 (R u14 Z668 14) 46),(R Z4194 u91 91),Z7468,(R u46 (R u14 Z668 14) 46)⟩,⟨Z1505,Z5260,Z1505,Z1505⟩,⟨(R u46 (R u14 Z2352 14) 46),Z5820,(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,⟨(R u57 Z3001 57),Z6869,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3337,(R Z7043 u94 94),(R u65 Z34 65)⟩,⟨(R u4 Z978 4),(R Z4564 u106 106),Z7820,(R u4 Z978 4)⟩,⟨(R u4 Z1834 4),Z5411,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2606,Z6102,Z2606,Z2606⟩⟩,⟨⟨(R Z328 u79 79),Z3594,Z7176,(R Z328 u79 79)⟩,⟨Z1155,Z4707,Z1155,Z1155⟩,⟨Z2027,(R Z5547 u106 106),Z2027,Z2027⟩,⟨(R u117 Z2742 117),Z6330,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3828,(R Z7333 u94 94),(R u4 Z560 4)⟩,⟨(R Z1337 u94 94),Z5165,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2225,(R Z5763 u106 106),Z2225,Z2225⟩,⟨Z2904,(R Z6738 u94 94),Z2904,Z2904⟩⟩,⟨⟨(R u15 Z717 15),Z4252,(R Z7512 u94 94),(R u15 Z717 15)⟩,⟨Z1568,Z5290,Z1568,Z1568⟩,⟨(R u15 Z2410 15),Z5840,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3052,Z6901,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3420,Z7070,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1015 68),Z4594,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1883 53),(R Z5458 u91 91),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2649,Z6170,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z361 68),Z3651,Z7195,(R u68 Z361 68)⟩,⟨Z1185,Z4730,Z1185,Z1185⟩,⟨(R u102 Z2067 102),Z5568,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u117 Z2780 117),Z6430,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z599,Z3868,Z7383,Z599⟩,⟨Z1397,Z5188,Z1397,Z1397⟩,⟨Z2245,(R Z5779 u106 106),Z2245,Z2245⟩,⟨(R u121 Z2933 121),Z6770,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4310,Z7582,(R u15 (R u14 Z762 14) 15)⟩,⟨(R u96 Z1649 96),(R Z5313 u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2433,Z5858,Z2433,Z2433⟩,⟨Z3094,Z6921,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3498,Z7093,(R u68 Z168 68)⟩,⟨(R u117 Z1065 117),Z4656,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u102 Z1963 102),(R Z5481 u91 91),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2677,Z6234,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z422 65),Z3724,Z7243,(R u65 Z422 65)⟩,⟨Z1235,Z5085,Z1235,Z1235⟩,⟨(R u121 Z2121 121),(R Z5714 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2818 53),(R Z6542 u94 94),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z651 u79 79),Z4126,Z7431,(R Z651 u79 79)⟩,⟨(R Z1444 u91 91),(R Z5215 u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R Z2292 u106 106),Z5795,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z2950 57),Z6809,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z888,(R Z4364 u91 91),(R Z7647 u94 94),Z888⟩,⟨Z1736,Z5371,Z1736,Z1736⟩,⟨Z2461,Z5966,Z2461,Z2461⟩,⟨(R (R Z3209 u94 94) u110 110),Z6941,(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3304 128),Z7003,(R u65 Z21 65)⟩,⟨Z938,Z4538,(R Z7752 u94 94),Z938⟩,⟨Z1813,Z5399,Z1813,Z1813⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6046,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u102 Z258 102),Z3572,Z7140,(R u102 Z258 102)⟩,⟨(R Z1126 u94 94),Z4689,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2010,(R Z5506 u91 91),Z2010,Z2010⟩,⟨(R u53 Z2726 53),Z6298,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z517,Z3784,Z7298,Z517⟩,⟨Z1310,(R Z5149 u106 106),Z1310,Z1310⟩,⟨Z2198,Z5749,Z2198,Z2198⟩,⟨(R Z2881 u64 64),Z6666,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),(R Z4216 u106 106),Z7474,(R u46 (R u14 Z672 14) 46)⟩,⟨Z1509,(R Z5269 u106 106),Z1509,Z1509⟩,⟨(R u46 Z2360 46),Z5825,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u57 Z3011 57),Z6886,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3353,Z7050,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z986 4),(R Z4576 u106 106),Z7835,(R u4 Z986 4)⟩,⟨Z1839,Z5416,Z1839,Z1839⟩,⟨Z2610,Z6114,Z2610,Z2610⟩⟩,⟨⟨(R Z333 u79 79),Z3613,Z7180,(R Z333 u79 79)⟩,⟨Z1161,Z4716,Z1161,Z1161⟩,⟨Z2035,Z5551,Z2035,Z2035⟩,⟨(R u117 Z2747 117),Z6350,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3835,Z7344,(R u4 Z566 4)⟩,⟨Z1343,Z5171,Z1343,Z1343⟩,⟨Z2232,(R Z5767 u106 106),Z2232,Z2232⟩,⟨(R u57 Z2917 57),Z6746,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z721 15),(R Z4276 u106 106),(R Z7522 u94 94),(R u15 Z721 15)⟩,⟨(R u15 Z1572 15),Z5295,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u15 Z2414 15),Z5844,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R Z3075 u64 64),Z6906,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3427,Z7075,(R u4 Z154 4)⟩,⟨(R u53 Z1032 53),Z4613,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R (R Z5466 u91 91) u106 106),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2661,Z6178,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z371 68),Z3689,Z7200,(R u68 Z371 68)⟩,⟨(R Z1203 u32 32),Z5059,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u102 Z2072 102),Z5575,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u117 Z2784 117),(R Z6456 u94 94),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z3876,Z7412,(R u15 (R u14 Z603 14) 15)⟩,⟨Z1409,(R Z5193 u91 91),Z1409,Z1409⟩,⟨Z2258,(R Z5783 u106 106),Z2258,Z2258⟩,⟨(R u121 Z2937 121),Z6782,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4330 u91 91) u106 106),(R Z7594 u94 94),(R u65 Z840 65)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5321 u91 91),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2441,Z5862,Z2441,Z2441⟩,⟨Z3098,Z6925,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3528,Z7098,(R u68 Z172 68)⟩,⟨Z1076,Z4662,Z1076,Z1076⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z5486 u91 91),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2690,Z6246,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z430 65),Z3729,(R Z7252 u94 94),(R u65 Z430 65)⟩,⟨(R u57 Z1250 57),(R (R Z5092 u91 91) u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2128 121),Z5718,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2822 53),(R Z6560 u94 94),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R Z4152 u106 106),Z7439,(R u46 (R u14 Z656 14) 46)⟩,⟨Z1470,Z5224,Z1470,Z1470⟩,⟨(R u46 Z2297 46),Z5799,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R u57 Z2954 57),Z6824,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z897,Z4390,Z7655,Z897⟩,⟨(R u102 Z1750 102),(R Z5376 u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u46 Z2469 46),Z5982,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨(R Z3234 u64 64),Z6959,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 (R u96 Z3308 96) 128),Z7019,(R u65 Z26 65)⟩,⟨(R Z964 u91 91),Z4548,(R Z7766 u94 94),(R Z964 u91 91)⟩,⟨Z1817,Z5403,Z1817,Z1817⟩,⟨Z2581,(R Z6062 u94 94),Z2581,Z2581⟩⟩,⟨⟨Z281,Z3579,Z7155,Z281⟩,⟨Z1132,Z4694,Z1132,Z1132⟩,⟨Z2018,Z5534,Z2018,Z2018⟩,⟨(R u53 Z2732 53),(R Z6312 u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z3794,Z7302,(R (R Z544 u79 79) u91 91)⟩,⟨Z1316,(R Z5154 u106 106),Z1316,Z1316⟩,⟨Z2215,(R Z5754 u106 106),Z2215,Z2215⟩,⟨(R u128 Z2890 128),Z6716,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u15 Z709 15),Z4230,Z7481,(R u15 Z709 15)⟩,⟨(R u14 Z1519 14),(R Z5274 u106 106),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2401,Z5831,Z2401,Z2401⟩,⟨(R u57 Z3015 57),Z6890,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3373,(R Z7058 u94 94),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z999 68),(R Z4582 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1854 68),(R Z5423 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2634,(R Z6130 u94 94),Z2634,Z2634⟩⟩,⟨⟨(R u4 Z340 4),Z3637,Z7185,(R u4 Z340 4)⟩,⟨Z1174,Z4722,Z1174,Z1174⟩,⟨(R Z2052 u38 38),Z5558,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u117 Z2752 117),Z6378,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3854,(R Z7357 u94 94),(R u68 Z581 68)⟩,⟨Z1349,Z5176,Z1349,Z1349⟩,⟨Z2236,(R Z5771 u106 106),Z2236,Z2236⟩,⟨(R u57 Z2922 57),Z6753,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z725 15),Z4287,Z7534,(R u15 Z725 15)⟩,⟨(R u96 Z1588 96),Z5302,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2418,Z5848,Z2418,Z2418⟩,⟨(R u128 Z3085 128),Z6910,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3463,Z7080,(R u68 Z160 68)⟩,⟨(R u53 Z1041 53),Z4620,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1911 117),(R (R Z5471 u91 91) u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2666,Z6200,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z378 68),Z3697,Z7221,(R u68 Z378 68)⟩,⟨Z1212,Z5072,Z1212,Z1212⟩,⟨Z2083,Z5583,Z2083,Z2083⟩,⟨(R u117 Z2788 117),(R Z6494 u94 94),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z619,Z3881,Z7418,Z619⟩,⟨(R Z1419 u32 32),Z5202,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2268,(R Z5787 u106 106),Z2268,Z2268⟩,⟨(R u121 Z2942 121),Z6788,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4338 u91 91),(R Z7633 u94 94),(R u65 Z851 65)⟩,⟨(R u65 Z1694 65),Z5329,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2451 u79 79),Z5867,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6930,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3536,Z7115,(R u65 Z202 65)⟩,⟨Z1093,Z4666,Z1093,Z1093⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5491 u91 91),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2696,Z6258,Z2696,Z2696⟩⟩,⟨⟨(R u14 Z459 14),Z3735,Z7259,(R u14 Z459 14)⟩,⟨(R u121 Z1270 121),(R Z5101 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2140,Z5722,Z2140,Z2140⟩,⟨(R u117 Z2836 117),Z6581,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u14 Z660 14),Z4174,(R Z7447 u94 94),(R u14 Z660 14)⟩,⟨Z1485,Z5228,Z1485,Z1485⟩,⟨Z2336,Z5805,Z2336,Z2336⟩,⟨(R u121 Z2974 121),Z6831,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z905,Z4410,Z7675,Z905⟩,⟨Z1776,(R Z5381 u106 106),Z1776,Z1776⟩,⟨Z2487,Z5998,Z2487,Z2487⟩,⟨(R u128 Z3245 128),(R Z6972 u94 94),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3317,Z7034,(R u65 Z30 65)⟩,⟨(R Z969 u91 91),(R Z4560 u106 106),Z7788,(R Z969 u91 91)⟩,⟨(R u4 Z1827 4),Z5407,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2599,Z6082,Z2599,Z2599⟩⟩,⟨⟨(R u15 Z301 15),Z3586,Z7164,(R u15 Z301 15)⟩,⟨Z1146,Z4702,Z1146,Z1146⟩,⟨Z2023,(R Z5543 u106 106),Z2023,Z2023⟩,⟨(R u117 Z2738 117),Z6322,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3806,(R Z7322 u94 94),(R u4 Z551 4)⟩,⟨Z1330,Z5158,Z1330,Z1330⟩,⟨Z2221,(R Z5758 u106 106),Z2221,Z2221⟩,⟨(R u128 Z2899 128),Z6726,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u15 Z713 15),Z4242,Z7503,(R u15 Z713 15)⟩,⟨Z1564,Z5283,Z1564,Z1564⟩,⟨(R u15 Z2405 15),Z5835,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u121 Z3036 121),Z6895,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3412,Z7065,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4586 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1862 68),(R Z5429 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2645,Z6146,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z347 4),Z3644,Z7191,(R u4 Z347 4)⟩,⟨Z1179,Z4726,Z1179,Z1179⟩,⟨(R u102 Z2058 102),Z5564,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u53 Z2757 53),(R Z6410 u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3861,Z7365,(R u68 Z589 68)⟩,⟨Z1366,Z5181,Z1366,Z1366⟩,⟨Z2240,(R Z5775 u106 106),Z2240,Z2240⟩,⟨(R u57 Z2929 57),Z6761,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z731 15),Z4302,Z7575,(R u15 Z731 15)⟩,⟨(R u96 Z1638 96),Z5309,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2428,Z5852,Z2428,Z2428⟩,⟨(R u128 Z3090 128),Z6915,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3489,Z7087,(R u68 Z164 68)⟩,⟨(R u117 Z1058 117),Z4642,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u102 Z1951 102),(R Z5476 u91 91),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2670,Z6213,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z395 1),Z3718,Z7235,(R u1 Z395 1)⟩,⟨(R u96 Z1219 96),Z5080,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u57 Z2097 57),(R Z5708 u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u53 Z2808 53),Z6526,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z3885,(R Z7424 u94 94),(R (R Z647 u78 78) u79 79)⟩,⟨(R u96 Z1433 96),Z5207,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2278,Z5791,Z2278,Z2278⟩,⟨Z2946,(R Z6796 u94 94),Z2946,Z2946⟩⟩,⟨⟨Z879,(R Z4350 u91 91),(R Z7643 u94 94),Z879⟩,⟨Z1712,Z5333,Z1712,Z1712⟩,⟨(R u46 Z2455 46),Z5872,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6936 u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3546,Z7126,(R u65 Z212 65)⟩,⟨Z1105,Z4672,Z1105,Z1105⟩,⟨Z1986,(R Z5495 u91 91),Z1986,Z1986⟩,⟨Z2713,Z6270,Z2713,Z2713⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3756,Z7275,(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1282 u91 91),Z5111,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u46 Z2149 46),Z5729,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u117 Z2846 117),Z6594,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u14 Z664 14),Z4184,Z7455,(R u14 Z664 14)⟩,⟨(R Z1496 u94 94),Z5232,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2346 u110 110),Z5813,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u121 Z2981 121),(R Z6845 u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z914,Z4416,Z7699,Z914⟩,⟨Z1789,Z5388,Z1789,Z1789⟩,⟨(R u128 Z2497 128),Z6022,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z6982 u94 94),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38866 ok38866)
