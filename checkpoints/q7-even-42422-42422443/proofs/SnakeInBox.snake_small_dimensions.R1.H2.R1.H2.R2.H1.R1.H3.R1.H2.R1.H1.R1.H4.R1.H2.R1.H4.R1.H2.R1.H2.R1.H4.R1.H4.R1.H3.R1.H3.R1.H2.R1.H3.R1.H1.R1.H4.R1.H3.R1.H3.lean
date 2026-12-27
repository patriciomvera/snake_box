import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s33094 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359083) (lf 140748628738080) (lf 90117)) (node (lf 15637815465) (lf 1144046255808168048) (lf 15637815465) (lf 15637815465)) (node (lf 7583965201) (lf 9372026953419035902006) (lf 7583965201) (lf 7583965201)) (node (lf 1974385) (lf 936838889090973732) (lf 1974385) (lf 1974385))) (node (node (lf 1812045835) (lf 8926461996) (lf 1153025969352065062) (lf 1812045835)) (node (lf 3959840787) (lf 117655797940268) (lf 3959840787) (lf 3959840787)) (node (lf 991321) (lf 112158508515404) (lf 991321) (lf 991321)) (node (lf 8121147495) (lf 140752723673156) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 1026920777309929479) (lf 8117504250012521594950) (lf 1220629)) (node (lf 1564847) (lf 9371909855430677545006) (lf 1564847) (lf 1564847)) (node (lf 5973352481) (lf 9372026978707803340900) (lf 5973352481) (lf 5973352481)) (node (lf 3293449) (lf 1153022669072302092) (lf 3293449) (lf 3293449))) (node (node (lf 14966841487) (lf 8926462030) (lf 14966841487) (lf 14966841487)) (node (lf 14564270279) (lf 1144034160575987764) (lf 14564270279) (lf 14564270279)) (node (lf 132506789388457) (lf 936830092997951508) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359035) (lf 6789194534027151147028) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204363) (lf 3506547) (lf 140750642249760) (lf 1204363)) (node (lf 26941189349391) (lf 95665565057068) (lf 26941189349391) (lf 26941189349391)) (node (lf 14698602707) (lf 8053702714) (lf 14698602707) (lf 14698602707)) (node (lf 141303419314353) (lf 1022418282294476848) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 81000834017446539126980612) (lf 963865986829303854) (lf 1153029268558086192) (lf 81000834017446539126980612)) (node (lf 65425170178103) (lf 126452159529004) (lf 65425170178103) (lf 65425170178103)) (node (lf 104576584825608357357961242) (lf 125352379449422) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66527500640313) (lf 1044959922079203408) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1253401) (lf 5234966533) (lf 8560280156475442823248) (lf 1253401)) (node (lf 17248493745) (lf 1080959576402952238) (lf 17248493745) (lf 17248493745)) (node (lf 57731139018789) (lf 1022395190134030348) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277077) (lf 1153006176531857422) (lf 3277077) (lf 3277077))) (node (node (lf 1351717) (lf 1080981567239487574) (lf 1351717) (lf 1351717)) (node (lf 13758980235) (lf 100060793094198) (lf 13758980235) (lf 13758980235)) (node (lf 811051) (lf 1022424877619511318) (lf 811051) (lf 811051)) (node (lf 3260743) (lf 1153040261795479572) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1105927) (lf 3506557) (lf 140752387293216) (lf 1105927)) (node (lf 131403519221903) (lf 981884780365135916) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544308436063285182484) (lf 1144039658134208570) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 811091) (lf 140754334122032) (lf 811091) (lf 811091))) (node (node (lf 2214731791) (lf 3892740103) (lf 7969930289725995352120) (lf 2214731791)) (node (lf 9076626847213796245654) (lf 819750793585803310) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 68725718605901) (lf 9371927891819419615318) (lf 68725718605901) (lf 68725718605901)) (node (lf 1711436586065690716) (lf 1130531064717836382) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 14564139161) (lf 8321974277) (lf 14564139161) (lf 14564139161)) (node (lf 8412634141899923931268) (lf 5234966580) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214755541699262988326) (lf 1022435872064864268) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3277089) (lf 8117423154432903200782) (lf 3277089) (lf 3277089))) (node (node (lf 88859811120685952419553286) (lf 119855828107354) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121510062301381) (lf 963870381587415094) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941613) (lf 124805575901216) (lf 1941613) (lf 1941613)) (node (lf 3424597) (lf 1153025968278323222) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1253511) (lf 95666571690028) (lf 8191291207615796346916) (lf 1253511)) (node (lf 62125695672337) (lf 963882476215304236) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441649815) (lf 1144026463994495052) (lf 119311441649815) (lf 119311441649815)) (node (lf 1728691) (lf 1022424880303865918) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 8926494772) (lf 8560226103384309628990) (lf 1204243)) (node (lf 34638576115739) (lf 8043699246124900122670) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825364451407) (lf 1026940569861783642) (lf 69825364451407) (lf 69825364451407)) (node (lf 9445881521099197104318) (lf 1153003977374351372) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14832328845) (lf 1144026463994478597) (lf 14832328845) (lf 14832328845)) (node (lf 8486466154191170060422) (lf 126450682937396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755017) (lf 936826794463068174) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178801) (lf 1153049057485979662) (lf 3178801) (lf 3178801))) (node (node (lf 3825541159) (lf 1144039658134208519) (lf 3825541159) (lf 3825541159)) (node (lf 52232104501263) (lf 8486484158687564480566) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523751535) (lf 124809065988128) (lf 8523751535) (lf 8523751535)) (node (lf 3408225) (lf 1153035864151556122) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 155659) (lf 3285391) (lf 990888681219162144) (lf 155659)) (node (lf 3959791659) (lf 139646903238776) (lf 3959791659) (lf 3959791659)) (node (lf 131955422757064) (lf 112155421147194) (lf 131955422757064) (lf 131955422757064)) (node (lf 13577312605488510795824) (lf 1044959919126413348) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2885804043) (lf 139647037456428) (lf 8191291208715307974694) (lf 2885804043)) (node (lf 31339638579237) (lf 1035947767908483116) (lf 31339638579237) (lf 31339638579237)) (node (lf 8120901657) (lf 1026938369496236110) (lf 8120901657) (lf 8120901657)) (node (lf 8523800663) (lf 1130525565549002822) (lf 8523800663) (lf 8523800663))) (node (node (lf 83572884127876) (lf 1080963975187660854) (lf 8191327255104513048646) (lf 83572884127876)) (node (lf 140200551833775) (lf 981880384600621102) (lf 140200551833775) (lf 140200551833775)) (node (lf 1585318751787155488) (lf 1080990362460094566) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3244301) (lf 8560172032700990390284) (lf 3244301) (lf 3244301))) (node (node (lf 122058542629006) (lf 8926494798) (lf 122058542629006) (lf 122058542629006)) (node (lf 15638012101) (lf 1144039658134208564) (lf 15638012101) (lf 15638012101)) (node (lf 1049465172316979368) (lf 1022438071625023508) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3506491) (lf 7674674278363839266836) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597587) (lf 3408249) (lf 990906273405468704) (lf 1597587)) (node (lf 61027123601455) (lf 3892740140) (lf 61027123601455) (lf 61027123601455)) (node (lf 14698569875) (lf 1026938369496236090) (lf 14698569875) (lf 14698569875)) (node (lf 9445818464107210014896) (lf 1022431476434206768) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 918813498284261508) (lf 1035923580867362862) (lf 8191291214212866113584) (lf 918813498284261508)) (node (lf 93696104730989123407855654) (lf 1144046255204073516) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610379350171) (lf 126452159529038) (lf 122610379350171) (lf 122610379350171)) (node (lf 113643491687329514818043960) (lf 1022438076188426328) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5972893719) (lf 117656670355514) (lf 8191345279398627213400) (lf 5972893719)) (node (lf 13356277955) (lf 1144009971320455214) (lf 13356277955) (lf 13356277955)) (node (lf 134705812644037) (lf 124803965255692) (lf 134705812644037) (lf 134705812644037)) (node (lf 3211543) (lf 1153011674090078222) (lf 3211543) (lf 3211543))) (node (node (lf 88253503491431971867082756) (lf 117656066375685) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388921869) (lf 1080963973643714614) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941731) (lf 1022438071759241238) (lf 1941731) (lf 1941731)) (node (lf 3391821) (lf 7674539171474529533974) (lf 3391821) (lf 3391821)))) (node (node (node (lf 581639) (lf 3408255) (lf 7674638258362913259556) (lf 581639)) (node (lf 7010555477762724118670) (lf 100063611633708) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232775720983) (lf 1144040757645852730) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023669) (lf 936849884207251512) (lf 2023669) (lf 2023669))) (node (node (lf 3288473613) (lf 8926117940) (lf 8117540271112959230008) (lf 3288473613)) (node (lf 31339772813337) (lf 819750798014988334) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389369933) (lf 9371972927815693402198) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544902529086) (lf 639588115048153100) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1270046982567772170) (lf 139646432919557) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1630279) (lf 8053538868) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 1044959917515800588) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162407) (lf 8191237152325639897102) (lf 3162407) (lf 3162407))) (node (node (lf 100617059360931) (lf 1144034161046044762) (lf 100617059360931) (lf 100617059360931)) (node (lf 130306155323533) (lf 1080963973643878454) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194605) (lf 124806381305888) (lf 7584194605) (lf 7584194605)) (node (lf 3408215) (lf 8560226081394077073430) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1253509) (lf 8926117932) (lf 1153049058962374692) (lf 1253509)) (node (lf 11216124826914660876304) (lf 112158239719468) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8191327264458147414166) (lf 963882478765523020) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121131109) (lf 1130517868430622782) (lf 8121131109) (lf 8121131109))) (node (node (lf 5570207763) (lf 139646432870407) (lf 1153040264614051902) (lf 5570207763)) (node (lf 11585104749883086422042) (lf 981880382318821422) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17114587355) (lf 1035947769116541018) (lf 17114587355) (lf 17114587355)) (node (lf 3162371) (lf 828739301008474124) (lf 3162371) (lf 3162371))) (node (node (lf 1810581) (lf 117653516173319) (lf 1810581) (lf 1810581)) (node (lf 4899528773) (lf 139646433083444) (lf 4899528773) (lf 4899528773)) (node (lf 62129454227497) (lf 1130522263255973902) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309873) (lf 7674539170375017906196) (lf 3309873) (lf 3309873))) (node (node (lf 7046766629) (lf 126452763656294) (lf 7046766629) (lf 7046766629)) (node (lf 100949364644899552838074382) (lf 9371927874227233570870) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449927759) (lf 138003608223776) (lf 7449927759) (lf 7449927759)) (node (lf 3514795) (lf 1153042461221421082) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 972878680487821344) (lf 1138821)) (node (lf 11745452171) (lf 139646903238780) (lf 11745452171) (lf 11745452171)) (node (lf 131955422724240) (lf 1080976068271767610) (lf 131955422724240) (lf 131955422724240)) (node (lf 132507192074417) (lf 1022424878693253158) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10403029131) (lf 819750798753185838) (lf 1153040263003439142) (lf 10403029131)) (node (lf 64324987297813) (lf 1144034160575987756) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311374549144) (lf 117656066375758) (lf 119311374549144) (lf 119311374549144)) (node (lf 7986667575) (lf 1022435876628267088) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546404981246148614) (lf 100064484622390) (lf 1153042464174211142) (lf 84023517546404981246148614)) (node (lf 1564849) (lf 1026916380605972526) (lf 1564849) (lf 1564849)) (node (lf 843875) (lf 1144040757646000230) (lf 843875) (lf 843875)) (node (lf 3211535) (lf 8560262104693537964044) (lf 3211535) (lf 3211535))) (node (node (lf 1335331) (lf 139646903238734) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 1144040757645852724) (lf 1663051) (lf 1663051)) (node (lf 893027) (lf 140752723279892) (lf 893027) (lf 893027)) (node (lf 3350935) (lf 8117423157731438084116) (lf 3350935) (lf 3350935)))) (node (node (node (lf 106501) (lf 3506553) (lf 990910671452045344) (lf 106501)) (node (lf 91277957880799342247591950) (lf 131948911951916) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5570600981) (lf 117656066375738) (lf 5570600981) (lf 5570600981)) (node (lf 9445818463007429755056) (lf 1130522265537675312) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 9961593089371192508422) (lf 95666572296238) (lf 1153040263674527792) (lf 9961593089371192508422)) (node (lf 105015777091751) (lf 819750793317351470) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224362949183415074970) (lf 1144046255204073550) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1040507) (lf 1044959922616074328) (lf 1040507) (lf 1040507))) (node (node (lf 3825475609) (lf 125353251864634) (lf 1153043564893814872) (lf 3825475609)) (node (lf 1613893) (lf 963870381587218484) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229092) (lf 1022413881831981068) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326231) (lf 7969741115451901263886) (lf 3326231) (lf 3326231))) (node (node (lf 1026913085091496068) (lf 1144031962022789206) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 51132458639373) (lf 918834384776822838) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958115) (lf 137999044313114) (lf 1958115) (lf 1958115)) (node (lf 3440975) (lf 140747554947094) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1630343) (lf 3539327) (lf 8560118002699601379364) (lf 1630343)) (node (lf 8781505959233624260750) (lf 5234966572) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151174) (lf 8322482234) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056439) (lf 1022435875017654328) (lf 2056439) (lf 2056439))) (node (node (lf 5436219409) (lf 119855827861556) (lf 1153043562746331192) (lf 5436219409)) (node (lf 66524279119913) (lf 981880382318657582) (lf 66524279119913) (lf 66524279119913)) (node (lf 6376087639) (lf 9371981935014948159574) (lf 6376087639) (lf 6376087639)) (node (lf 141304358953199) (lf 5682263784414951669772) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1794203) (lf 112159112151116) (lf 1794203) (lf 1794203)) (node (lf 98530627489893313900199942) (lf 963882476215304244) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076843046387410583718) (lf 1022399588314824718) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375405) (lf 8117504219226196017166) (lf 3375405) (lf 3375405))) (node (node (lf 6715398561535624495238) (lf 1035953267681312868) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8707800064226900869260) (lf 8043744286519220420662) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389501005) (lf 124807320944672) (lf 8389501005) (lf 8389501005)) (node (lf 3359067) (lf 1153049058022850582) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1384593) (lf 125353251864620) (lf 1153018272770555942) (lf 1384593)) (node (lf 16174686377) (lf 119852807864364) (lf 16174686377) (lf 16174686377)) (node (lf 9076798001593970114710) (lf 9371927886321861476428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1024117) (lf 1044959920871243838) (lf 1024117) (lf 1024117))) (node (node (lf 10134659219) (lf 918834388467810358) (lf 7674737355146901635140) (lf 10134659219)) (node (lf 69823216705591) (lf 95665565319214) (lf 69823216705591) (lf 69823216705591)) (node (lf 6376104017) (lf 1080983765658763354) (lf 6376104017) (lf 6376104017)) (node (lf 3416479) (lf 7674584201973245181964) (lf 3416479) (lf 3416479))) (node (node (lf 12819062935) (lf 125353251864654) (lf 12819062935) (lf 12819062935)) (node (lf 5436416069) (lf 1080981565829988404) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642281) (lf 124804502126612) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473717) (lf 936830091722489876) (lf 3473717) (lf 3473717))) (node (node (lf 11342766245) (lf 1144040758115811430) (lf 11342766245) (lf 11342766245)) (node (lf 62127843434573) (lf 1026920778920919094) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449731119) (lf 17181728800) (lf 7449731119) (lf 7449731119)) (node (lf 3457381) (lf 972867685371379744) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1138823) (lf 3359091) (lf 936853181466918944) (lf 1138823)) (node (lf 11068532859376786292748) (lf 819750793317302316) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 745555) (lf 117653516173370) (lf 745555) (lf 745555)) (node (lf 132507057856689) (lf 1022435873809694758) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7453250302387237781643) (lf 918829990421299246) (lf 8560118009296671146032) (lf 7453250302387237781643)) (node (lf 1499191) (lf 125352647884844) (lf 1499191) (lf 1499191)) (node (lf 52233044189211) (lf 1080983764853276750) (lf 52233044189211) (lf 52233044189211)) (node (lf 16577781975) (lf 1130524466708447312) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159251) (lf 1144014369836744758) (lf 8191327260602071187536) (lf 12282159251)) (node (lf 17248542897) (lf 1035923579860729902) (lf 17248542897) (lf 17248542897)) (node (lf 1892579) (lf 1144046255204171888) (lf 1892579) (lf 1892579)) (node (lf 3326223) (lf 1153049057351761932) (lf 3326223) (lf 3326223))) (node (node (lf 12013838499) (lf 981902375571374166) (lf 12013838499) (lf 12013838499)) (node (lf 6107521091) (lf 8322482228) (lf 6107521091) (lf 6107521091)) (node (lf 909411) (lf 1022407285433204758) (lf 909411) (lf 909411)) (node (lf 3293509) (lf 8191291198819703324692) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1155205) (lf 3391869) (lf 999920069864292384) (lf 1155205)) (node (lf 97318524510351) (lf 100059450884140) (lf 97318524510351) (lf 97318524510351)) (node (lf 6241689621) (lf 119854821228602) (lf 6241689621) (lf 6241689621)) (node (lf 958515) (lf 1044959919931719728) (lf 958515) (lf 958515))) (node (node (lf 11745222795) (lf 1144009971319816199) (lf 8117423177522647384120) (lf 11745222795)) (node (lf 135801968320663) (lf 1035923578652360750) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241869901) (lf 8486484176279750525014) (lf 6241869901) (lf 6241869901)) (node (lf 2056411) (lf 1130525567025397852) (lf 2056411) (lf 2056411))) (node (node (lf 12416393367) (lf 131950321729594) (lf 1153049062854688862) (lf 12416393367)) (node (lf 97926681079912863791333380) (lf 100063611633716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 1022425976460066828) (lf 1892455) (lf 1892455)) (node (lf 3277083) (lf 7969786151448175050766) (lf 3277083) (lf 3277083))) (node (node (lf 56628540203047) (lf 1035947770123173978) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827939107644646129676) (lf 8855355989767643299894) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859787) (lf 1022435873004388378) (lf 1859787) (lf 1859787)) (node (lf 3260753) (lf 8117360108436166410262) (lf 3260753) (lf 3260753)))) (node (node (node (lf 598033) (lf 131950455947269) (lf 7674728330355460833316) (lf 598033)) (node (lf 62125695688749) (lf 131948912001068) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441748119) (lf 981896874993238092) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056419) (lf 1130525564609478712) (lf 2056419) (lf 2056419))) (node (node (lf 11879456909) (lf 8926462004) (lf 1153030369009254462) (lf 11879456909)) (node (lf 11511308765289616048152) (lf 95665833590830) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8523604055) (lf 117656066654294) (lf 8523604055) (lf 8523604055)) (node (lf 141304358756543) (lf 7231790286609372577804) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10403094669) (lf 1035940073407561804) (lf 10403094669) (lf 10403094669)) (node (lf 127008023060679) (lf 112158508154932) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500755045) (lf 1022413881966198798) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522861) (lf 1153040261392826382) (lf 3522861) (lf 3522861))) (node (node (lf 8486322024707295297670) (lf 125353252061284) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 52232238784587) (lf 963870383869182006) (lf 52232238784587) (lf 52232238784587)) (node (lf 16175177933) (lf 114355853721632) (lf 16175177933) (lf 16175177933)) (node (lf 3490139) (lf 1153018271965249562) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1646761) (lf 131948911886341) (lf 7305766428382346068006) (lf 1646761)) (node (lf 3691421747) (lf 139646433083436) (lf 3691421747) (lf 3691421747)) (node (lf 5973401673) (lf 9371981929517390020684) (lf 5973401673) (lf 5973401673)) (node (lf 958517) (lf 1022435875822960708) (lf 958517) (lf 958517))) (node (node (lf 10403111059) (lf 981884783251111990) (lf 8191327254005001420868) (lf 10403111059)) (node (lf 1432213954964668462) (lf 8412679163596036030510) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 6376005665) (lf 1144034160576266330) (lf 6376005665) (lf 6376005665)) (node (lf 3178761) (lf 7674638245168773726220) (lf 3178761) (lf 3178761))) (node (node (lf 14966841499) (lf 131948912164869) (lf 14966841499) (lf 14966841499)) (node (lf 7047094345) (lf 1035947767908483124) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404901) (lf 1022413882368851988) (lf 132506789404901) (lf 132506789404901)) (node (lf 3178809) (lf 140747420729364) (lf 3178809) (lf 3178809))) (node (node (lf 11879653541) (lf 131950321827952) (lf 11879653541) (lf 11879653541)) (node (lf 5436448841) (lf 1035927978175676470) (lf 5436448841) (lf 5436448841)) (node (lf 17114718439) (lf 1022418281489170468) (lf 17114718439) (lf 17114718439)) (node (lf 3457383) (lf 891803990382395424) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 155653) (lf 3391851) (lf 828759092217905184) (lf 155653)) (node (lf 15637881001) (lf 8926494840) (lf 15637881001) (lf 15637881001)) (node (lf 101553901283135817486237712) (lf 100063880609846) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129454063665) (lf 1022431475628900388) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2885787659) (lf 9060679724) (lf 7969885243834116915238) (lf 2885787659)) (node (lf 12282388643) (lf 117656066375724) (lf 12282388643) (lf 12282388643)) (node (lf 729113) (lf 1144026463994839116) (lf 729113) (lf 729113)) (node (lf 8121147479) (lf 1022431477910601798) (lf 8121147479) (lf 8121147479))) (node (node (lf 3556941843) (lf 1035927978779656246) (lf 8560226107782356140102) (lf 3556941843)) (node (lf 17114325167) (lf 8486484154289517969454) (lf 17114325167) (lf 17114325167)) (node (lf 1585318752055656528) (lf 125352648048740) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3326217) (lf 7674701295563557027852) (lf 3326217) (lf 3326217))) (node (node (lf 104463940632718) (lf 8053702663) (lf 104463940632718) (lf 104463940632718)) (node (lf 15638012103) (lf 1035953265466703924) (lf 15638012103) (lf 15638012103)) (node (lf 1080992019110461640) (lf 1022431474555158548) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3391803) (lf 7674638249566820237332) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335435) (lf 3539315) (lf 936857579513495584) (lf 1335435)) (node (lf 34637904994343) (lf 95665833492524) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430134467) (lf 8322138170) (lf 14430134467) (lf 14430134467)) (node (lf 132506789224625) (lf 1022421580829409328) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9887797121270329483268) (lf 981880385204600878) (lf 1153030368069730352) (lf 9887797121270329483268)) (node (lf 31339772698647) (lf 1144040757645852716) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825608357357895706) (lf 1144039658134208590) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872496543863466164312) (lf 140752723771472) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1677910037) (lf 8926117946) (lf 1153042464845299792) (lf 1677910037)) (node (lf 140750240546992) (lf 9372026949020989390894) (lf 140750240546992) (lf 140750240546992)) (node (lf 107598678076773038304280644) (lf 1022398488668962828) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293461) (lf 792711602964267022) (lf 3293461) (lf 3293461))) (node (node (lf 29140078338083) (lf 1080981567373705302) (lf 29140078338083) (lf 29140078338083)) (node (lf 14698504387) (lf 981884780365168694) (lf 14698504387) (lf 14698504387)) (node (lf 614443) (lf 1022425977131155478) (lf 614443) (lf 614443)) (node (lf 3293511) (lf 1153042460818767892) (lf 3293511) (lf 3293511)))) (node (node (node (lf 122887) (lf 3539325) (lf 140753058463776) (lf 122887)) (node (lf 96218744414351) (lf 1026920777309929516) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308438262308438036) (lf 1080990361923141690) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 811059) (lf 1022421581366280248) (lf 811059) (lf 811059))) (node (node (lf 3288473615) (lf 112155286732805) (lf 8117504242315940200504) (lf 3288473615)) (node (lf 9076653869361651826838) (lf 819750794927980590) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761933) (lf 8486529212276024311894) (lf 761933) (lf 761933)) (node (lf 14020088513050675347548) (lf 140752723886174) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1269787) (lf 8926494778) (lf 1269787) (lf 1269787)) (node (lf 1026930679425286276) (lf 117653516009524) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563297027211302) (lf 1022438071088152588) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195173) (lf 1153025967741452302) (lf 3195173) (lf 3195173))) (node (node (lf 100617059377319) (lf 119855693922394) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912724033677) (lf 981884780365332534) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194661) (lf 137999715434528) (lf 7584194661) (lf 7584194661)) (node (lf 3473749) (lf 1153029266813255702) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1384583) (lf 100064484048940) (lf 8191327236412815376420) (lf 1384583)) (node (lf 11215841098488869093392) (lf 981896874993221676) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804250415255) (lf 8486466156383682871372) (lf 135804250415255) (lf 135804250415255)) (node (lf 9224480056518695862450) (lf 1022425979815510078) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1543675923) (lf 8321925127) (lf 1153035866567475262) (lf 1543675923)) (node (lf 11585104751532957909034) (lf 918829989548884014) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364418639) (lf 1026940570130219098) (lf 69825364418639) (lf 69825364418639)) (node (lf 9408965512754617893054) (lf 7674539165976971395084) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1810587) (lf 1144026464464650316) (lf 1810587) (lf 1810587)) (node (lf 1035945575462789254) (lf 131948912164916) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66527500754985) (lf 1022431474152505358) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211569) (lf 675621310113693716) (lf 3211569) (lf 3211569))) (node (node (lf 7046766631) (lf 1144039658738401380) (lf 7046766631) (lf 7046766631)) (node (lf 100949364644900102929465414) (lf 8855419040162426601526) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584211023) (lf 138003205521440) (lf 7584211023) (lf 7584211023)) (node (lf 3440993) (lf 8191327230915257237530) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 548875) (lf 3375473) (lf 999895880608120864) (lf 548875)) (node (lf 3959808043) (lf 139646433427463) (lf 3959808043) (lf 3959808043)) (node (lf 114912656949392) (lf 963882476215304250) (lf 114912656949392) (lf 114912656949392)) (node (lf 13577312605488242360368) (lf 140752723410980) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 2885902347) (lf 95666437521454) (lf 8560226090190170095654) (lf 2885902347)) (node (lf 31339638579221) (lf 1080983764853276716) (lf 31339638579221) (lf 31339638579221)) (node (lf 14564376776) (lf 1035945568885194830) (lf 14564376776) (lf 14564376776)) (node (lf 8523800631) (lf 1044959921408114758) (lf 8523800631) (lf 8523800631))) (node (node (lf 1237015) (lf 100064484589622) (lf 8560262136579375169606) (lf 1237015)) (node (lf 17114325175) (lf 9371927869829187059758) (lf 17114325175) (lf 17114325175)) (node (lf 1585317652275527712) (lf 1080990362728530022) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3293453) (lf 7969930265536739541004) (lf 3293453) (lf 3293453))) (node (node (lf 122058542596238) (lf 8322138119) (lf 122058542596238) (lf 122058542596238)) (node (lf 14564335817) (lf 1080990361923141684) (lf 14564335817) (lf 14564335817)) (node (lf 1080992019110232232) (lf 1022439171136667668) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3522875) (lf 7969822183543728963604) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597603) (lf 3424633) (lf 999913472794427424) (lf 1597603)) (node (lf 34637770743823) (lf 117653515960364) (lf 34637770743823) (lf 34637770743823)) (node (lf 5973368901) (lf 1035945568885194810) (lf 5973368901) (lf 5973368901)) (node (lf 8892402629997261095088) (lf 936845487771353136) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1171471) (lf 1080959577006932014) (lf 1153035865627951152) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 8322482220) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 1144040757645852750) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872496543862660726840) (lf 999917871176597592) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 2214797333) (lf 117656804573242) (lf 8560280160873489334360) (lf 2214797333)) (node (lf 13624713411) (lf 100059450884148) (lf 13624713411) (lf 13624713411)) (node (lf 128108474179749) (lf 137998104789004) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227927) (lf 7010510423617259749390) (lf 3227927) (lf 3227927))) (node (node (lf 88255274414891845003001860) (lf 117656670666838) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 42336231399437) (lf 100063611666486) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056429) (lf 1130525562327777302) (lf 2056429) (lf 2056429)) (node (lf 3457357) (lf 1153006177068728342) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1171591) (lf 3441023) (lf 8560081973902582349860) (lf 1171591)) (node (lf 8781505959783715651750) (lf 100063880069164) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106488855) (lf 131949449314362) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007267) (lf 1022431476971077688) (lf 2007267) (lf 2007267))) (node (node (lf 5435957261) (lf 9060335668) (lf 8191327247407931654200) (lf 5435957261)) (node (lf 66524279136309) (lf 9371765740242601426990) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832853197) (lf 8855473100950141190230) (lf 14832853197) (lf 14832853197)) (node (lf 14093884496544902398014) (lf 6493893502061884063756) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1270064574753816586) (lf 139646903238714) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 56630151028807) (lf 8321974324) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870068535266394310) (lf 140746884407308) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211559) (lf 1153029266276384782) (lf 3211559) (lf 3211559))) (node (node (lf 127005338427555) (lf 1144034160575987719) (lf 127005338427555) (lf 127005338427555)) (node (lf 121509793800333) (lf 100063611830326) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389501029) (lf 138000520839200) (lf 8389501029) (lf 8389501029)) (node (lf 3424599) (lf 1153035863883120662) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1384581) (lf 9060335660) (lf 6789194543922755797030) (lf 1384581)) (node (lf 11879702697) (lf 112158508154924) (lf 11879702697) (lf 11879702697)) (node (lf 9076798002144061571222) (lf 9371909871923351961676) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 991349) (lf 972881979761164350) (lf 991349) (lf 991349))) (node (node (lf 1812127763) (lf 100064484081718) (lf 1153042463637340222) (lf 1812127763)) (node (lf 94905178124557991190806554) (lf 1026916379263615022) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17114587351) (lf 1035947769384976474) (lf 17114587351) (lf 17114587351)) (node (lf 3195139) (lf 936825693675978764) (lf 3195139) (lf 3195139))) (node (node (lf 1810573) (lf 117656804573262) (lf 1810573) (lf 1810573)) (node (lf 5436416071) (lf 981902372551442484) (lf 5436416071) (lf 5436416071)) (node (lf 66527500738633) (lf 1044959917650018318) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375413) (lf 1153006176934510612) (lf 3375413) (lf 3375413))) (node (node (lf 3825606697) (lf 126452897874022) (lf 3825606697) (lf 3825606697)) (node (lf 1712209) (lf 8486529194683838267446) (lf 1712209) (lf 1712209)) (node (lf 7449927727) (lf 127558583386144) (lf 7449927727) (lf 7449927727)) (node (lf 3375461) (lf 1153049058291286042) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 999900278654697504) (lf 1204357)) (node (lf 26941055131661) (lf 139646433460231) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080978823225868432) (lf 112158239719482) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 141303419363537) (lf 1022425978204897318) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10403045515) (lf 95666437570606) (lf 1153042462026727462) (lf 10403045515)) (node (lf 11363716797751741530148) (lf 1035953265466703916) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 119311374549144) (lf 1144031961552699470) (lf 119311374549144) (lf 119311374549144)) (node (lf 17114783975) (lf 1130522267685158992) (lf 17114783975) (lf 17114783975))) (node (node (lf 10256777044238889312262) (lf 100063880069127) (lf 1153043563685855302) (lf 10256777044238889312262)) (node (lf 2105535) (lf 1026916380874407982) (lf 2105535) (lf 2105535)) (node (lf 811075) (lf 1144040757646032998) (lf 811075) (lf 811075)) (node (lf 3244303) (lf 1153040261258608652) (lf 3244303) (lf 3244303))) (node (node (lf 2617548835) (lf 139646433083399) (lf 2617548835) (lf 2617548835)) (node (lf 5302231115) (lf 131949449314356) (lf 5302231115) (lf 5302231115)) (node (lf 1007725) (lf 1022401787874983958) (lf 1007725) (lf 1007725)) (node (lf 3547567) (lf 1153025968144105492) (lf 3547567) (lf 3547567)))) (node (node (node (lf 172037) (lf 3187075) (lf 999917870841004064) (lf 172037)) (node (lf 91277957943850287122169870) (lf 8053489708) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6241853509) (lf 1144031961552699450) (lf 6241853509) (lf 6241853509)) (node (lf 974965) (lf 1022438073504071728) (lf 974965) (lf 974965))) (node (node (lf 81605370723237347941498886) (lf 95666438111278) (lf 1153042462697816112) (lf 81605370723237347941498886)) (node (lf 105015777091735) (lf 95661404356654) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224371956382669815962) (lf 8322482254) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007707) (lf 140751984681048) (lf 1007707) (lf 1007707))) (node (node (lf 5972959257) (lf 126450682773509) (lf 1153049062452035672) (lf 5972959257)) (node (lf 5167980613) (lf 981884780365135924) (lf 5167980613) (lf 5167980613)) (node (lf 8707908163813707907236) (lf 1022418279878557708) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3162395) (lf 8117315068041846112270) (lf 3162395) (lf 3162395))) (node (node (lf 125355399856260) (lf 1144031961552699399) (lf 125355399856260) (lf 125355399856260)) (node (lf 100344827939109294114947140) (lf 7896125297933001785398) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056431) (lf 1022424877887946778) (lf 2056431) (lf 2056431)) (node (lf 3457359) (lf 7305658333195195957270) (lf 3457359) (lf 3457359)))) (node (node (node (lf 139271) (lf 95666437472263) (lf 1153022670682914852) (lf 139271)) (node (lf 1450033) (lf 119852807700524) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 139646433427514) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023651) (lf 1130522266074546232) (lf 2023651) (lf 2023651))) (node (node (lf 9731956877) (lf 125353251864628) (lf 1153029269497610302) (lf 9731956877)) (node (lf 66524279119897) (lf 1035923578652409902) (lf 66524279119897) (lf 66524279119897)) (node (lf 6376087631) (lf 1080981566367072342) (lf 6376087631) (lf 6376087631)) (node (lf 141304358953183) (lf 666609712812425228) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 14698111115) (lf 963882479369502796) (lf 14698111115) (lf 14698111115)) (node (lf 98531217785703672605851654) (lf 981896874993221684) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 124804099473422) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391789) (lf 8560226076996030562318) (lf 3391789) (lf 3391789))) (node (node (lf 8486285992611741450374) (lf 1080989263820882020) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8707854109071898132620) (lf 8412679167994082541622) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389500973) (lf 124807723647008) (lf 8389500973) (lf 8389500973)) (node (lf 3391835) (lf 140747823382554) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1646737) (lf 126452763508780) (lf 7674674288259443916838) (lf 1646737)) (node (lf 16174686353) (lf 125351037091884) (lf 16174686353) (lf 16174686353)) (node (lf 1777753) (lf 1026932873548824652) (lf 1777753) (lf 1777753)) (node (lf 8389566517) (lf 140752723623998) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403094675) (lf 100064484245558) (lf 8191246189211708604484) (lf 10403094675)) (node (lf 69823216705583) (lf 95665833754670) (lf 69823216705583) (lf 69823216705583)) (node (lf 6376103969) (lf 9372026973210245202010) (lf 6376103969) (lf 6376103969)) (node (lf 3514795) (lf 7674593209172499939340) (lf 3514795) (lf 3514795))) (node (node (lf 14966546583) (lf 125353386082382) (lf 14966546583) (lf 14966546583)) (node (lf 5973286981) (lf 117655797940276) (lf 5973286981) (lf 5973286981)) (node (lf 108807456308923179341512744) (lf 137998641659924) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408183) (lf 972858889278324756) (lf 3408183) (lf 3408183))) (node (node (lf 11879653543) (lf 1144040758250029158) (lf 11879653543) (lf 11879653543)) (node (lf 5436465225) (lf 9371972910223507357750) (lf 5436465225) (lf 5436465225)) (node (lf 16175194343) (lf 17181925408) (lf 16175194343) (lf 16175194343)) (node (lf 3359079) (lf 999889283538255904) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1204359) (lf 3391859) (lf 972881979022753824) (lf 1204359)) (node (lf 11068532857727317475340) (lf 95661404307500) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 679955) (lf 119852807864378) (lf 679955) (lf 679955)) (node (lf 141303419347153) (lf 1022438072832983078) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1155085) (lf 95666437734446) (lf 1153022671488221232) (lf 1155085)) (node (lf 31339772796951) (lf 1144039658134208556) (lf 31339772796951) (lf 31339772796951)) (node (lf 51133398278171) (lf 119854821228622) (lf 51133398278171) (lf 51133398278171)) (node (lf 16577781943) (lf 999913473130086480) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642899) (lf 1144014369366392839) (lf 8560262142076933308496) (lf 14429642899)) (node (lf 1515697) (lf 1035923580129165358) (lf 1515697) (lf 1515697)) (node (lf 1859779) (lf 139646433460344) (lf 1859779) (lf 1859779)) (node (lf 3178773) (lf 8191020979543525720078) (lf 3178773) (lf 3178773))) (node (node (lf 11476983971) (lf 1026938371710943318) (lf 11476983971) (lf 11476983971)) (node (lf 6107521035) (lf 139646433427508) (lf 6107521035) (lf 6107521035)) (node (lf 909387) (lf 1022408384944848918) (lf 909387) (lf 909387)) (node (lf 3342661) (lf 1153035863748902932) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1220741) (lf 3416479) (lf 1044956066809085984) (lf 1220741)) (node (lf 105015240155303) (lf 918834384642424876) (lf 105015240155303) (lf 105015240155303)) (node (lf 12544308438262711205956) (lf 119855089664058) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 974947) (lf 140749300326448) (lf 974947) (lf 974947))) (node (node (lf 783705509597364358) (lf 1144009971924451374) (lf 1153025970560024632) (lf 783705509597364358)) (node (lf 7010591510958326464662) (lf 95665565106222) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369947) (lf 8855419057754612645974) (lf 8389369947) (lf 8389369947)) (node (lf 14020088513050675347548) (lf 1044959922884509788) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14563877015) (lf 131950455947322) (lf 14563877015) (lf 14563877015)) (node (lf 125907840311491) (lf 100063880069172) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 1022431474018287628) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178785) (lf 8117360104038119899150) (lf 3178785) (lf 3178785))) (node (node (lf 88858040197222780681601030) (lf 1080983766262743130) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939109294114897932) (lf 918834387595395126) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1859755) (lf 1130522264061280282) (lf 1859755) (lf 1859755)) (node (lf 3342673) (lf 1153018271696814102) (lf 3342673) (lf 3342673)))) (node (node (node (lf 598041) (lf 9060679685) (lf 8117450188125295378468) (lf 598041)) (node (lf 62125695688745) (lf 8053538860) (lf 62125695688745) (lf 62125695688745)) (node (lf 122610110881991) (lf 1035940071326990412) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056403) (lf 1044959920468590648) (lf 2056403) (lf 2056403))) (node (node (lf 14026940557) (lf 8053489671) (lf 7969930293024530235454) (lf 14026940557)) (node (lf 12416639145) (lf 1144009971319914542) (lf 12416639145) (lf 12416639145)) (node (lf 8523604047) (lf 1144031961552978006) (lf 8523604047) (lf 8523604047)) (node (lf 9445881521099734106334) (lf 7674512144379207122956) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1269909) (lf 1080976069681348684) (lf 1269909) (lf 1269909)) (node (lf 127008023044291) (lf 1144026463994478644) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273498697) (lf 1022418280012775438) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408175) (lf 8191345238716696985614) (lf 3408175) (lf 3408175))) (node (node (lf 1384489) (lf 125353386279012) (lf 1384489) (lf 1384489)) (node (lf 52232238784583) (lf 963870384137617462) (lf 52232238784583) (lf 52232238784583)) (node (lf 15906676941) (lf 124808529051680) (lf 15906676941) (lf 15906676941)) (node (lf 3539291) (lf 1153022670011826202) (lf 3539291) (lf 3539291)))) (node (node (node (lf 7379454317793767374980) (lf 131950321729580) (lf 7674701309857208188966) (lf 7379454317793767374980)) (node (lf 3959857203) (lf 981902372551442476) (lf 3959857203) (lf 3959857203)) (node (lf 8120901719) (lf 1080976068808933452) (lf 8120901719) (lf 8120901719)) (node (lf 2007268) (lf 1022438074846249028) (lf 2007268) (lf 2007268))) (node (node (lf 12013723795) (lf 981884783385329718) (lf 8560262135479863541828) (lf 12013723795)) (node (lf 12819292335) (lf 8855401021365870575662) (lf 12819292335) (lf 12819292335)) (node (lf 6241853521) (lf 1035953266674679908) (lf 6241853521) (lf 6241853521)) (node (lf 3211529) (lf 8117360102938608271372) (lf 3211529) (lf 3211529))) (node (node (lf 12819030159) (lf 131950321729614) (lf 12819030159) (lf 12819030159)) (node (lf 7047159881) (lf 1080983764853276724) (lf 7047159881) (lf 7047159881)) (node (lf 128108608659657) (lf 1022418280415428628) (lf 128108608659657) (lf 128108608659657)) (node (lf 3227961) (lf 7231862348601457147924) (lf 3227961) (lf 3227961))) (node (node (lf 12416524453) (lf 131950456045680) (lf 12416524453) (lf 12416524453)) (node (lf 7583965261) (lf 9371981917422762115126) (lf 7583965261) (lf 7583965261)) (node (lf 16040911023) (lf 1022421580024102948) (lf 16040911023) (lf 16040911023)) (node (lf 3539303) (lf 936839987327189024) (lf 3539303) (lf 3539303)))))) (node (node (node (node (node (lf 90119) (lf 3457387) (lf 936845484885409824) (lf 90119)) (node (lf 1400875) (lf 9060712568) (lf 1400875) (lf 1400875)) (node (lf 132505178579145) (lf 1144014369366933558) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510992464) (lf 1022435873675477028) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5033271307) (lf 8926494764) (lf 1153030367398641702) (lf 5033271307)) (node (lf 12282388627) (lf 1144031961552699436) (lf 12282388627) (lf 12282388627)) (node (lf 8120901657) (lf 1144026463994871884) (lf 8120901657) (lf 8120901657)) (node (lf 8121147447) (lf 1022435875957178438) (lf 8121147447) (lf 8121147447))) (node (node (lf 3556974613) (lf 1035927978913873974) (lf 1153035867104346182) (lf 3556974613)) (node (lf 2089151) (lf 8855419035764380090414) (lf 2089151) (lf 2089151)) (node (lf 1585318752055656480) (lf 1144039658134372452) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3178765) (lf 1153025967607234572) (lf 3178765) (lf 3178765))) (node (node (lf 122056126677134) (lf 9060679758) (lf 122056126677134) (lf 122056126677134)) (node (lf 14027399365) (lf 1080989262411497524) (lf 14027399365) (lf 14027399365)) (node (lf 1080992019110461608) (lf 1130517865612050452) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3440955) (lf 8117360107336654782484) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597579) (lf 3252619) (lf 140750776483872) (lf 1597579)) (node (lf 26941189316623) (lf 1144009971319816236) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 139646433083450) (lf 14430134419) (lf 14430134419)) (node (lf 141303419117745) (lf 1022424879364341808) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 13758472331) (lf 981880385338818606) (lf 7969930285327948841008) (lf 13758472331)) (node (lf 34638307680295) (lf 131949449314348) (lf 34638307680295) (lf 34638307680295)) (node (lf 104576584816600607743361050) (lf 1080990361923141710) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 13872496543863466164280) (lf 140754334384208) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214797335) (lf 5234966535) (lf 1153043564356943952) (lf 2214797335)) (node (lf 1597507) (lf 95665834098734) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280612) (lf 1022399588180606988) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326229) (lf 936826793187606542) (lf 3326229) (lf 3326229))) (node (node (lf 29140078370853) (lf 117656670634070) (lf 29140078370853) (lf 29140078370853)) (node (lf 14698504331) (lf 1026920777309962294) (lf 14698504331) (lf 14698504331)) (node (lf 109412288176133264657432618) (lf 1130517865746268182) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3342663) (lf 1153043560330412052) (lf 3342663) (lf 3342663)))) (node (node (node (lf 188423) (lf 3359103) (lf 1153012775078117412) (lf 188423)) (node (lf 105015105872015) (lf 1035927976698888236) (lf 105015105872015) (lf 105015105872015)) (node (lf 12544308438262711091220) (lf 126451891093562) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 679987) (lf 882806688678707256) (lf 679987) (lf 679987))) (node (node (lf 5435957263) (lf 112159112134708) (lf 8191291218610912624696) (lf 5435957263)) (node (lf 9076653868811560468630) (lf 7896026214343152943150) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1024093) (lf 1026938370838528086) (lf 1024093) (lf 1024093)) (node (lf 2089087) (lf 140754334498910) (lf 2089087) (lf 2089087))) (node (node (lf 50031738707987) (lf 8321974279) (lf 50031738707987) (lf 50031738707987)) (node (lf 1026932878448541828) (lf 119852807700532) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108608413863) (lf 1022439170599796748) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260709) (lf 7305793436785970806798) (lf 3260709) (lf 3260709))) (node (node (lf 127005338443943) (lf 119855828140122) (lf 127005338443943) (lf 127005338443943)) (node (lf 130306960662733) (lf 1026920777310126134) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389533805) (lf 124805710135328) (lf 8389533805) (lf 8389533805)) (node (lf 3490133) (lf 7969885235038023893014) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1646727) (lf 8925954092) (lf 1153040262869221412) (lf 1646727)) (node (lf 11216124826914795126800) (lf 1026932871938015276) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122609976533143) (lf 8855401037858544992332) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007157) (lf 936853182742134846) (lf 2007157) (lf 2007157))) (node (node (lf 1812111379) (lf 139646432870405) (lf 8191327250706466537534) (lf 1812111379)) (node (lf 11585104751532957909018) (lf 918829989817319470) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202699612375) (lf 9371972930014716657754) (lf 140202699612375) (lf 140202699612375)) (node (lf 17249067249) (lf 738667307118886924) (lf 17249067249) (lf 17249067249))) (node (node (lf 1220749) (lf 1144026463994478599) (lf 1220749) (lf 1220749)) (node (lf 1035945575395639430) (lf 8053702708) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642341) (lf 1130517865209397262) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244337) (lf 6789077440436839301140) (lf 3244337) (lf 3244337))) (node (node (lf 3288670245) (lf 1080990363332509798) (lf 3288670245) (lf 3288670245)) (node (lf 100949364581849158054887438) (lf 981884782378696758) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584210991) (lf 124809334456352) (lf 7584210991) (lf 7584210991)) (node (lf 3473761) (lf 8560262112390119358490) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 286739) (lf 3408241) (lf 140749299908640) (lf 286739)) (node (lf 3959775243) (lf 139647037456504) (lf 3959775243) (lf 3959775243)) (node (lf 1080978823225868432) (lf 981896874993221690) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 13577312604388730732592) (lf 1022413883576811558) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5033385995) (lf 819750798618968110) (lf 1153035864956862502) (lf 5033385995)) (node (lf 31339638464533) (lf 119854821228588) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311374549144) (lf 1080981565829988430) (lf 119311374549144) (lf 119311374549144)) (node (lf 7986798679) (lf 140750776721478) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256632912558071889926) (lf 100064618807350) (lf 1153040265150922822) (lf 10256632912558071889926)) (node (lf 17114325167) (lf 8486529190285791756334) (lf 17114325167) (lf 17114325167)) (node (lf 1859683) (lf 9372026979807314968678) (lf 1859683) (lf 1859683)) (node (lf 3326221) (lf 1153035863212032012) (lf 3326221) (lf 3326221))) (node (node (lf 999903581216882830) (lf 9060712526) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 15638077641) (lf 126451891093556) (lf 15638077641) (lf 15638077641)) (node (lf 1080992018976014504) (lf 1130525562193559572) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3162431) (lf 8560117993903508357140) (lf 3162431) (lf 3162431)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 1044949469739221024) (lf 7158066364012550996100)) (node (lf 34637770711055) (lf 119852807651372) (lf 34637770711055) (lf 34637770711055)) (node (lf 5973368853) (lf 1080981565829988410) (lf 5973368853) (lf 5973368853)) (node (lf 9445818464107209818288) (lf 1130517867491098672) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 43433863553039) (lf 1080959577141149742) (lf 8117540266714912718896) (lf 43433863553039)) (node (lf 93696104703966975552176150) (lf 139646433427500) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9224371956933029675162) (lf 131949449314382) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872496542763149099064) (lf 1022439175700070488) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 3825410069) (lf 119855693643834) (lf 1153042465382170712) (lf 3825410069)) (node (lf 13624729795) (lf 918834384642424884) (lf 13624729795) (lf 13624729795)) (node (lf 134705543946405) (lf 1022407284762116108) (lf 134705543946405) (lf 134705543946405)) (node (lf 3277079) (lf 7305658328797149446158) (lf 3277079) (lf 3277079))) (node (node (lf 92370051022980) (lf 117656066375687) (lf 92370051022980) (lf 92370051022980)) (node (lf 44535388872717) (lf 100063880101942) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941707) (lf 1044959918186889238) (lf 1941707) (lf 1941707)) (node (lf 3359055) (lf 828744798566613014) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1237127) (lf 3473791) (lf 1153018272636338212) (lf 1237127)) (node (lf 8781505959783715651726) (lf 1144014369366392876) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 47834326425623) (lf 131949717749818) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007251) (lf 1130517868027969592) (lf 2007251) (lf 2007251))) (node (node (lf 3288604689) (lf 117656670355508) (lf 1153040264211398712) (lf 3288604689)) (node (lf 66524279136297) (lf 95662746583086) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832845004) (lf 1035945570093285462) (lf 14832845004) (lf 14832845004)) (node (lf 14093884496544365527102) (lf 7674485122781442850828) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1269907) (lf 139646432919559) (lf 1269907) (lf 1269907)) (node (lf 56630151012419) (lf 139646432919604) (lf 56630151012419) (lf 56630151012419)) (node (lf 9076870068535266394278) (lf 140752723214348) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227943) (lf 8117459183229922230286) (lf 3227943) (lf 3227943))) (node (node (lf 127005875298467) (lf 1144034161180262490) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854109071898132676) (lf 100063880265782) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315693645) (lf 124806918242336) (lf 7315693645) (lf 7315693645)) (node (lf 3473751) (lf 1153040261929697302) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1646725) (lf 117656670355500) (lf 8117360117232259432486) (lf 1646725)) (node (lf 11879702673) (lf 1144026463994478636) (lf 11879702673) (lf 11879702673)) (node (lf 9076770979996205891734) (lf 8486484170782192386124) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121131061) (lf 1130522266477199422) (lf 8121131061) (lf 8121131061))) (node (node (lf 3422740499) (lf 100059450884103) (lf 1153043563148984382) (lf 3422740499)) (node (lf 1564735) (lf 1035923578652573742) (lf 1564735) (lf 1564735)) (node (lf 139652943790294) (lf 9371981937213971415130) (lf 139652943790294) (lf 139652943790294)) (node (lf 3260675) (lf 140746883858444) (lf 3260675) (lf 3260675))) (node (node (lf 120956615032972) (lf 119855693643854) (lf 120956615032972) (lf 120956615032972)) (node (lf 5973286983) (lf 1026938369496236084) (lf 5973286983) (lf 5973286983)) (node (lf 66527500738601) (lf 140752723230734) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391797) (lf 792714901499150356) (lf 3391797) (lf 3391797))) (node (node (lf 7046832169) (lf 126452763689062) (lf 7046832169) (lf 7046832169)) (node (lf 44535523156041) (lf 8855464076158700388406) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523735119) (lf 138004279394336) (lf 8523735119) (lf 8523735119)) (node (lf 3391845) (lf 792723697592205344) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1335429) (lf 3506545) (lf 1044936275599491104) (lf 1335429)) (node (lf 26941055082509) (lf 139647037456508) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 112158508154938) (lf 1728595) (lf 1728595)) (node (lf 132507191877809) (lf 936839988602601510) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11476787339) (lf 95661404307463) (lf 1153043561538371622) (lf 11476787339)) (node (lf 11363716797751741530132) (lf 1080989262411497516) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14564262040) (lf 1026940568519524430) (lf 14564262040) (lf 14564262040)) (node (lf 17114783959) (lf 990906273875329104) (lf 17114783959) (lf 17114783959))) (node (node (lf 12282175639) (lf 100064618840118) (lf 1153049061244076102) (lf 12282175639)) (node (lf 12819308721) (lf 9371972905825460846638) (lf 12819308721) (lf 12819308721)) (node (lf 811043) (lf 131949717815408) (lf 811043) (lf 811043)) (node (lf 3260687) (lf 1153042460281896972) (lf 3260687) (lf 3260687))) (node (node (lf 11208532131) (lf 139647037456462) (lf 11208532131) (lf 11208532131)) (node (lf 6107537483) (lf 131949717749812) (lf 6107537483) (lf 6107537483)) (node (lf 893003) (lf 124804636344342) (lf 893003) (lf 893003)) (node (lf 3178821) (lf 8191246162823429537812) (lf 3178821) (lf 3178821)))) (node (node (node (lf 303109) (lf 3219847) (lf 1044953867785797664) (lf 303109)) (node (lf 91277957943849737030778894) (lf 8321925164) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6241853461) (lf 1035947767908483130) (lf 6241853461) (lf 6241853461)) (node (lf 958563) (lf 1022439173015715888) (lf 958563) (lf 958563))) (node (node (lf 9961593105863934074886) (lf 95666572329006) (lf 1153043562209460272) (lf 9961593105863934074886)) (node (lf 101717107859607) (lf 95662746533934) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 139646433427534) (lf 1810525) (lf 1810525)) (node (lf 1007675) (lf 140752723837016) (lf 1007675) (lf 1007675))) (node (node (lf 5973155865) (lf 126452763508794) (lf 1153043565162250332) (lf 5973155865)) (node (lf 6778593349) (lf 1035927976698888244) (lf 6778593349) (lf 6778593349)) (node (lf 9003056068993060733092) (lf 1022421578413490188) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195163) (lf 1153012773601722382) (lf 3195163) (lf 3195163))) (node (node (lf 125355601207428) (lf 1144031962157006934) (lf 125355601207428) (lf 125355601207428)) (node (lf 100344237589254090412032012) (lf 8043699250522946633782) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958091) (lf 1022431474957811738) (lf 1958091) (lf 1958091)) (node (lf 3490127) (lf 1153012774138593302) (lf 3490127) (lf 3490127)))) (node (node (node (lf 204817) (lf 9060171781) (lf 8117423166527531106340) (lf 204817)) (node (lf 26941189365801) (lf 125351036928044) (lf 26941189365801) (lf 26941189365801)) (node (lf 103367511405016791359471638) (lf 139646433460282) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023635) (lf 1022438074040942648) (lf 2023635) (lf 2023635))) (node (node (lf 11879456911) (lf 126452763508788) (lf 7969885257028256448574) (lf 11879456911)) (node (lf 11511025036863824265240) (lf 1080959575597203502) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8523604059) (lf 1080981566635507798) (lf 8523604059) (lf 8523604059)) (node (lf 141304358887647) (lf 6051198665889813790732) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14698111123) (lf 981896874993221637) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821732469624815622) (lf 1080976068271767604) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 1022407284896333838) (lf 1908841) (lf 1908841)) (node (lf 3440941) (lf 1153035863346249742) (lf 3440941) (lf 3440941))) (node (node (lf 8486322021408760414342) (lf 125353252028516) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8707854107422429315212) (lf 8486466144289054965814) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315497005) (lf 138001863180320) (lf 7315497005) (lf 7315497005)) (node (lf 3440987) (lf 1153012774407028762) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1384601) (lf 126450682658823) (lf 8560118003799113007142) (lf 1384601)) (node (lf 1080961229026295952) (lf 8053702700) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 729175) (lf 9371972922318135263308) (lf 729175) (lf 729175)) (node (lf 958565) (lf 1022425980218163268) (lf 958565) (lf 958565))) (node (node (lf 12013707411) (lf 100064618463286) (lf 8191291225207982391364) (lf 12013707411)) (node (lf 69823216672815) (lf 1144009971320078382) (lf 69823216672815) (lf 69823216672815)) (node (lf 6376071249) (lf 119855089909850) (lf 6376071249) (lf 6376071249)) (node (lf 3547567) (lf 6789194529629104635916) (lf 3547567) (lf 3547567))) (node (node (lf 12819062927) (lf 126452763508814) (lf 12819062927) (lf 12819062927)) (node (lf 7047028805) (lf 117656066375732) (lf 7047028805) (lf 7047028805)) (node (lf 108807751456828358694338600) (lf 1022407285298987028) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424567) (lf 999880487445200916) (lf 3424567) (lf 3424567))) (node (node (lf 12416524455) (lf 131950321795184) (lf 12416524455) (lf 12416524455)) (node (lf 7583965263) (lf 8855473083357955145782) (lf 7583965263) (lf 7583965263)) (node (lf 17114734831) (lf 1022408385884373028) (lf 17114734831) (lf 17114734831)) (node (lf 3408231) (lf 140748494503968) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1335431) (lf 3424627) (lf 999903577189629984) (lf 1335431)) (node (lf 1433647) (lf 95662746484780) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 126450682937402) (lf 6107619411) (lf 6107619411)) (node (lf 132507057660081) (lf 1044959919260631078) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9887652990688889487364) (lf 95666571952174) (lf 1153025970023153712) (lf 9887652990688889487364)) (node (lf 34638441930791) (lf 1080990361923141676) (lf 34638441930791) (lf 34638441930791)) (node (lf 50033349713947) (lf 119855089664078) (lf 50033349713947) (lf 50033349713947)) (node (lf 16577650871) (lf 1022439175163199568) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429905047) (lf 1144014369970962486) (lf 1153040265822011472) (lf 14429905047)) (node (lf 2105529) (lf 9371981913024715604014) (lf 2105529) (lf 2105529)) (node (lf 1859747) (lf 124807724097604) (lf 1859747) (lf 1859747)) (node (lf 3195157) (lf 1153002877996924942) (lf 3195157) (lf 3195157))) (node (node (lf 12013854883) (lf 1035945570965700694) (lf 12013854883) (lf 12013854883)) (node (lf 13758980291) (lf 139646433460276) (lf 13758980291) (lf 13758980291)) (node (lf 909355) (lf 1022413882503069718) (lf 909355) (lf 909355)) (node (lf 3162439) (lf 8191327227616722354196) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1351813) (lf 3441021) (lf 140752253059104) (lf 1351813)) (node (lf 97318524477583) (lf 100060793061420) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544200349672228290580) (lf 1144034160575987770) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 974931) (lf 140752723509296) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 100064484048948) (lf 1153029269094957112) (lf 1187857)) (node (lf 9076653869361651925158) (lf 95665833541678) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869901) (lf 981902374564741206) (lf 6241869901) (lf 6241869901)) (node (lf 1711436586065756268) (lf 140752253116508) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12416393365) (lf 8926462010) (lf 12416393365) (lf 12416393365)) (node (lf 125907840344261) (lf 1144014369366392884) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798918) (lf 1130517865075179532) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211553) (lf 1153018271159943182) (lf 3211553) (lf 3211553))) (node (node (lf 88859811084653856798556166) (lf 1080983766396960858) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301387) (lf 918834387863830582) (lf 121510062301387) (lf 121510062301387)) (node (lf 1663147) (lf 1130525562596212762) (lf 1663147) (lf 1663147)) (node (lf 3375445) (lf 7969822184643240591382) (lf 3375445) (lf 3375445)))) (node (node (node (lf 79791760605869320014184452) (lf 9060712453) (lf 8560172045895129923620) (lf 79791760605869320014184452)) (node (lf 62125695688721) (lf 8321974316) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804653084887) (lf 112158239735884) (lf 135804653084887) (lf 135804653084887)) (node (lf 1859795) (lf 140749837197368) (lf 1859795) (lf 1859795))) (node (node (lf 14027202705) (lf 9060679732) (lf 8117504245614475083838) (lf 14027202705)) (node (lf 12416639129) (lf 918829986730311726) (lf 12416639129) (lf 12416639129)) (node (lf 52232909938767) (lf 1144031961553010774) (lf 52232909938767) (lf 52232909938767)) (node (lf 9445881521099734106302) (lf 1153002877862707212) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14832328853) (lf 112159112495180) (lf 14832328853) (lf 14832328853)) (node (lf 963880284776317062) (lf 117653516173364) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 57731273498665) (lf 1022424877082640398) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457327) (lf 1153042460416114702) (lf 3457327) (lf 3457327))) (node (node (lf 2751782949) (lf 1144039658134208517) (lf 2751782949) (lf 2751782949)) (node (lf 44535523106831) (lf 9371909859828724056118) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 138002668584992) (lf 1957999) (lf 1957999)) (node (lf 3318163) (lf 1153025968546758682) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1138699) (lf 131948911886343) (lf 8117423167627042734118) (lf 1138699)) (node (lf 3959873587) (lf 1026938369496236076) (lf 3959873587) (lf 3959873587)) (node (lf 5973401625) (lf 1080976069077368908) (lf 5973401625) (lf 5973401625)) (node (lf 2023543) (lf 1022439174357893188) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 1026920777309929477) (lf 1153049061109858372) (lf 14161207443)) (node (lf 1564855) (lf 963865985822670894) (lf 1564855) (lf 1564855)) (node (lf 6241853473) (lf 1035953266943115364) (lf 6241853473) (lf 6241853473)) (node (lf 3227913) (lf 1153018271025725452) (lf 3227913) (lf 3227913))) (node (node (lf 14966513807) (lf 131948912164871) (lf 14966513807) (lf 14966513807)) (node (lf 13490512069) (lf 119854821228596) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404841) (lf 1022424877485293588) (lf 132506789404841) (lf 132506789404841)) (node (lf 3277113) (lf 8117306064141126238228) (lf 3277113) (lf 3277113))) (node (node (lf 15637749925) (lf 1144046255673950320) (lf 15637749925) (lf 15637749925)) (node (lf 5436448785) (lf 1080963974181027894) (lf 5436448785) (lf 5436448785)) (node (lf 17114718383) (lf 1022424878559035428) (lf 17114718383) (lf 17114718383)) (node (lf 3211625) (lf 972868784883023904) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 155655) (lf 3506539) (lf 972874282441244704) (lf 155655)) (node (lf 3154485291) (lf 139646433427461) (lf 3154485291) (lf 3154485291)) (node (lf 132505178579089) (lf 1144014369366966326) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510992432) (lf 1022438072698765348) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812062219) (lf 139646903238700) (lf 7969930279830390702118) (lf 1812062219)) (node (lf 100067571941522) (lf 1026940568519524396) (lf 100067571941522) (lf 100067571941522)) (node (lf 8120901705) (lf 981902372551442510) (lf 8120901705) (lf 8120901705)) (node (lf 8523800679) (lf 1022438074980466758) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182836929063844724740) (lf 1080963975053443126) (lf 8117540278809540624454) (lf 10182836929063844724740)) (node (lf 12819292335) (lf 981880384332185646) (lf 12819292335) (lf 12819292335)) (node (lf 1585318752055590944) (lf 1144039658134405220) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3195149) (lf 7674728317161321299980) (lf 3195149) (lf 3195149))) (node (node (lf 122058542629014) (lf 8322138117) (lf 122058542629014) (lf 122058542629014)) (node (lf 14564270277) (lf 125352379449396) (lf 14564270277) (lf 14564270277)) (node (lf 8855486620552901755048) (lf 1022435872601735188) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3473723) (lf 1153018271562596372) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335443) (lf 3375481) (lf 972891874627551264) (lf 1335443)) (node (lf 34637904994319) (lf 100059182432300) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698569923) (lf 981902372551442490) (lf 14698569923) (lf 14698569923)) (node (lf 9445818464107210014928) (lf 936845486160740400) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 13758505101) (lf 1026916381478387758) (lf 8117504237917893689392) (lf 13758505101)) (node (lf 34638307581975) (lf 131949717749804) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825607806998102042) (lf 126451891093582) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 13872496543863466033208) (lf 990910671921840216) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3825410071) (lf 9060335674) (lf 1153049061915164752) (lf 3825410071)) (node (lf 4765294659) (lf 1144009971320422446) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 1022401787203895308) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162391) (lf 140747018076174) (lf 3162391) (lf 3162391))) (node (node (lf 55528894341157) (lf 117656804851798) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679437) (lf 1035927976698921014) (lf 1679437) (lf 1679437)) (node (lf 1958125) (lf 1022435872735952918) (lf 1958125) (lf 1958125)) (node (lf 3375437) (lf 1153049057888632852) (lf 3375437) (lf 3375437)))) (node (node (node (lf 319495) (lf 3383707) (lf 6789194542823244169252) (lf 319495)) (node (lf 131403384938639) (lf 1080963973643681836) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 126452159529018) (lf 1761367) (lf 1761367)) (node (lf 111830139851395718072385586) (lf 1022424879901212728) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214731789) (lf 112155286732807) (lf 1153035866164822072) (lf 2214731789)) (node (lf 1515577) (lf 819750797746552878) (lf 1515577) (lf 1515577)) (node (lf 8389369933) (lf 1026938371106963542) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544902529118) (lf 140753059471464) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 50031738707979) (lf 9060712506) (lf 50031738707979) (lf 50031738707979)) (node (lf 1026932878649892996) (lf 131948912001076) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 131407143297191) (lf 1130525561656688652) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309861) (lf 7674728318260832927758) (lf 3309861) (lf 3309861))) (node (node (lf 127005875314855) (lf 1144034160575987717) (lf 127005875314855) (lf 127005875314855)) (node (lf 121510062301325) (lf 1035927976699084854) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584194637) (lf 137999849668640) (lf 7584194637) (lf 7584194637)) (node (lf 3359063) (lf 1153030366324899862) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1187973) (lf 112159112134700) (lf 1153042461892509732) (lf 1187973)) (node (lf 11216124826914795094032) (lf 1080976068271767596) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076798002144061571270) (lf 963882478497087564) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389599349) (lf 1022431477373730878) (lf 8389599349) (lf 8389599349))) (node (node (lf 3422724115) (lf 139646903238708) (lf 8560262132181328658494) (lf 3422724115)) (node (lf 11585104751532957843482) (lf 963865983540903982) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14967070935) (lf 8855473103149164445786) (lf 14967070935) (lf 14967070935)) (node (lf 17249059056) (lf 792710503452639244) (lf 17249059056) (lf 17249059056))) (node (node (lf 14832279693) (lf 117656670355534) (lf 14832279693) (lf 14832279693)) (node (lf 1646665) (lf 8322138164) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 1022435872199081998) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260721) (lf 1153003977911222292) (lf 3260721) (lf 3260721))) (node (node (lf 3825541157) (lf 1080990363466727526) (lf 3825541157) (lf 3825541157)) (node (lf 100949364644900102929465358) (lf 981884782647132214) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523735143) (lf 138003473989664) (lf 8523735143) (lf 8523735143)) (node (lf 3490145) (lf 1153040262198132762) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441009) (lf 936849882931986464) (lf 77978150488493595035746308)) (node (lf 11745452195) (lf 139646433460229) (lf 11745452195) (lf 11745452195)) (node (lf 131955422757008) (lf 1035940071326974010) (lf 131955422757008) (lf 131955422757008)) (node (lf 141303419363561) (lf 1022421580158320678) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9597722763) (lf 819750793317302279) (lf 8191327237512327004198) (lf 9597722763)) (node (lf 64325255864341) (lf 119855089664044) (lf 64325255864341) (lf 64325255864341)) (node (lf 14564376728) (lf 117655797940302) (lf 14564376728) (lf 14564376728)) (node (lf 7986798647) (lf 972891875365814352) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256777027746147745798) (lf 100063880069125) (lf 8191345269503022563398) (lf 10256777027746147745798)) (node (lf 1564857) (lf 8855464071760653877294) (lf 1564857) (lf 1564857)) (node (lf 827491) (lf 126452159676518) (lf 827491) (lf 827491)) (node (lf 3162383) (lf 8117540246923703418892) (lf 3162383) (lf 3162383))) (node (node (lf 158331889188880) (lf 139646433083397) (lf 158331889188880) (lf 158331889188880)) (node (lf 15638143177) (lf 126452159529012) (lf 15638143177) (lf 15638143177)) (node (lf 909421) (lf 1044959918052671508) (lf 909421) (lf 909421)) (node (lf 3309887) (lf 1153022669609173012) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1089541) (lf 3473785) (lf 140751447654432) (lf 1089541)) (node (lf 91277957943850287122169894) (lf 125351036878892) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6241804309) (lf 117655797940282) (lf 6241804309) (lf 6241804309)) (node (lf 9445818464106941382832) (lf 1022435874480783408) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 9961448974183116652550) (lf 95666438078510) (lf 8191327243009885143088) (lf 9961448974183116652550)) (node (lf 93696104730988573316399126) (lf 139646433460268) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956933029609626) (lf 131949717749838) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1024123) (lf 1130525566756962392) (lf 1024123) (lf 1024123))) (node (node (lf 5972893717) (lf 119855827861562) (lf 8560289168072744091736) (lf 5972893717)) (node (lf 14161600707) (lf 100060793061428) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229124) (lf 1022408384273760268) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293463) (lf 7674593210272011567118) (lf 3293463) (lf 3293463))) (node (node (lf 1026913085091496068) (lf 117656804884566) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 51132727140365) (lf 1144014369366425654) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941675) (lf 124804904779802) (lf 1941675) (lf 1941675)) (node (lf 3408207) (lf 972859988789952534) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1368199) (lf 3506559) (lf 7674674287159932289060) (lf 1368199)) (node (lf 8781505959783715618958) (lf 112155286781996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232641372183) (lf 1144046255204073530) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007219) (lf 972878681226281016) (lf 2007219) (lf 2007219))) (node (node (lf 5436088337) (lf 119855693643828) (lf 1153042463234687032) (lf 5436088337)) (node (lf 66524279136281) (lf 963865983540740142) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826911) (lf 1035945570361720918) (lf 1826911) (lf 1826911)) (node (lf 115457101795695841518534718) (lf 1152999579327774732) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1269899) (lf 139647037456442) (lf 1269899) (lf 1269899)) (node (lf 56630687948871) (lf 112155421147188) (lf 56630687948871) (lf 56630687948871)) (node (lf 8781695141208057757862) (lf 1022398488803180558) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309863) (lf 1153030365788028942) (lf 3309863) (lf 3309863))) (node (node (lf 127005875364007) (lf 1035953267547095140) (lf 127005875364007) (lf 127005875364007)) (node (lf 8117504253868195217548) (lf 1144014369366589494) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315693613) (lf 138001057775648) (lf 7315693613) (lf 7315693613)) (node (lf 3490135) (lf 1153042460952985622) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1253521) (lf 119855693643820) (lf 8560081975002093977638) (lf 1253521)) (node (lf 16174686383) (lf 117653516173356) (lf 16174686383) (lf 16174686383)) (node (lf 9076798002144061472918) (lf 981896877275037772) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566565) (lf 999903577525436478) (lf 8389566565) (lf 8389566565))) (node (node (lf 5570224147) (lf 100064618299446) (lf 1153049060707205182) (lf 5570224147)) (node (lf 34638576148527) (lf 1080959575597367342) (lf 34638576148527) (lf 34638576148527)) (node (lf 6376104025) (lf 1080983765390327898) (lf 6376104025) (lf 6376104025)) (node (lf 3326211) (lf 6493992581253686394892) (lf 3326211) (lf 3326211))) (node (node (lf 10403111055) (lf 119855827861582) (lf 10403111055) (lf 10403111055)) (node (lf 7047028807) (lf 1035945568885194804) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642313) (lf 140754333843470) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424565) (lf 828743699054985236) (lf 3424565) (lf 3424565))) (node (node (lf 7046897705) (lf 126452897906790) (lf 7046897705) (lf 7046897705)) (node (lf 5436465229) (lf 1026920778652483638) (lf 5436465229) (lf 5436465229)) (node (lf 8523735087) (lf 17180680224) (lf 8523735087) (lf 8523735087)) (node (lf 3424613) (lf 936838887815544864) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1597573) (lf 3539313) (lf 140749836845088) (lf 1597573)) (node (lf 11068532859376786292772) (lf 95661001654316) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 712787) (lf 1144026463994478650) (lf 712787) (lf 712787)) (node (lf 141303419347177) (lf 1022431475763118118) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13624270987) (lf 95666571788334) (lf 1153049059096592422) (lf 13624270987)) (node (lf 11363716796102272647188) (lf 125352379449388) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1794139) (lf 1035947767908483150) (lf 1794139) (lf 1794139)) (node (lf 17114783927) (lf 1022438075651555408) (lf 17114783927) (lf 17114783927))) (node (node (lf 14429659287) (lf 1144014369366392837) (lf 8117540284307098763344) (lf 14429659287)) (node (lf 17248542905) (lf 8855473078959908634670) (lf 17248542905) (lf 17248542905)) (node (lf 1876195) (lf 1144046255204139120) (lf 1876195) (lf 1876195)) (node (lf 3293455) (lf 1153043559793541132) (lf 3293455) (lf 3293455))) (node (node (lf 11476967587) (lf 981902375437156438) (lf 11476967587) (lf 11476967587)) (node (lf 6107553867) (lf 1144046255204073524) (lf 6107553867) (lf 6107553867)) (node (lf 892971) (lf 137998775877654) (lf 892971) (lf 892971)) (node (lf 3195205) (lf 7969930269934786052116) (lf 3195205) (lf 3195205)))) (node (node (node (lf 565253) (lf 3375485) (lf 140751984590880) (lf 565253)) (node (lf 97318524510375) (lf 139646432870444) (lf 97318524510375) (lf 97318524510375)) (node (lf 5973254165) (lf 1080983764853276730) (lf 5973254165) (lf 5973254165)) (node (lf 958547) (lf 1130525564072607792) (lf 958547) (lf 958547))) (node (node (lf 11745239183) (lf 1144009971790233646) (lf 1153049059767681072) (lf 11745239183)) (node (lf 100617327796375) (lf 981880382318608430) (lf 100617327796375) (lf 100617327796375)) (node (lf 761947) (lf 139646433460302) (lf 761947) (lf 761947)) (node (lf 2089211) (lf 1022439175968505948) (lf 2089211) (lf 2089211))) (node (node (lf 10268893333) (lf 126450682773511) (lf 1153049062720471132) (lf 10268893333)) (node (lf 6778626117) (lf 1080963973643681844) (lf 6778626117) (lf 6778626117)) (node (lf 9003074083391570215076) (lf 1022424876948422668) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244315) (lf 7674638246268285353998) (lf 3244315) (lf 3244315))) (node (node (lf 1368103) (lf 1035947769988956250) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947084) (lf 8412634131997808754742) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958059) (lf 1130517866014703642) (lf 1958059) (lf 1958059)) (node (lf 3244369) (lf 7969786155846221561878) (lf 3244369) (lf 3244369)))) (node (node (node (lf 335889) (lf 126452897726469) (lf 1153025969217847332) (lf 335889)) (node (lf 26941189365777) (lf 126450682773548) (lf 26941189365777) (lf 26941189365777)) (node (lf 103367511432038389123694614) (lf 963882476215320652) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023603) (lf 999900278990553144) (lf 2023603) (lf 2023603))) (node (node (lf 14026940559) (lf 131950321729588) (lf 8191246185913173721150) (lf 14026940559)) (node (lf 11511308765289750265880) (lf 95665565155374) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6376054863) (lf 9372026971011221946454) (lf 6376054863) (lf 6376054863)) (node (lf 141304358887615) (lf 6493920523659648335884) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14698111115) (lf 981896874993221639) (lf 14698111115) (lf 14698111115)) (node (lf 98531217821735768226848774) (lf 112158239719476) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243941) (lf 1022408384407977998) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457325) (lf 8191327224318187470862) (lf 3457325) (lf 3457325))) (node (node (lf 8486322024707362447494) (lf 125353386246244) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8707854109071898083468) (lf 8855401025763917086774) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177957) (lf 124807857881120) (lf 16175177957) (lf 16175177957)) (node (lf 3473755) (lf 7969786158045244817434) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1646745) (lf 126452897726508) (lf 1153022670817132582) (lf 1646745)) (node (lf 1466419) (lf 8322138156) (lf 1466419) (lf 1466419)) (node (lf 8120901719) (lf 1035940072803582028) (lf 8120901719) (lf 8120901719)) (node (lf 7852564533) (lf 1022431477776384068) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161191059) (lf 963870384741597238) (lf 1153035866970128452) (lf 14161191059)) (node (lf 1432213954964701230) (lf 8043744282121173909550) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 6376071201) (lf 1144034160576233562) (lf 6376071201) (lf 6376071201)) (node (lf 3383707) (lf 7231916387398939181068) (lf 3383707) (lf 3383707))) (node (node (lf 14966546575) (lf 126452897726542) (lf 14966546575) (lf 14966546575)) (node (lf 5973352521) (lf 1144031961552699444) (lf 5973352521) (lf 5973352521)) (node (lf 108807751488355205353373736) (lf 1022408384810631188) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3522871) (lf 1044916484389994516) (lf 3522871) (lf 3522871))) (node (node (lf 15637749927) (lf 131950456012912) (lf 15637749927) (lf 15637749927)) (node (lf 5436465169) (lf 1035927977907241014) (lf 5436465169) (lf 5436465169)) (node (lf 16175194287) (lf 1022413883442593828) (lf 16175194287) (lf 16175194287)) (node (lf 3424615) (lf 828753594659684384) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1597575) (lf 3473779) (lf 140750239547424) (lf 1597575)) (node (lf 26941189349415) (lf 1026916379263352876) (lf 26941189349415) (lf 26941189349415)) (node (lf 5839151171) (lf 131948912164922) (lf 5839151171) (lf 5839151171)) (node (lf 141303419314385) (lf 140752723427366) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 9887797105876965343236) (lf 963865986695086126) (lf 7674728336952530599984) (lf 9887797105876965343236)) (node (lf 34638441930775) (lf 126451891093548) (lf 34638441930775) (lf 34638441930775)) (node (lf 104576584825608357357961290) (lf 1144034160575987790) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66528440295481) (lf 1130525566220091472) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 7896026202252887867526) (lf 112159112134714) (lf 8191345275000580702288) (lf 7896026202252887867526)) (node (lf 2105521) (lf 1080959576134516782) (lf 2105521) (lf 2105521)) (node (lf 1876069) (lf 124809066274904) (lf 1876069) (lf 1876069)) (node (lf 3227925) (lf 1153003977508569102) (lf 3227925) (lf 3227925))) (node (node (lf 8338730055520019054755) (lf 1035945571099918422) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698520779) (lf 918834384642457654) (lf 14698520779) (lf 14698520779)) (node (lf 811083) (lf 1022418280549646358) (lf 811083) (lf 811083)) (node (lf 3211591) (lf 8560262109091584475156) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1613957) (lf 3473789) (lf 1044957166320730144) (lf 1613957)) (node (lf 105015240155279) (lf 963870381587218476) (lf 105015240155279) (lf 105015240155279)) (node (lf 12544308438262711205908) (lf 125352647884858) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 974899) (lf 140749300523056) (lf 974899) (lf 974899))) (node (node (lf 1140973581) (lf 8925954100) (lf 1153030368606601272) (lf 1140973581)) (node (lf 9076653869361651925142) (lf 1144009971319865390) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369947) (lf 981902374833176662) (lf 8389369947) (lf 8389369947)) (node (lf 1711436586065756252) (lf 140752723869788) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 14563877013) (lf 9060679738) (lf 14563877013) (lf 14563877013)) (node (lf 918844288368394372) (lf 112155286782004) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563847118798886) (lf 972854491970469900) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244321) (lf 1153022669206519822) (lf 3244321) (lf 3244321))) (node (node (lf 88859811120682653817520134) (lf 119855693889626) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724082829) (lf 9371864823832450269238) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023323630321834) (lf 1044959918455324698) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3391829) (lf 1153022669743390742) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1187975) (lf 95666437472300) (lf 7969930278730879074340) (lf 1187975)) (node (lf 62125695672361) (lf 139646432919596) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110881943) (lf 112158508171340) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859763) (lf 140752723574840) (lf 1859763) (lf 1859763))) (node (node (lf 936845489248256140) (lf 8321925125) (lf 8191291221909447508030) (lf 936845489248256140)) (node (lf 101717040758936) (lf 7896125293534955274286) (lf 101717040758936) (lf 101717040758936)) (node (lf 69825364451415) (lf 8486529214475047567450) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445881521099733975230) (lf 7674521151578461880332) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1269901) (lf 112159112527948) (lf 1269901) (lf 1269901)) (node (lf 1035937878814244998) (lf 119852807864372) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66528037642343) (lf 1022425976594284558) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522863) (lf 1153043559927758862) (lf 3522863) (lf 3522863))) (node (node (lf 3288670247) (lf 1144039658604183652) (lf 3288670247) (lf 3288670247)) (node (lf 52232238784527) (lf 8412697182392592056374) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584211047) (lf 118753900298272) (lf 7584211047) (lf 7584211047)) (node (lf 3375457) (lf 8191291202118238208026) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1006739467) (lf 131950455947308) (lf 8191210143922015158310) (lf 1006739467)) (node (lf 3691405331) (lf 1080981565829988396) (lf 3691405331) (lf 3691405331)) (node (lf 729161) (lf 9372026965513663807564) (lf 729161) (lf 729161)) (node (lf 8523817079) (lf 1044959921273897028) (lf 8523817079) (lf 8523817079))) (node (node (lf 7748434236364146507923) (lf 1026920779524898870) (lf 7969930297422576746566) (lf 7748434236364146507923)) (node (lf 17114325175) (lf 963865986091106350) (lf 17114325175) (lf 17114325175)) (node (lf 6241787937) (lf 9371981942711529554020) (lf 6241787937) (lf 6241787937)) (node (lf 3260681) (lf 7674674273965792755724) (lf 3260681) (lf 3260681))) (node (node (lf 14966841495) (lf 131950455947342) (lf 14966841495) (lf 14966841495)) (node (lf 14027399367) (lf 119855089664052) (lf 14027399367) (lf 14027399367)) (node (lf 132506789388489) (lf 1022425976996937748) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309881) (lf 1153012774004375572) (lf 3309881) (lf 3309881))) (node (node (lf 12416589993) (lf 1144046255204073479) (lf 12416589993) (lf 12416589993)) (node (lf 7583965257) (lf 1080963974449463350) (lf 7583965257) (lf 7583965257)) (node (lf 1144046262788341934) (lf 1022425978070679588) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3309929) (lf 1044926379994693664) (lf 3309929) (lf 3309929)))))))
set_option maxRecDepth 524288 in
private def p33094 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17293dc7ef105a20f293cc13900f508ee11d81d2a4ef116c230818a8e4f20cc39352758ff21f5a40dc83b1036191a92ed25d0e551c7641a871ca4e7494c37d47178ed21f7438b527181c6043a937cec524d71adc935926d89a2134c26a8c92a4d71ae435b9267a4ce49a666084d7193d499e26c84db190d499625b84c318dd1d963bd8764a343063c383d1a10e0d498e17a8ad8a49f2eb49278c06a4c309ec13e8b3a8eeb20b43ba525f8cee2076416881d0c8d1db641d876c8e1f20cc387525d904a1cfa92dc7f90f0d49661778c06a4af1a3422891bf0a7949562698cb6a4a720d4383525185e2493e1798ac8a49b1c1c41a87289913137c2708c88a4971ef421f5249a2c21dca3dbc6fd104a1eda4f1c9df13c601ea923c0d700f549160a0807aa48709bc191524184e609c403d523f8bee093291ec127026a114a8c1d14b0ce2460a914c421065e0d72256c6b9095e12b42da9228a4771adc34985f90db948e635a82f10fcd45be8b787d08f9720b43e5523788ea44b2401c5e307e2169440183e2a46b1fa43da523381ba01ea918c7930f151fe640987f8a37716948dd8786a3731ad417891b8908b21143c086c98d621b2431f82e2a45f1f84282522da2ea20da915c60704a6092a914c6550dc5489e2d585a7061644f2912c41d09a2127a911c83b0fc1488641b87ad908e1eb28e0c5112381487e34385e70d8d48762dc865d096147761a7853c8fa71f4c8ee521b88ca0b12399c8330e6548663a086ff8dfe01723bdc8250ef5200e401883b0f5d1dfe3ee877ea42f107422952158bb2189a909c5e10d8d48462fb862c900b20142d2520f8bea1b6a906c5f70495482e34a86da8de31bc441c520987e218228e5c6b3072a17448e546f78dee20dc35e5207908e1f428eec6b3094612842cd91dc8d9b1ac436652058bda1b32901c5f50dc146168b787ac8fcf1a2c36547d38d5e211442486f70de220dc3e991848de71bcc3f352018bc21a2c36351ff8ba628ca8fbc47508a5123e2e991f70d8d122e2458077091d47f634e811d058911be405860888d311bc32a8468a3f717bc358868b05ea1b2235dc6b10d7647148fcc6b10d0e179c36445438a22150a8fbd1c50d8147d618486dca3e707dc0f88530a3e3146428e81d290031bdc40085a4a3df1b0c2d28837108e20023ecc6f30fb147b62e991eb897e47a627086b123ce1aec41b86f70fa221148b451e789c20e5c2f686b10c6618dc363840f093d479641d87d2873b0e841ce802c881f103c3e951e387ea18228f0c3f50c09477e8e1884aa3bb18f436351db8a36147401651d98842139c25951d78d12138c36351d5907e1eae40987aaa3a7181c8e8c839107620328e7d1491015473620c84bd093d472e42486f10fa6211437b883709821aec31b849ea3931ac436451c78d3a047415f51c5a35621123afc66108e11bd637a875ea38720b43fb514fa29e16928e0c34f0a8546fe3fc88130f99469e36791a7045d46f62d287d72377204c40251b984fa0b8a8dbc5970b46182411083e6a36b082c13e82eaa367105c22851b188421a74273811d08e11b1e35886c6a35f0e1c24a51ad8fa246ae42388368ebb204c3ae51a98d62082c17982350d9e469e3ae881310994696078810885af0b5c02e877d0dff202437f51a386520d7a0d7c03d03e206ba8d0c8350e79467e21084ac81ef031c0c740f581ee03d433151418d3645028cac545070646520d7c195035d0cb6028832d06b9467689f836323370df41bf83cca32b013c8ca5199809e07d403d5197873e16fa8cac1d500560d828c9c37f082146468218603205d463e1c6861f0b151d0e41a8742a317013c8c5518d83e2013c0ca81d4a317075400a807aa313013c0f981d68f3b20cc3ce51878d5e1e043c486f70de620dc3ec91858942128c31b91838b2a1b0a8c0c5fd06061b728bfc38d00f545f68bd86c3106e1bdc3c0881905c61684323517b8b22165c32382e322f32074416878482af105c23a845082ab05540ab802ca2ef108435c84b307460d7a8bac8470f0145ce358827d0d160bac8b186c8a2e3457c281516f908e1f7a207c6f1109110262048073081d45b61f78393076d450e8a184b2a2b7143c33b85cf22b5339e0c3823f03092a7654e8ce71a15459e23a85028a5f145c29751658e56209438951478342094c10b4ce79a1a1ac467386f7106e451a673cd0d0fa221148b38d0d1a1645943588ca50bda1b3436382ed0c7a1a243458ce719962fd48b5c11d030d339e0a1815119ce12ec2505165899e459467384bb194a45a635885ed072e1b1c31e849ea2cb133c35884e7199632943449164a2cf136c65251658bda1b1a8afd1490fbd451e26291468f0719cc2e986bc85cf1ac417342e58d62457c37b883705ca1e0c378884905cf1b2c36686330b1e1af2172c2e50c720b9a8b1c84922c320ec3c1515f8d621e0442282e50c7e1b2a8aec27b05c5456e0d38526a2b30fbc28142e785ce165c35e51578712162a8aac6b10fa21f4c37b86f1106e212435d858f0d8d454e24082cb0d4d454624086a6a29f20ec401514d84fa0ba28a5c6b3083212fc24f5149908e21128a3c5d30ce21aea8a2c6f3109d450e21384290059450628c85fb039e154a89fc32d06c944f634b86e2a277135c1c9834f07c5161610582091441160e2c180790b09) (ReplayFast.packedGroup 6 0x3ec2983c5db067a14ba982c81b10914c0e3ec8806a6031bc441452ff8282125297ec6690ab21a9297dc4bb08ea48be970922ea5f3199c25d848125c220a435352f7849a093c10781d4a5eb107423b914b25e711443e587d48ed31da437d52f183c61bf2977d043206e1a8480b52ed8df61da413352eb8ab246de2e691b6a5d312f493887f2a5cf174c36152e583de078441252e389960f32970d1e50de2451296fc11125bb1c9c377426d84da09ac03d52db89720e5440852c989724b2296cc3030dc317f437052d7898e4b562e886c2a5a71a548c0482b87de20aa965c6670ba2130496591ad0d854b463d987d6a59f120425b8502a59b1bcc2815167898a459a965c41d09824b261ca849ea58f07e40da52878402161a93fc41924fb0e5c24f52718876495e3e087d4a44b0e5c41b9207229547d633591dd89021a8a134c6fb0ed209a28e6c5d1098e1aea8dbc3370a4546d62e586c285d7082c17551a98402162a8d3c7b10f9611428cec2071009460e3ec849ea2fb1ba4377517b88ee1a8a3f9c3950fe5028e01880a290070e4c40151778be246da8b9c6b1234d123e357848ea2d31abc8be515d8a22495a8a6c6af24fd45163579182a2871ae48a145938b2645ea89dc68d23b9211e2f791a8907701448ce483580a245da419c4e122d120b61789172905717a489d48258a224512411c6b723e9208635a915c903f011493848198a2249f2409c6b7250d08ee027823a90231acc912480985de46d23f3c6b10fcd1fce35991cc8a8314442a045238a1e148a083c033020d14f6288853c835700d40d541a9806a06a219cc0370671028601880a0813b00c404e409f8062027a088c0450221043e022810e82270114089410d808a0432057c043015d02ce02180b28163010c05840b5808602d20dec047037906fe02381be8377011c0dd41c1808e07023f6c6b522990d4e024835286ab01241aa435180920d421abc04906ad1b2e35886ca8a7f144429f475390761d4a3d4c83b0f511efe41d87be8fd320ec3f64701908e1c023e3c8470fe51e8642387c68ddb2024376474590121d123b3c8090ecd1c5640487148f2720243d0474d904a1d32395c8250e551c7e412871e8eef1e4c3bb47598f261d623e7c7e90f9d1f163f487c4900b204c40247ff902620423f7c82d10551dbe416876e8f8320b43e0479b905a1fba3c8c7910f351eee3c887ba8f4b1e443d247dd8fba1ffa3c7c7dd0f1d1da63ee87688e9f1f743a747478fba1d1a375c8350dd51e5e41a87968e6b20d439a46e990661ba23c6c8330f191d2641987488c8f208c32348079042191a381c81f0c8d1c0640c86468b4b201c2d2405d8e06017237dc70100b91be637d805c8ddf1be402e400f8dde003a376c6ed001d1bae375800e8f171e2c3c992c590a21b3a902c6b124090b8e35a82e285d71ad417542e98d6a0ba2361c6af0d851b0635786c08d9f1ac436744a38d66128a253c6b3094d127e359849e89431acc25044a58d661292292c50f0a49149e2878526a5171adc94552898a324a22914c0512451480e35b9202a41f1adc907520b8d6e482a8f9c51723e5469601d91a4a34701448d151d78bda475a8ecc6b923b1467e35c919ea32b07dc8ca518f8406463a8c0c6b72301074602781d083a7013c0e941d5809e07520ecc04f03b10d86028836086cb01441b2435f80a20d7a1aec05106b90d8e0288362a27f014489f46df8d6e1b7a36ec6b70db91b8635b86e08db71adc36d46e38d6e1b8a89ec6b72279075e02781d6895f1ae425744b38d7212ca255c6b9095512c635c84b0833f14740cf40bb809602ea2a9c5190aa5047e026811e815300e4054410980760422298c5170a6114d628b85348aa314642a8454f8a32153a2a6c5190a99152e28c854a835b00f40d641b5807a06d20d8c03d036106ce01e81b2868300fc1a0433f807e0cfa1a2c03f06890d0e01f8342868f00fc1a347838d5e1e0a299c5170a6514de28b8536a57b1abc95e52b98d5e4ae27cac03d1f29487635c921ca3e3013c8f852c3869e4452374c6e9001d4b0604b85bea57f0d8428d832f0cc545162f3853e8f6b1ac42f683e70d9e45143da52bd8d661ad461d52bb8b9e069c10b52b98d661ac467c52b780a211a295ac39307de0f9a959c6870d12333a958c4db09b23242957c4db09aa32727f9cff31eea0a348094f9580c600740d84f1b9f323c6c1ee8f94a55b013402782c48def1abc37b52ab85f60c8a954c2f305de2462953c86310be0bbc43252a58a2217ac34792a4a547082c911c2f3254520e69118838a54b06e429f52a38bde21163578844a54304b416b476b8cde172c28786af0fd61dac41b8527052e10e4361529f8cde172c35ec6af0d791dc614982170ee21d5e4098756a53b069c829529b872e452a94cc73302911afe35786bea2bb082c8ae51ab8be618a2422c6bd235621123d9c8130f651e0626f86c68def1bdc3c05297850e198a94ac6b504160bbc171529385261fc63f888130ee14a463ae8786a2f345e4323528f83ba3872939d27300b9028e02e927301454a3608282d6a51717d436e52898be61532943c4eb241d4a1626191668fa31f4442387df0a054a0e2fb826f0c511fde3fb882d0f614a0640987f0a4ff12ec26a848ea4fb179c29e47b98f7220243a046fd904a1bf402e47b78f6e)) (q (ReplayFast.packedGroup 6 0xcbc78f45298276118408f432f80923d3c19785471eb10cbe8d28f1d00923d3c21b8f4b06fa469478e832f00923d3c19485490a5214b47b0454986520d0a296c32f008e3cd4a1b8f3f0d42236c21b828d1e963ca42968342865f01247a7832f0a8f04ec230838109210cbe793832f1eb115160fa81d4865f011c79a80491e9e35bc6b6850109ee3d547af837f283211941968363005200ac19785450a8e152433182b7023e01d403781d12326102c2ec8629046e526a8d2c137234906560ca81aca7e710749f9531d8aa64c742a5549f8a6e07f4297549d87f60fd456e54558cd25152a24c4810cfe5124282549b8c3a18542df54998fba1c8a9a2c41909c24d12a4bc68b23915136a268826a92b0e7c25554938e2a1ce2917c4bb090248baa48c8270d4d523e344841d268518c699986c68c5f18c42d3862ea277144489d548d8976522e36191ad24f952263e8927ca90f45bc96754858d0612ec23d94838d86520698086a2a8ff1394371546da8da1812989c5e30a22157c989547d907e1ffc30247818d121e02a3dc6f10d7951e61c983e2a8ef159435154758fde1a8aa39d23110a247223b1c0c904c602749298762a8e3514c351546fa3921674171442d8ede1fbc40e8295085a1a9aa36c7ef101d51ae34c854aa8d315e42f98626a8cf17d490554658d4210ea381c8050e05518e9e691c8836b07f40da546184f21c02a2fc4bb24fa1f6442086c0a8bb46b4250545b8fc6140aa2cc20905c5515e0ca81d0a7ef4fdc42554558aca148aa29c7e9105151468a491c8a89f1ffc303544da2921b1aa25c6730d7951268af86c6a39f473c363544788424d723bbd2a503721fec3bb82aea88b12dc2628a8ea88708b40dd40fb823e03f407d86628e331e9438c5441841e072ca1fc5fb049550f6a1a86ee87af169c2da83d0879f0f5c2d683cea877041c16a877f0e4550e629d81bca86f04e40fa82b505bd50d6393810ca86700c406586ee9173175c2c447318f4a1cc244ac5f90dc5223e45c889505e2223aa18c501226150be06d8410a85b043400681baa857169c2da83d2a853120423a8a8095ef2bdc26884d715d12bde57b84d315cd50260729408a84f180c89c542586de1bf23afc69d023a1d7c8fe54238d3617ec0e7854c85870efc1e485be85770b0c32b82baa8431fe438153f981a64fe2a0fc19903615076230932aa837111c246541988ca0d72a0bc009013d502e03f940aa82b494c388541380de102a9e1c1072786043aa08c21d0175502e058940b0e21503e075814b021e1cac39b540d8286061aa05d253013d5026040809d280f052c39987048d9345248ba86c88583197c32982c0a80b18ec3219403a39250068b182e2a7ff07e40d853fd83f606c29fdc671098a1afa9fcc08f01514fde3f786a4a7eb1f3c41853f38d0611ec2688450a7e3163c8e45179a2f220829f7c701104d4fb631f82e2a7d703ac08653e98186030480253e7810e02c29f2c0cf018a3c8a9f1c1df03814f861bb8ea09c333a1470c853b1d614f7e06085778df61f742bb53dd8ba64f6e33886bca7b340248568501214d4f5e33c8b9aa7ab4c0435f53d38d0e47e48ef8818a7a3198423553cf841608ca9e6c7ef10954f2e01f803907a14f268e286c0a78f105c21f53c5820e4f0e38e8728a78317bc36753bf8ede0a529dec3ef18c93ba61468ee8a75f11d49d791f6a77707a437f53b98cce1afa9dbc67125cd4e5e2e69396a76b19fc36553b388ea120466953b1839e0b129d7c5050f421f7a9d6c27905554eae42788410d9a1b2c2c786330d854ea660f83ef18214e4633f9390a2e717bc8b953a7834e19dc29253a58c7e1b3a9d1c6710d7d208e34b85fd10454e86340881ca73f0a0c0e9539d834e0a4a533c5d114cd4e6e2e585d315294e6620c84a0a72f0cdc2935395872e17c41f45393881e128a9c8c6c3238a1b2a9c7c6990cc54e362cf849ea71719cc97353898bfa4d929c3c47708a54e1623b843aa7071a443428cd2a70319cc9bfd1550fa5299e2e98a66a6fb477c952537b8a221a3c40e519d8be246729bcc5550a994dde33986bea6eb164436153738e0220da9b8c37926df033c90cd219031d4db603c807509294dae34292f8a3ef105c8fb53698cce4b5a9b3c5990d8d4d9618186e2a62f105c98b536380de12529b0c67125ae46b43f9535f841209ec174535d873e132c258535b8ce211d435f88390a094d663e087ef103a10fc14586a6a6af0de40f787b78f6e100a9aac67f0cce4cea9a9c8490de21b0a9a8c5cb0cde1b0a9a7c41926894d36338868908ea4d2e9a08504a6931a4c2fc86daa68f19e440e53458ce24d0e25f933ba5c2455424f884926754d063f087df0de2452499fc6c30b1e1b1a99ed149093e4cee2cd86c68f870cdc2e68675082e10ec3e187bd25021e842918451267315541a4854aa66f1f6425053358df61f742b95333a38a1af2998c5fb0a954cbe0cc81aca65b1f14420532b86520d72994c4c725ae0fbc966d2cd10814c9e2e684750cea105c261833708760ecc3d587c2a64b1f3c403530d8cce1a0c97a847722960d243ea930d0a954c8e181923aa64340bc98fd02507ba3c9a98ec1f703a14c6e33892d6a6331e4402e531788ee114298ac6690a454c4e89d93118d464c3e3e38826a61b1fbc985c5550d454c2681b90250896) (ReplayFast.packedGroup 6 0x1a0c9c351978bb2465a06cc0d90151578e23b8cdcabc3175440252098bc64822aefc7ff0c11577620c83950949576e2f28606871356fc1c4833e86570cac19f55d98d0611dc35355d7827e0422aeac05106b600b2ae9c079092157462da84b2a2130d3c88455cf87d60f3aae6c7c7101550fe0e7943ea7631a6c9d855cb8abe33fa0e5c5fb0396067c0da854cab93106425255c7809a012c0c5549f867e527c2c5852e871356fc03c8389035a14c2ae2c5c90431570e35984191035455e29891570a6d4c4e3359312ab831f3c22b55bf8a6e527c0d655bd839e1a6ca1182bd0aaa0b1c35255bb8aaa181aadcd42322820e0c914832d096114962e5866f0a49532635a94c8ab6f081c95d522b8bf6508c0e78555245556d68a0953b284556ce0a884b2ab63081c12c8783257656b63ac8842a6674ccc8e455aba89648b4410545984f65162ad3c2cb0d0a1a92accc2012b3154962889524a6a717149a955a18b8a56aaa85c1e32a1504f609e8108a8bf134ca2f543b825a50ea97ac68325e94d6e262935aa57f014495f48038b8e200aa39c68b28e5564e2ed95a6ab0f0decac9556d8cfe55b2296c4d50a591dde3478776a80b1664a0252fb89a24bea974c41925d1554e13e95aca92f1784a4b5511825a5442a8cc0c52aa5028606480a0aa2f0314a8c551386ea545aa7ec1292a2553ee06a94faa81702fca05543983c650e2970c4bf25c14bf634092fca9a31a4cad054c7871a561aa2ac5c328a944ee2f4913aa8d3175ca3453e9818a4fa29f2c0d127c94b9634392e494cf1714533539b8b8a4e6a412c6871049207e091881e90331a1c40c423b83e608ea404c6b510111d860618267298e1d82a2bc1f128ad152606a94fc865f010c197437d86fa1522069c0d329a156be1c394ac912b1a4c44a51a386fa468aa39c2f128e646e2ad6c20905e20b8a9a9d353292d56ae9999496ab5348c442186be895f0e7c26584aeab4f15e4a3483c10a5d204e34a8812ab4b163c2cb9402ab471a6c2a955a189d62252922c38f0929486e8a081cf243507fe0ff9244ab3f07e40d6559d87161242acdc7970ff95666920858aab2f1a642a85595808a04a437e52c181aa02eca7e92c08167002c059559383de04d437e40038002000c0a55591844a53e2ac7c3c7081556361d3840aab171d9c3a0558981ae02ea8bfc20122fd561e31191a8ab0b035c20555838ba20e5426083b2a49309f4157924905c5560634a928aaaff0e4c1d9557d89021314353863d087555ee8e88608aaf3146c28c865d0ca6119cabbc37f06bd093e004810c8493093c2db8248aaeb17f42fc8aecaae714442ef880090a3214436644ab8842139425555718c9e0afa989c68d08ee4c4aab7c5c5289555b63338630aad7082c4164f579eae44641ee9108aad317cc2a5556789d21b7aab2c68308f6199c98955638dca4a2aab0d2532a61557e2eb8530aabb0ebcaadc07f017e027aa97c3272a5d55660c981baaaaf00dc1b886feaaab0e0403d5553810e5462aa8c031019e549e0929526aa9f0e9ca98554d88ca4caaaa5c7a500b955261d3809eaa8f180420455458102032c9399532aa870444aa0c73106a954fe1c1835eaa7b0e241a1553b87060d72a1ad435031d54e6a95810686530ca41be833eaa6f0f0c2055535870e1232a99c0cb075a027aa98c081013d54be1b58350aa5b01fc05f80b0aa571c7439e818ea84b1a5c36f4287809250920ccc199050d54a61d8809eaa4f011490c552590361fd42a1552384061622a90c38b0276117c246551f845a02baa8ec1f10329546e39f818eaa330f740585517864e14ec1a955158cce1af2932c4c524c908e611c82410b7d544e225810eaa230394146810681430854050550f808e1bee37d950d8efe0b52a85c04706de14ec37d95098e9e06faa83c035025201141bd93baaa0b0d8c1b28073004a02eaa81c1dd032606aaa80c411081653fe2ec83d4a9fb025411c80baa6570df4995517f81ba45faa7dc23d03a6008c05d54f9810e02ba3f4c7e90fe953de69d85011a8153d604991daa9e736e42808db4a9e3013402782c0a9131064a4454ef829e476aa76c5011ca153ae0608d62a9d3180c6ed54e78246038c08654db8ffe1f5aa6cd4d91cfe0dc4750528fa9b64a3c70454e58c42160a3bec6ff0d421df416c54e3818e5386040809ca9bf145c28e93fea9bb04fc24a54db83d2078c6fa54d986f20dd473b54d7818e033c69d54d587960d12a69cea10a023ac2a68c08f017538367068e3903be3872706c1ed03c63832a55c38129553a76a688e9109ee3a72a68c50109f23ab2a67cd870a02360aa66c14107021252a65c72d021d5326402878705d12e2e2ac8b8aa98f1c3c0575435a86a1ceaa62c5170a3a4ff2a61ce550d423aa2a60c5211ba552fe092810ea97b01240228da2a977194c32e85190a360d7c23654b99d8e3ad43508e5ea94752dc6f294a31bc152dea5b850109fe3aa2a5bce9709fa3a42a5ac5170a3a07f40d854b39d0210dc75a54b189a252be20e84a0a95b145c28d8342a957146428d845b06c152a6929809ca94f3ad475185011be152961e083850681528e27d8ddaa83300eca0c47699c12363c1468e5a84c71da413154a181b6102aa0cc0f30122476a7a5c38d0c4635be06e841091b7178433f91c88a5b1364613432f808a))) (q (q (ReplayFast.packedGroup 6 0x2dfab99c64d0a611f1628783370f8955ae2f7956aae63053408d8186ae5f02941d083d2ae2b01bcb8a4137826e047ab21c66b2c854eb616593aca8ab1fbc335850f28a95cb6ad29332a8a31064a2851b9906e16748ba91b8a8ab515440e538f8a324e3aa35c5fb28d55cae16595f8ae5317cc34c85790a955c8600d9720addf0b8c91686c2adab17ccb6a5451897e5bbc2c8859928a21b0ab93c76f05254f2e2ec93caad2f1b94b4b572584fa5bcaaead5d50aa5579e33595e6ae471714361572180c20422b8fc4e90dc55c760378274a6e7143c9b99350acf701340258182a77f4efc41e564188ee19acb20538f88424e3ab0dc2cb05e209f433f86b52cf65014b0d571b8ab2173c3f85719841251cab8bc1b90f0a1dd41545715822e59dab89d1e52d115c4609d9244ae1f0e4c99cc60526720f8a9c6c83d106e2074903938cae1b106497087c910521a1423b95f9053e114ab82c5112e095c2e2738151030e0c8c8ec85bd286e092ab84d2d5238a475ab83c69909ce108423884670a96045c92257058abe4fba404c55f1012496c95256d58bae5b52b81c38d08154d4e2f09352ae0313a490156ff89965a6ab7ec20b2da55bee8c6824aadf357bc41e56f78d2a59b2b7ad2392d0e212c2cc881ca8ab19ac2b29454ade708249ee922d05c55bc635a82092bc30e4caf052eb8cd64baab0cc1b92c315bbe357881b103a212441e93f0ad5f047434e864d0c9e5abab76c5ed0d8d5bae33f9212ad0f1acc363884b2d0e21229f7c66b082e4fbab74c5190b063b1ab21c4172c855b9e13d8296adcb0b1c19156418e021ef441396408fe3069c9d387f1052d5b8e2f9869b2d5548461379210adc31a0c925562d88ee105c33587c10fde58b422056df84f619fca01c2f30bde082ca01562dac5a57f2925c66b082e11dc380924aad5f5abc8e356dd85fa471ab6dc81d0faa127a92bc43f24ae127ab6cd1750fd512b627484ac895751fc2da84aaadaf084412856d58af218a2b69c5f107262002b68c1a70ed55b3e2fb86b90bb25402b66c2dd064558a61cb9628ad9709bc124525da4ba044ab64c1ef24315b1e2659494ad8b17bcab656c38bae14bab60c6612c020e8c25956bf907a1f0421f53f1a7e21b0ab5ec66b090a0b4c353415382a60e9425948258ab22092b5dc4e72d7305448b556038a22580ab5bc559274d150e2f38542a44708242e99222ad6b5aac41e56b38bf22254b58c4cf2d555abe23594cd08e15ab613d820b05d15aae3418477082e1f2c3f78451267257f2b54c27b26e6512a9ccd1ad27315a9eb1c883ca9f707cca7d56a583e609d2b51d39b0d855a8634b82ff2ac55a7e34e8421023a139c235569d89ca5792b00c2832c015a66b4c947ead3705448cf569982a216d4b49569789ca519ab4ac6950cc5467e273919ead27108427284b2ad2317f4a3fc69528fd5a3e2f79332ad1b1744ad5568b8372150ab44c4e124fd5a1e40e91e5271959f6358967cad0b137c9a756838bde4722b40c69b251159fe2f085c526655146a288836acf71e14b3d567da80a191c40e92312cf7212ca3754058b425012b3cc0ab046959de0c58187012602eaad4d5a9104159d6235846908460d7ab39c511072e580aaffc20922c257fab38c4e92cc559be34b830b2acd59b627586deacd710b441e56698d2e0c2c94556678af218aab32c4e92c1705442575501873e132c9ae921d084e10a4b0585bea79701b401f803900ce54049e55663861644f2b30c30b09d644f2b2fc4ff2149577e1fa85e32bbd584e07181232c25596eb2d8a3ea5bb4b74087565d8216114ab2dd3651431521e1fa84d3290e593aa30c68528c1593e25b964eacb317e42a553ef8d064fbcafe4347870e0d1ab29c4c32ca54d9634a85fd26c9595e2678894acab13ac371536589d64d92b29c3ef09a61f443f95651807e00f429b516fa2de1fcab27c4d324fd5936185811d09d6062aaf3c4172bcd592e20b9386ac931a8c2198522a8cb14442f48397100946de8db833728c9591e34d82bcac8b15e4a1153a18a224e828a3d1470a61590e23b9641abfa58b421d563f8ab231e2b1ec4c9097e31c2b1dc5b90cc5589e13e86712c4d58e633886af2c6f105caf75627882e589ab1ac10b036e0b12b19c5db07a158c62908338a73312fc9cc562f897e5722b16c555066214bab15c12d087d58a62f88804895b054425656278d2245a2a2ac6a308565152b12c5552845588e02780510aa55886b0d961f907a1afab0ec7290e6a0522b0dc68504f210b2b0cc5df0abe585e340853eac2b176c2975613a78a0432b08c0e5020d110e01980370885583e2af86810d4958362ed8532ab831a34288839709ba0d3cae085a4abdf1444af75297805200ac94b560b8422083c016560987e255fab03c3072761201e2e785228f8b10ec3e28806ac0b14442f48804ac0717a4400433b80560cecadf5601850a00b2affc14305d157f6335917aabf71a6c2a855f98cd657629c2c417270957ae33595eaabe7178caf955f7839e0af2787d117075a3c3a8bdc68322f557d619883eb079957ce1f88604abe3031c8be55ef8d1a20729bcc75d0ffe08bc30381b726f157b60db82c7057957ae28886812b8557a62fc86930a99579e23b843e885b19ac21655dd870e0cfa25ec4bd2bb957962fe830922790ea61d48608a70f) (ReplayFast.packedGroup 6 0x17641fe868504fa1ad4240978f091643249ea82ad09963a9cb20864d0ee705449ae42ad8cd63af4b0d82ad0b22167c9ed8837240e20445c042ad8cd6586c342827d0d6a207440d924b0fc61dcc4148033055a5e4c5c053d5a1920ff4bc2961b09025e3c24585d927aa33e42658ea72f114f56bc2961b09a25e1c288859f1a26127c2f987d52d561f043f786492c8543261fe961b09025e3c245827d0cd61a1435a93d509963a9c896881d063a20f486493fb2f054f56335961b0d0a09f435a979526e63394268938d2e1a1b0c2c893d4af2b586c342827d0d6a284c5078d0719f2143c40e881b0fc620a4bc9c4d12eb15e3eb0d83fd2f1d5e16b0d83fd2f0a5e4620b978f890219ac66e8ebd16ed5e368f28810af0b0ff4245866b0d0a09f435a978d103a587cbc2578d89021b9c75957858d6a09f4342961b090219ac40d9784af1701240228454af1319acb0d868504fa1ad4bafc81b10525e0cafc546d8f821fbcb21450ba8da4d421fec3fd0a165c1e18296988a17142c25a969b07f9142ebaf97070bae12041fe84e7084219acb0d868504fa1ad40a896c723b20e44bc0850b05963af43538cb7105e20a441387ab0eda2abc10485d52c060a4cb9e8d1303420cc4bb7c5790a65142e240866b0d0a2e7447288e916d24b5c2e883ef107e20f442087ab0fde1bccb9e916d0d4e142c199976eaf03586c6428ebd16b55d7e24083fd09ce1084335961b0d0a5b1cbc082cb1d7a1a9c6838c85196e20bc2e683372ebd5e065ce8b5b17122da49a885d1066e5dce41f975f8f565cf2a29c55925d6514c8fa546d8ab251b29b1c07326c55cf61f7957eae171ffc8f0570789021b9c1fe84e7084219acb0d81512d365b1c8ec84b5081216d4bb982ed05de5cf4b8385c51d7a5e045b48b5b157e20fcb8587ff2ebd5dce1fe815123b216d427384212d8e1024b4d84b509021b9c335961b04fa5dccb838ebd2de628dab83c4810d0a32145ce85c707f60b2c252911d218e344ca669706aee71204335973dac36346475e8b96894b177c2af84a4acdb1f8428155c3a45a4a528f0c5e323c1558e2ef86049cdf0bbc55f43fd87fa39bca3bc6951d1b0c14ab14e6f9cde13147464e6f87fa39bc335868509023a3475e94770b8a1b0c41e87ef23ea157ca338b78a933021ca0754778cd612047468ebd07fa39bc5bd546da60247d2746c3fd1cde33c47468b09261e33aca33c30529a14c3e342855f2c324c3c8fa4e8da6ca0ff2737c6950cd610647378481096e558c37282ed28ce133c9ea859f1d66127c22d87d5240e3a343e087ef0fbe0124bb953d58d0a19ac20c84b7090209f435a95c30e021dcc3f088290f7a0abcbb94e6f9cde19ac34284190d6a09f425f830509d622542408ebd27aa14442c886c3271a134c5b053d5883212fc40e87d5107a593c36185c516c539be18284eb26ca22549ea851119522c6c26982ef1cdd4f5624084190cd61a1413e86b52b86207441487d50d4e593cb9e52558d2a0c14b3644a5a8da47d21fed61b07fa129467c84c50902586c1fe84a519f219ac5c08ebd8d0a0b2c9ea86a6894b1804335868504fa1ad420c8481096e12949b98ebd0a2216442cf86c3107a20dc3e087ef240e10fc21d91f50d4e58bc1ba82cf059a0b2c0a285732932041a75ec66b0d0a106435a827d103a1e7e41e93fa894b586c75e43fd8cd6586c34283fd19e633e42e2848127b620f43f786a705962e021fec4470cd6586c342827d0d6a10643738481096e51dc1fe84cd074e1e7c2c8859f0a263af49ed883d106e1f043f79207087e10ec8fa86a7094a0dd419c82cf059605143c88725020d3af675e92072c9e32da75eca0f142612dc240866b0fbe209c92a97588f3f1ad413e86852c36120420c866b2b861c0441488370d4e0b2cbc393db0b8a2e5a1fec4b709021064335868504fa1ad475e912d2b861c0440e88290f7a1f548fa86a7088610fc21d964f059e0b3416593c306ea3f3c09d8547092a44441c58049064e448c1a8879f0f3a1e5c37783fd06710ab63428047008a23a416582aca52b09f494a57878cd6586c342827d2b865e1641486a72f070b2c5ce57818d864b542e28c7ea8ef1064335850f26e6570c68c882928ed5dfe2f18c9eaefb05440c253c381c64f0abbdc20b05c548262e39208aef3433c86384ff202d5dde32092c8aeeb15548fa577388865d62bb8c3fb0b8e1822bb7c2cf059a5db60639218aed7120428157698bda5782bb3c3f518f951e61f79478accf17ccb3357598d0a1a8c35386a10a0a140c06783792eb147762aa91dcaecb4d0428153f19052209c378914927e15d8eac5818eaec3136c62c42af808e0114157575f84a64822baec84922c2554abadc4892431569e33695a6aeb30b3c1669218aeaf190424e97558d6a08242e48804adeb09f435a84b709aa1064b7a54778cd251daba9c4db0a055d461fd8b4eae9f136c902574d819a4862ba5c47b0a055d261bd86fcae8f0c04125574589aa4b22b9fc727297d456626d9158ac3719acb0d973f28e728d410494730bda2d9aba1c4db07ea140aba0c5ed16c55cfe34291b8ae6b17bcb9a572d8602061a8dcc27d05e2569435e91b92e595cf61658b66ae7716b42da8628ae731a642fd854cae6f01c403782deae6b17b4579454f8be6153aa10c51128424a92b95ccbf2e56)) (q (ReplayFast.packedGroup 6 0x21043798c43174e303c49b89332eb1310e6228667046e30ac23d8c0f2d42307462184d7186b0fd42e2850310721b0a607c4c70976303cb328c34a84b0c2ca125449a29208dc61591d718394cd608a82dd057d483e33f86c6846f08dc62347a78aaa4e9a11bcc450f4e312460e84db046e24dc499867f0cce1b1c4258849109e1fbc37886f309021314a2491f50d4e140cba19351019e07bc09883f326691e9e27586950f4e1b94907569989764d42ac1c4d5269d3a6e13c867910352b4e36692e110911e9e2758305183a4d945698c43046e24dc49983f52e1a303c20485c70726311c2639699186a134c74d87a70fbe202cac1916d0a0e140c904860506ea032409981ed24313a6e3d686b309a6437c74d83e704562002b86d70d0b92295ab86cc47183a4f6c41b92072c9e30d426584aaa4170e7cb494237846e310c2f085e518924d9456942378bba08dc56985ef189213ac372920a846f4d9462485ed1839066e0f9819b046e0742a16c72b0e9a50b2b82c07f015d5c061c3803f009603540ff56e9a1623e1c21b90a0ad6f408481b84371ef10e26012802307115a769c581a72e4e20f2b39c41d09ba49f2b33d631106d5966292927b26a149ce93994e2a28f175cb6a8579228d590e2e796b6ac83145cb7456318d6659cab17c3752c615886b4e95b48677176c19d51978d72465aac8c0c32b21523e26a948e86b31b941ac55d38bae599a9c7c6b9271d4e5e33a93968a871a1c2a153a78b9e4e9aa87c04728794d663369358a8a700d4a8753d5872a12e41db52938b9e4e9c0d39292a70f1764314524b8ab234028f9caff16360d3c57950c9acee03540c5509184fa5c5c94a4ebd8272397608f802101750d66182970084e71a642f986290c4e152c139835908152d561c5840a9457106425f938d0d8616442ca881d0faa452a3b6c6932cb110be3ea87db103a48c42d082e887fb0a6435a827d0d0a0ff4515842f16aa0b2c3b682ad098613145ac4b5588ee105c3358e5c8edb28ac15683fd0cd61a1413e86b516aa122c24084b7098a3acc21784170e02209cafc82cb2cca2dfa217c48114560ff42458eb3055a1314335868504fa1ad45ba82cb0d4e20a43b6881b085e0a5272ed5f91052206c72e8eb31c9f0504ae982de96ab28ac15683fd0cd6586c342827d0d6a2d5420b847709161314759975e96df1644a254b55855a0ff4b0d84c519b928ae15683fd04fa1ad45b78b550dca499426184c518fa31a4b828a2b18ed331e26184c519092dbe5aa9665055a131425b848107fa122c335868504fa1ad45bf8cbf2e560b2c20b882927aa206a5aac2ad098a0ff4335961b0d0a09f435a8cdd173a105c23b82cb2bf220a440d848b27a91c962aa91e0855b1c9420b8cc708320ff45b58ebd16aa0ab433586850916120489684cb16a24b5c41e88410fde1bcc8fa8b6f16e22dec267932916b92dbe727855f26922dba75eccc716aa1c9420b82ad07fa19ac34286e516e212042e286c3107a21043f786f323ea157c5b790c91c9f133c28183f516b9331e5aa87250c8219ac35a82cb2c412d56392841708320ab41fe866b0d0a122c2408b55225a32fc5ba82cb0d4e20c426586f318d2393c66384cf0a060fbc6484b5589020ff42458725082e106420a82ad0cd61a143728cd5197e2dd45aa82cb0d4e20c426586f318d20fec2e38503094a133c8648cce998f17d4240868505324d2496c86db199e2bfc32494530372331c84885d723e6075a727cc690902122c66a83fb081244725aac4e919aa5b1c63483fb0812445a515c5f90d260c14b8f47258d0a12043358e4f14561644361883d0f961ad413e93730f82110c21f843b0e4a5e2c3f788410de63af41569759099e135c2888305112a2d82392c3fd0e4a1e462458eb28e4b1a1433585910d8620f43f786a30d4e0b3c1ba8837240e144c2cf8ebd055a0ff4372848b1d4e2dc439283a707f61024747472586722d443c884cb0e4a2dac08381452c5d28ae3358e4f09023af434286b504fa0ab41fe881d10361c043ea87e3107a1f2441487bd0d86110c2ca8a2b2f162044bac84cf16aa480e3728b7b860a480a5aac66b103a20f436185c525aa2decb328b54945719ac40e883d25ce28aa727c2ad07fa19ac342827d0d6a4e1c24086e509163acc727881d1036492c3f1882900661a9c16588e32f260c14b219202a70f0ab41fe866b0d0a12042458e4f270e143c288859f0a2659042fc8693060a225426796ab0faa1f8c40885030a0a033cb218829104e1efc3d0843f087611440958371031e1cec39e879d0f2e0d4c1f78338ac8713a4b95564189020ff4245866b055a393c9c38eb30a2259045c75387855a19ac342827d0d6a207440d924b0fc620a401986a705962e5447197052eb20c14b2b8b8e9c9f1a1413e86b516ea0b2c353882923ca206c288859f1d66393c6678317112a133c24f84e9197d43261828894970b157c2ac8b8488ab0c1491d42adac360ff4bc897850c020ff4335961b0d0a09f435a90c926e6120475e8b77055a14442c885130d8620f43e087cb0fde10fc21d86a70d460dd416685730fba0b3c3d18723020e038c9c3845509ae0d4a156c685055a432433586b504fa120440e883d25aa5e02864c3fd2c36432423b848b2f123acc5ce964185964f5618e8e4ea193586c66e42adaf0a) (q (ReplayFast.packedGroup 6 0x449488983dd1ebd406621094949ffb134c1f784c1897659b48f286f1259218dc2604f038bda483a77fc06100ca1252779c06100ca124268bc5f90d26588a68ac2090ba6599c9734d099de63c0c77f82b103ea0742677c4d909aa32ea669c97f12f600b25fecbfd189e136c60f4bfd860a2ff2656c15123b131ee27a901898973ff427c908697fb05447f18c2d163f135c60f4aa587be502a4fbc0512aa927d6262923682af312c68a93fb106e452486b8671098a055c68b86e7154a33bc669842113ee27d4b63815318f617449518b1f195a44d490f97e72472058c68482ed17fa5b040e791fc995b055c68b84db1959435e6698aa509ce33ba669cd1519a641fe4248fdf8de24fea3e2c67509861f12669c1571a2e334c8eb8cac9727135c1f784092231055e7ef8143154a33bc68a8157099e41fc669869524163f8c9c48b9318f60bb4b468b1ea0ff135c65641579a2a2a946778cad20fe2c7c2fe830328fe055cb388bfc82af334c6568fdf02862a94677938309d22a946778895095e342463d8157263541febf9830517fa0bbc7ef8143154a33bc7f184e919a62ff410e88951a120d3c0dc90d720fe0d9401581d8afe73f7c0a18aa519de0bfc7f18cd309d2574444a84271a120d94245847522113f8eb4985b528fd3f7e5528cef02a25fcc6568fdf154a33bc7f184089fbf2a9467797f71fbe32b426b8cd32d2616d4182947eafef32b45528cef07de31ec7f1c39f288e3f8c26b8cd29fc72a94677969319a6122c23a8fe2afe72a942748cee82af0d3c26b883d0f96055abcac3ef098e448a93ac397102249d4bf14aa5954a2e4c68a84bb0ba65e5425d938b106e174c62582092fe55fd6359945f0c8258a2bf9d207060a5fcaaf7c41d2bdd5fcebf988951a1258c465657f389d6334cb398cacaf2b5e5468b40b380ba1bf43d2871301660d4a117c5eb045d5fc610482f32fdf17bc42257eda40e190493e44c189824b52bf5c6550cc25fa617e933487d30e5cb3992d107d15f9e9028caca71f20d49c791d9074a5b02bf2c37f06c1490e18192428c7318e435e57e38d1a4702bf0c0ab07d15f7e34a9388ac771ae4b1d84b2acfb105c344967cafbb1a1c36757db8d1e42429a3c419268d5f6612c9208afaf02941ea46f7906e1b021ddc6f705d10ed61dd859507695ed628c85170b115006bda8836908b2114beb863928015f5e8e486331089525e1789496afab48ec0e957d38b8a1af2a37c68b28dd5f4631c82e8a5231a4c746422f85de4a540dc9291045d47062f491c0af9f107426f868926750246048802c8f17191431e82f30f160baa8b5c4e722d55f36240847519b549a69369268ae4f13e486d5717a45a5dea2b6c4d70ad94dce26884d7178515b620b868308ee1abc2e5929f098a4dcc41f883d10824a043e087cb0fde1bcc2b597272f16114cafe95f90ada0a6cb8b4237a8ce08dab85d70b17b55f2e5ff83fd18995c2e1fe8c308ad70cd42b58522a42b17d490a56fdae1620fa98ec5f3263958ae35a96fc890b1214b1586ac8a171a04262850aaf8f5f1c1e657c98b965232be3c16b07a15f162ef95ecaf874284290904caf8330041fe8c4ea62f1a0c98b57bf98aa0ff460357bd85fe2252bddc55523630d243b64835ad3e46c41c08834af73136c26c8c189033156440c57b79786586c60d5743860e5d0abd8d7b105a95ed68a491faaf67086c0648216af6315b4292c1e70a495ebebd28507019a031c10c57a581a2032c10c550daa1a1cba332c6650c9e5e92bd6cc232c362f323dcc7b908054cf6903933caf572ffcb0d8c4caf53593cbd3c40f26955e968e382c722a15e7e179979eaf47586c5e357a1862a18bab24c5cb0cfe156490f884d1096212494087ef0de259249a8579f841645cabcecaff28462f6a9e3c475278d5e6e17986ccac6b2b1c1788ad6a7db1b34365859d27d9115eb1a8456af33105cbcc53c581c6048c9e2579988ea10ea9d2c6b10bda0e4c4028787109a4e94171579788ea33628eac5c309920cdc8ea931aaf2b47a465656f58d165bd2b42c6892d095e4e2f086cca91b1064a46560987ea4f6c41c9166a3ab4754b045399a7324f6abc8c47521615e3e357850f097e58a441f9350af1310fc067978781ca54e60959538af0b20dc903964eaf071a2c8dc57818c9a5746b3884e92ba15d7e20e84dd291957b641e87ef107e1fe434086650c9e192429f95ed0d495d662749388ae8b17149ed44bd897a46b498d55f78c9e1924afb5743a762151c8a046218c421b9a30cc6190b7d5cae02480470a855c9e019803708895c5e282850302625c3606786faa5334a6438d52f5872e4bd2b48c5f704de18aaa24c45f09154fde34085c50abe520a9d5c38b1add4d2e2f684e10d8d4c9e33f93f72dd54a161f78393264d472e2628671090219fc9a54c4986065a42623d2ed03d607b43524c458972472c9d586cb0fb218f4ba24c439072141a615c3dd1f95303e8eb884f0de62e9e1f784d72509295e26c8689242524de245912c9267311c2628237185611d46238a57189208dc615868909b224dc4998ba70a0614140678c0f104e311433386a30d4e0de40f78c1d82624862607ca57289231225d3d3410cce311252bcc47174e174c52b4ba7988a199c11b8c2b181e1b0c5d384d718392e9e62282371856199c23d883d0fde) (ReplayFast.packedGroup 6 0x16ec12598251ce11d8e10a80810ec534362d4855525063432707c2092ddd2c764ee8e0f144a145c58a85b10b522b6c55f98272af237ec2aa8b1d062618a2c14c17b01fd609e58a81a71449609628c851d03ee0752c11c0c130436074057581f818253e4c0ec70f30371cec0c757479b3636b429d8da2ac7f16c42dd9746ab97069c6fc4e0f9c1e572c28c851d038608740ec963f1c3d383e28c851d038608740ec981b0372383ac0dd5cb0a3224caae5c5190a3a070c10e81d93036572c70f581b8a3214740e1821d03b2572c707c3131c1d572e10e81c30a320ff4ae556d985de58fe49981b915b54cd618e9334a94b387cb6c8e72963b145c28c8b1d1646155c58a5335ac7e4cd4a5255cb9a2230140dc8b26a66b58fc99a54a59a1a3b1a70bce171d05492ec0d8dd69a1b572c28b851902ae492c68653e1a7c20dec1bc8e90a7c34f847584ea18a2e146ca524e179d4214ec70b581b9b8a14ec6f558199bfa540c70845458a3214742a258178a32146c1af5811b0220554c0084c51421604626692653001603e69b8d41086e348abf9c91d13e606e445d57b19d8e3a042908e0aaed753046f554f59a0253d45cb4e6f9cde2d32b6cc2231c7958fe28c81c30406145c2c4807705bd55e69d396d928b152ce10197e685af34dc1d78e7683870b5ca59820303865f9c2d885a906360c7431654f18de24a7aa59c2d703864cd62d885a906366062503d4b31b2127866948dc9042a37023bcc38f2f690b5e16b93350ef2281c339865f0a2e1e0c41f883d25021fbc9d397f322f62782503c7790386281c99a89dd05ae194c32f85170a32341c5078a1330264e9c7048df91bee37043f594b9026203348ba8c5528b20bb415e921903ee0d9c2c44779973a4cd416b87789a8716e42d483d52c7a38cc70382151a85530e7108df9042a34caa5cc1e703d637da3bcc65f0ca60bf415e81b70a2e2e2433785191722174c14c929f173620fc41e868125021fe43f786a30d4a148c2a0853f22f6121c09a97b1064e17a43bc879d06a14cd6557851715361464551850b15594afe2d885a90c52278e1898e7093bb145c28e81b287870f0c1a046278a32146c23083608abb145c4ef981085af606c2aa81c30b6216a4313862b0aba15542d481c30b62189c31598170a2e0b5c68286670a3233fcc0d865f13ba10146518c7525ae20fc3d9882b13c1277695f86270a2e0b5c682981b0cbe277423d89e1adba33224eec1c30aaa16a42d886290a2e38bc4ee933513c5277628b851919fe158c2b089e113ba070c30086530cbe04846f080cd25da0c4c10e91f105794cd672885190a2e33fc2b1856113c2277405e8c1d1bc14afe28b82d71a0a146467f981b0ca6197c32c864b00f201d424a84812dba332495f8e85069e328a313c51705ae34144ef981b0aaa070c329865f04e209bc31391f1301e52e216bd81b05ae070c503c6530cbe09c413791f106220af2313c2c1027653c432985b10cbe16a4138826f248247c41c582bd0632189a16bd81b302e15540e185b10b5218ac16b855d8716194c32f82fd2dba4cd4249455b93e2156450442d7838615542d485b10c5653c414c85170a3655e401f838506820f041e182d70ab2530c28c815530110b5e28c8d11140e282c2ae855b05ae12ec0aa8cf685af39546a18ea91c6604d406482d6aaf3070c2aa85a90b6218aca78963f2af2282465a84c526a220dc903964f19ee132c0aa557987d61564abc84c526a22104379976aaaf3146465584cf09ae55e4668563f838615542d485b10c560fac28c963f253e131441f92810f560cdc9cb83b51c8e389473c82150d422ab2b1fd63f1905606e18d85550b52070c2d89819863a18a2c0bc5171a0e146468985591a350b06329865f0a32147415f823b05815306a608dc0b02b12e467c58139a0e069c5575811896a12ec0aa8ce4b01f0c6415e57d78b7216a4beb5809897633b20e1c1c32b9660220aac51d0a360552c06c28d1c09602e2ef85e3195560263739640b00f09ec14958059c1638f410a8d4cb007382c72f828d1b2154fe28c851b2a7d572e28c95ca82ab055490e55cbab9615942ab8d10ab97145c28c95cb1a09570620e95c0a9d337aca748dc8b003381c2908e7aa4e7374c69b8db3018e04ac93957ff8ab25902bfec5170a32160a0e1c5190a2e160c28b8d010a3234340e18157298a2e5c2ac8e0929eb069c55441c3a9ea070c1c083870a2e340428c8d0d0ca6197c17e96dd057a335c65881af069e37fc74585211ce953d628b8d010a32343432f81570ab23ac4b6e847b19ad4c4607c94f4838728044fe86530b6216ec32f81c3262247c417d82bf027601ec13680b704994c4628b8d010a323434329865f057a0c4c0ab85591d8d070e17e84730a2e340428c8d0d0ca6197c15e81b703862c8c2f581570d0219a42ac93110a7d5fee13c82a8aff34d8cbfbc38b08215fce5cd8aad274e3412bf3c38d2f695a365cd8b890ab22e42b36c0c72ccf04ac0c7562387161252923c38b248d55567fa8eed042a40328d6d1ad27f5525681e912309f244d2a48d03d225a1404891538389fe13f488e523980ce004491c52c98cfe135425b866b09024cf4a4852398176060a887c5d10cce157ca3e92d49eb7447c7ad83dd221d48de025804d2ef9483e7aa83e12209482e33393f6a1af))))) (q (q (q (ReplayFast.packedGroup 6 0x15945c54cff8fea391c28b851d051a2e460d98dfc922f374c48b80c71721245e3fa8e47025a245c0c745878a2e14640ed81ef03d639fc7128623071a161a48bc7f51c8e3474286873f01d237f43fa8e4729be38940f5812d0066145c28c851d0a3652d40d88e7f00f20a1c68a41ab90521a8a074c73f0ef61cf43a1871d025a00cc0f3828d020e0b6416a8007001a03a407386850cd61bf40d481ab0e02173c3f5856a8feb146448b831b1c4a374c09585bb0e7e1fd473f918f1d011fd618d8e2503da374c066812b0fea00cc6a186fc9723057c69b47f5808e1fd42a28e10922f0404019865d0cbe147428d8e7719fe245c70880471aea0c6c71281df1ba604ac7118e61172208946ae804b1c7237fc01c808f305200b26ffce39122e384418d8e2503be011c67f80331a6e37fc9394e398636389448b8e110066011c6ba81df1ba604ac73b8cff1c4639845c8822502ea35725c8ce77172233fc9764e2383be011c1118b9125d937fe28b851d042a4ff46fe455d81ca15726fac5b90b5205ac1e693f89b7f058c73d491799fe39dc0fa91f1122e03440628e25047a357267fc36719fd245e48b8545056a368409187f5053200cc37f872d29cd245e0fa91f1043a145c28e89170e5a1c546df8e25047a357405a83dd27fe39d46fe953f03d239fa6dfc1f50a2e14740f281b11bf9245e48b85449aeb39dc6acc0cf1ba5350e28c851b06ce33fca598e7f06de34561af8e7499ff145c28c8cfe9a1b02fcb824cffaa4653625c8c5170a32180430185831cfd245e15a829929ce36823fac047008a384415a8da08c4f189c73a47638a2e1464a728e808abb04ac083455783c20a8c0dd45418a32147410e822d03b23842291c0c1019a356217bc5590aae055a134c0332431070e28b851d038609a429181b31b7e08742a082f70f1a1cec2ae8df51bf62d346208a5f0fea0b240d38df71b8216ee066818e8abb15042918269053a1fd22a0cdbf0a4609a41769335038616c42dd8541036e092c18f89171a1a1d522a0c26905da36fc58e81c30b6216ec28c851d0a3637d40ea98251bf601e4035824d017200b41af8b91266a09a429181c31bea37ec2d88dbf0b760bb412685190a3a075403c851b06be2c7403580b9005a076c28b81b30aba37e42a08df71bfe370414f82c900920dbc0668d99243203c40198d748abb145cc09826905da36fc58e851b0a3a14640e18df503aa01ac2d885bb1bf6093405c802d043a06cc29193350ca6197432f864b029a1d8c6a180ff02fa046cb1d8cff30121a3c2ae929f034e20fc53c8a850ff2470267fc26905da36fc58e851b0a3a14640e18df503aa01ac2d885bb1bf6093405c802d029a197c32586530cba145cc0993350a4606cc10e87631a8603fc0be963b023619cc35f883f0ff233fc0d38aa314f22a1434791c099ff145c28c8cff1536328c68a8ce49a8736fc13482ed163a147428c81c303aa01ac6fd80790a2e06cc2dc85a902d205940aa94ad07aa350cc088a9a8ec7146428e81d503b637ecc1287691c7205943b14df59b7e09a417681c30b6216ec125831f122e343470e4dbf8a3a145c0d9852304d2070c28c81d91b7e37d471182ef304e39ba6dfc51d0a2e06cc2918269266a0a746fc8dbf0a32148cb6c82689c47146428e81c303b2145c0d9852304d237d47378e23034e297a711cc4105de2c525c8c52304d24cd428c8b9116d2388c72d8e8b053e0d3c6d6811b16ed388e28b85192d1936fec138abe963b16c42dd804b009e09423b1c5411b7e1d8c6a449e38c0e4744be949178b6216ec28b8519304a092c13785828feb297c28b8c41266a14740d995cb16991d5672d829d1c3915066fc8e09053a60946fa452383862cf40e185411596148c526820704a614645fd851717e64aec3aa879b2c8630122a0c52304de0c7c71145238a46070c28c8bfb122e246c28b8bf3266a1474603866f0fea30142ac86811cb638e44f181b703b2087494f8deb107e20f409880cd0ff21fbc623854106da1a8a3fac1c3180e14645fd851717e6155c4f187f50d0230124f1c5231c7209a417681c30b6216ec1258e1d04462b2a3fac1c30a322fec2ef851717e6155c0db853f29e21fd2291c1c3180e070c28b8bf30cde16c413482ed0b7660941258acb0a322fec2f585550a464a7c41f883d0ff21fbcbfe861f180a1a04351853f044638a42808dc88a47070c13482ed0a32147429181d9294a2b2a291c26905da070c2d885bb0b52092cc1286291c4509a60e18517163a2fcc603866f04d214645fd8c050ab21a0429185830c3e0c4c94f8dd11cce20f428094748a47070c28c8b1d17f6145c5f9855913c609a60e18519163a2fec28b8bf3180a1564b2081c30a2e2c745f98c050a322fec2ac8e430b6216a430092bf0c5a6094bf381db03fa398c0e1851717e619a428c8bfb0ab2245c48d93351c7a397c7058e1f1be23ad40668131180e172c94f883f2502148c1b99453034e09a2731c1c30a322c745fd86810a2e2fcc334855908e61a8c41486f1253e301a721c3111ce5388e0e1851917f6145c5f997ff18092c7658e8311063e39ca6fdc5190a3a07cc0ea4b1d963a4cd40e185190a3a146c180963f1c86388cabc81d5231a52e403c8dfb06be00d47318dd100920dbc098974caddf00ec28e851b012603cc01655798b62) (ReplayFast.packedGroup 6 0x3a7409983a7079634ec1a0955b02ee358a0d4c0a10a02002404885451d424f843b0887d02660b1c28b851b29aa0d140d48b8b1a760e9c698d5610df12e2e01a80311a6121f64ee84032979215e05080910a8a3a84a6946238122151428b851b29a9002604885450012028475085170a360d141e594f68353360c0ae8db48013028442b80910a8a3a849f0851729a62e2ca6781a91ca200241be8e84801307bc05080c70062024402482870e1200c437c871d0a2e147428d94ad068a01e41d3809f0012041c0d8980c8353028404885451d42534c5c594cf018e00c43298857007e197428c85011c961a840f783410ec23a0c143870908ea188ca568d6300ca01e498881a908da385c66647618ec202421a0c0a10122151475080c70a3253cc1a080810062145c28d82870e1221f25c5c0a1018e00c442b80910a8a3a8428b851b068a0df41d3815d29e6020404f870917160a1c74285011d052e2e5c581ef29d934c669694c51a652e2e0f781e91c9653147014721809a1c822a2c0910a8a2e2a68ec0cd018e34c268ac133024a369a5c5d4b70141277602480471c250f4e1e98e86922f245c04848578266187e0988e50848b033ca7541a98ca6197c28c851d03a6075412282be8147187c20840a19be206a404885170a36354ca9e85451bd62e2c6e081e9006a376c1bc80a32b5e378442b8dc901a20284aca91a51b29028616c8daf0e12277428b851b29aa0d1469483a70102028242bc0a32b5e37846ed8deb009600fc28c851d0a3616ec6e28857019634a4047802d01e236541908dcd05821a841518bf72346492a42bcb8b1b8216ec6e280a32b5e378416c8deb1bb60de40f48035009600fc28e851b10ae34a4047802d01c203c46ca81292a1e0a9c1518dd1062e373242bcdc5008e36bc6f58ddb06f237040f480350a2e146c04088570df2494c43ed5490689215ead78de1026a0c846e640a39bd6376c1bc8d711a3a34a406580a310ae04b40978dcd2e02378242bcb8b1b8216ec6e280471bd607a401a803f0a2e146c37c925310fa36bc42b953090fb16ec6e2804b0a3a146c0499311005a3654070950f054e05d46e840a39bb6347469480cb1ae237ac1bc8b8b1b8207a401a804b007e16c42d494e90c56278443e8d152622365409185170a36215c0514d1590fa34a46b88daf29c21c2437e812f1a29347628d8517068a376c1e589ddab5e27746f24d15ab5e37825c5cdeb298a37342a295af1bc21a84a6f85b10b5253a43158156835302445c581a899ff0bc40e14b9182464f0a5c5c5192346375c1ee85451bb506a604885190352468c6eb47bb829a53ba1a0d1a31d0506a604881a90681188e28b851b086a0d1474b83a70796556c69d4545870a52b21e1c5170a3215121a0c5170a36376c1c283c3068234a41d3940a8a8b188c9434403856a15120d4c09106d606a46f28b1d07d656bc6f88deb1bc2031402185170a360d141d383cb1a5200c403f809f0e121c34ac387bb1b9a100c19094e8963b145c28d953c87a73aa42258da8835302440d48daf02be12d41f585b90a2e16a428d83d306820e1c4eec4fb1bc106a625a85b907d600fc32e85a90a3a146c0a180870962277426384bb18b225bcb97802d01c206a4a8b49dd896a19742dc8143096212dc64e49178a2e146c1a24857874e0d123b0c51923450f0e28b851b070a0f0a3a2c2f303850276a0a809c8353524c0a54091812239e43a28e7b09fa374a079c6530cba0134028846c81231d8422381a90a3252ac22f8e75297a3684048804b009e35747088dd3024a030448b8e7f06de14ec0f188570dde03cc3938db301d6043a48bc0910a83018c03297b4812302446be87451cf6150409f85b90b524994b1183cc8feb131425b8cea8a8302446be803b0e8a0552079c1a9012235f401d86530cbe03cc16c814f02f2476c6ae8e61009e4ab458e8e110a820a9c448477f824a03aca1a47638e4e606a3b0cdd30e8a39ec0488d7d09fe13f473b87231cf11d1604881691af91d0e11387608e4704fcace472181e2476a313c17d08d90e0e30f8582835306a40488d7d0706161e1c594dc870739f473c84f71ba50b6602596ee85af146428d97e4835339dc73e84f91ba5024604887f51c8e07ac0f38e2529be37f2048c2d90fea391c09680911b42038c67f81071aea038c0228e770fea391c09680330a32146c38d87210e4e1bfc1b394d906d639d41b0844702220a6415198251c21024616c8e770fea391c0968033009a161c1c187211ab206a46ae80430df2494c4ee8dfd051a54440838db301c2024469b955b05ae36fa048c51d0a3600e404841a98a2e14745c883830e42189c71282d91cee35642c3804d0fea391c0968033051a54440838db3000e003498886f900721d0c69b82150351189e3fa8e4729be37f4a88816f1b650e0e16c8d75070516ee0f9823d23e10e0e16c8e770b0e1fd4723812d006616c42d486ff0092011c0218e751c2235742dd807907020e0c8f88e791cfe08f43508e250c56180c0ab45bb80660b6473b85870fea391c09686ff0092605c73a458786ce0ddc1b586271cf10b6648b8db301ca1fd4723812d19fe041c38e873d1ba60b642dd8e2485b31fd4a6f89171b660394723812d19fe041c391877f0e421d142c3851928760b6414c87631bf63a0473f98190c4a)) (q (ReplayFast.packedGroup 6 0x252a1c1c5d31c1d027603f80bf013a5c121a0c50f10021d4495d42d989aa233a16bc03d007e176c1c141ff83fe133c24a869d023a11acb3a86612c0d07fe0ff807b05ae0f0c26795e505b2258c271895085b307fc03d82d70786133caf282d90682133c271960b12d90f0e26795e512a6133c16c960b132d0d164d884db12cd0b5e0ff807b05ae0c1c00b803d007e133caf295b5068a26c44b389ab133a17b426484031342175c43696510a6626941e188cc880726ac26485ed07e2443c4d24345802e56d426795e50682138c4ba834513110f0e2aa95ed27150d1698d883d2c72248c13d88c885b30d1426f82d8868b0d144d843838b1614ca1a2c4e112cd0b5e26795e503fe01ec16b83450d620e0c4b3899b133a0e4c2e6886d0786580c3f592eb13490f0e10489288707133caf281ff00f613641a2c9b10683135c4c842d989ba264216bc0172b690b0624093f6848b09ec473423f809e01343308655058908ee027804b0b7a16d412841ff809601342678307031506fe193805d0f4a506c1a8414781aa5a92054c4c51869023e165936a80fb1384be4405980b243d41ee90f280b30f841ef90f080af19fc33893f10d4900360068165001a05ac0078d71001210e46f240558012378421b8d70801b003c04780c91b92051c054807d05ae003c00483310a2e14641c1800d053237ec6ca8de11bd6492c6eb844b1986537ca60400d811e02fc007800d0b76354a006c147070602a403e82d7001e015402c8057001206fc6f08dc52496375c193844b06aa550c3d1800d2a1106fe0078d9480fb194c32e807d08d902a604780a90716023c064800f017a372420886251be1051e04780a98196003c6ed408f801e34a203ec37f2975014e393810e801f016400480c701820d0404794d71a420e0c2dd8d491a5e046c69c83270a76003c69280a91a4e03ac029807d06aa1cc4a5f407d823634e4223844b0e463502029c08f018e003c692805929ae030469083410b7634bc1c18d49023634e429d805300120c9c02580bd0a32348c03e844b1a820e2c0ff94df1a660b04696828d05462cd2054c009023634e419382d902ee348c6a2844f00fb550440f400f818e023c1a094d7070635240608d210b7634bc08d8d390a76014c0259311001d014e00485170a3200f44e785211a59003e007803b0e42023c0638341018234842dd8d2f29ae0e0c6a4811b1a7214ec00494df1a5a148418886530b62145c28c8d35126605f405c86e30e8a2c32007c0c7011e349c1a080c11a4216ec69794d70706352408d8d390a76012c00486530b62145c28c94df1a5a148400789cf02f6476c69a893302fa04643718cff17d5003e04780c70682030469085bb1a5e34b40c9800929ae0e0c6a48d2301ca046c69c853b064e014c02c803700fa003c37687a50e7205f4a898355029613746a2408f80120cc40478df50489023e28e83410a2e4ffc06080090a320e0c0478d6b1aaa148408d8d5f0152359c0df804f1bf608ec11f84031ab6051c3508ca1069e0474662423f9ace002421b8d4f2832060a0dfc0c1011e02a408d8d5f00120d041c18d6b0a3a145c9ff8d550a42355c29d8147064235b20a3cd671ad6145c28c8d5b0d4233ea054c0c1011e046c6af800906820e0c6b5851d0a2e4ffc6aa8521007202f428c838b028e35440548d570a7627440ff82c11ab60a8c5f5414787160024060808f0236357c1938341070635ac28e851727fe35542908039017a013409d81ff00f6356c0f98d570a76051c3cc962f074e52820a3c19300b2015c3a787470fba06fca8182cb0ae902a60278dfb03fe0b02047c0a9009600e4047814d23b502a60258039011e476c1a085bb0706147428b93ff00a602f41a280bb043a08fc08d814701520c7c705414781c200242dc865d0cbe14646c980ff1b32366c6d1974702ce064c1939439126612c40a3874a8237146428d95768153002411f8521011e02f405d8341009600e48ed85bb0ca6197432f85170a32192c390817d023658ec9c482d7038602a46c58d77078635fa054c08f017a02ec10e80a88787322429d8cde81530024290808f0b76016405e816b01520e9c1e187990e9e10e470d8e87032650e21e1c009067210e41938e86847f0d0404780bd017608fc10e8345009600e48ed80e10b760e0c28e851727fe015402b8dad1c3a382473887211b1e3b1c1e181070e361d24aac83210ea90f0e28e851727fe0c6c3b44147801200dc28b851903261484375814719bd0e0e1c683c286fb0c9c1a84345811e012c01c91db0cba197c085816501fd0d0606680cf017a197432f85231a3a38a4025808f0072476c1a0810b068a38cc0b0816701fd0d1606680cf1c5200242198e2f071610e4a6e8d78868336740be8e3509ee13cc7178e330716563a0d4c1ed03de07a40d48e208123145c28c838280130244ad78091163a0022050c5170a3a38349ff928e8013028442b81e9001207b40d480910a8a3a8419094a6835353146fb40a18122145c1be86230352350405080910a8a3a8474e8e91019e4f847428917074e0d046dc95512a62369c382870f2a3205f46b3434182c615120d4c0090122151475080a1294e14040d480cd064238a20d4c0a1001202442a28ea127c21d8443e88570266145c28d81a900661be492983450122151475080a10a02) (q (ReplayFast.packedGroup 6 0x1d54353474b8e8a20f43f784b100261c6c333867f23ba1cc43a5820909621d1441b91750e721c6c009961b117a09ec1748143229219fc01e803f0a6a14cc32685ad0bae241cb7584cf096623e49a288f28e9722fc3a2883d0fde1ce400984b10e36199c33f87610e961a9a3b0c4b10e7201ac03482df0e8a20f4009871b0cce19fc358803f11d61d563b782cb04f210b414a84371c891d2e16588ea8e8f23fc1fe89308e73004c034806700d601b40ff8745106e452490f806b00d2019c03681ff0e36004c3a2883722923c0c39c87472c8a25d23a3c71b002601ac034806700da07fc3a2883722923c0c4b8474589621cc42e995150e351ce6035806900ce01b40ff80130e365bac781897a8e632194009871b2c36218c00984b10e36199c33f806900ce01ac03681ff0e621ce42f085c50c611ce625880130e3619fc9a78667007200fc433886f10f60e7c2ec83d107aa12041f584b52ec91cc6035806900ce01b40ff801309621c6c2e8956d0bda21a238dc881096219c4009806900ce01ac036871b03fe242c34591b912791c6e25885d30e36242c009868b096219c431885ed13011c6e25885d30ce2004c3588039007e0bec35e883f106e4a043ff9149243e27a4a11855511b24e9c4ea964502ae1784909922b0c0a18ec10285af0b7a0fac40083d113020e4c4ae44b1910a280c38d895f12862384009806900ce01ac036820904f612c40ff8731109245841748143002601ac034806700da07fc398884b0fde212433f86b10e7227b4bba94228e7319acaf593a1138610549ae47319e062622391c41925911c6e035806900ce01b438d81ff0026280c24084c30b76262238dc4b114051c2e02292de8ddb156c8e293688dd727b443988d50c4b069cb2c45bba2b2457c781458d87f651f22adc4db1e05148e26d85ed0c6111ae2af89ce8863143c92f42f9883a517a156c5c50d8109162e284308027004c443801314120f0c4738a110cd6174c12282ad13e2508cb22855513fa5f4c41f87ff23c22642156ca09007a00fc15685550abe14cc2eb89fc855b2844504866b00d601b429c82fb05f2162c2eb965114120ab4af685e913210be601e803f0a6a14cc2eb89fd2f8a5f4a122c01314120f0c4a588e704f628442e982450d6a19ac01e803f00d601b44ef850f034e1dac17c852313e216242ad868108d64172291c9df05f62824335806b00da508c2aa858d252609bcb7242f9ae361fc4b1289f0848b01ac034806700da004c1e181ff053228244a5821d00760c7412288e714220ab441f88410eae1bcc44382092de6174c24a8481098a1414bd782f90f1a1cec0c7812b05af04c47c542ad8f06221a009c523055a004c0a185fd00d2019c00b806b00da4d9416b81ff2ce256d42dd4623ac26114a2ddc6e50b761bac3118997135618944d046eb936e27b44f286258b8a4e62311d313069e27e497a89ba8b7719ac4c4897b12ea131416042d78b76148c00982d70dca12c448385c5086223ca2ddc523002601a403682990d0a0ff416b8447092211dc20b85fd0b76133c36984e9124624b4b2787d50f965aac228834f126916ee1868447002e01b444a893306c2248c26b91088a47148c00942d785ae4d9449442ad855a004e4118069002e01b424a80130b76111c1ae862307fa23cc31293231205189624085cc8c4701b400b844706ba12044918303247624d42e6c34f221916ee2dd92d3125116ee41182d787fa0b5a009c823121601a40338013002e01ac0368303230248ec34a918b13d20d8408f89a508ea26041a790831f8a0a9c86a42ad855a148e4c086e502ae280c2e29365134a10c626b9608865b11d4184c34f23650ab637282ac85af4d9447b42ad8cd601a40338039007e01ac03682ad12720ff448395e5061207fc34b8495090210c44fc852312b60b5c2ed91412ca2464c32783d124360cb2291c0130022005400b932919a510c61fe89070d6a19ac01d803f00d601b42c689d32846143c4f286810ab247d47cf90fb1fca439c414843105c2206a156c06900ce00e400b803f00d601b415687d5107a5d14291858b0b1a12c40ff91412c42464c4e184190fe612dc24f895f072258ca291c2ad107a5d143f1806900da1254240803b007e148c2b28f9f21f63f9421c84b100723c44040803f21f60874034806700d601b414c830903fe439c28195330e161e3c17c4523807a00fc25894230a4617042e4853310e1148e035806d13da276434084a505ae0fec4af42ad80d201b424a84810cd61f043f785450a4616ec2b285cd0d4e0ab4258c91107fa250a156c7ef0a8a17f426283030c460ab448184b111ed0ab615682cb117d188e26284810cd61a549c484cf015223cc15689228b9b1554240866b00ce00e401e803f00da1a7c342868311fe23dc29989110b5a176c20884c52afa5a4c2668f0f11e116ee240866b23ea19f434289112712131447984cf18691516340855f23e9148e240866b0a4615142aa942313d9151618495e522f61ab416389ed2282073c15d84651355148e035806900ce01b40ff83092bca120433585c5098a4f6c05488410de6140c1fd852322f61ab41638975284645040e795f70b1a0aecb2884650bb6254a291c06b00da15542b29423139e0b5c4ac44b1912a1a4cb58446b88621c02201c66729090f0e48c8a0907fa) (ReplayFast.packedGroup 6 0x9d403683a7081a004405d835f007200ec12c8755042a0054766403b8baa081c0338345002601ac13a85f1072601b41d3840d06be00ec01e8e2b1f0641247138291229e5784406883f0c121af44fc421f868a21ec10f8884802b004c01d8039002a00f476d8ef11df20a3411382251a111d561a289f90ba20d7c339806700da0e9c2068039007a00fc70090591de20ec496a88372c5624e2158c5c7044e08ac90496d31015087e2e3835f0d5e19cc35e83f10b8e17c41c9806700da0d141d3840d005e004400980bb06be0054035883f106e1ecc3ff86090c0a155415883e51ac20d24b69876d043e074c79742b187e2171c009803b002a00f4035822704420894b698e151cca360470081d105620a34724402f86be0d14017806700da28444fe89910ce6171420883f50eaa258c96b883f0ffe47843b08a088eab00bc50885c5002622dc2f28039007e0f3c25a9723107e1ffc3aa86088ec300bc00988b70aaa15944ef807d12c648243aac259110d1d1e17795aa87870a347f6435f805e239c18288d9068a235c009888b00ce005400b806b00da104446483f507862334275946703a623541af858b0abe1d7c84581b911790f0e4708345048a235a1a2c857005e00f401f834507865a844ef894b0bae1d84299965113e2155401796a114121a0414c886d0bd628443398747098a57b435f474785da20843c287ef005e47d450443c3868a215c0178069007a00fc03582df0e8e0f0c47f89111216246447585d70ec214cc357969704f6240c2aa88f70a224fba1e1c7a3059600bc034806d07861b9424a848121991d1e3aa82790f4619b43a347a3802622bc49e89d5252a496c3d147478d0a4af4009803d007e0ff43a38893125a175c3b08533126610642aa94208eab00bc47f89111216246447588f90bae1d84b2886730dca09ec4818649097e1064340928b05da45a21a2c51f10ca21bcb50891110c60d14478875510a521be432886d10ae00bc4a5820b110e00bc50885cb0e8a258c3aa89c92f1e2642436c02f002622dcb50888c90cb004c432889307fa22ba432c06b00d20a6416f885704f22194501893d252a22048ba96d090cb0a6401788651422252c2e592a92b55219634282cb10ca250c1779091252227b2432c6e5059600f494e85cb00260a6495395ab10c9215e01788e72d42236445e83fd117d214e0098911111a23e447988ff0ba6081cbc7422f841608ba235c80708d519de33b939c80b301647a38f4907b63d12403c5650ab227921a0c5cf06811bae1cb91bd2c9d0b662e48884805f0b6401788e1140619fc4a1856b84f6500a25ec2d32ed90b660178013116501f601e803f2c1900be338807d0b8a00bc16c92a310c90b66009885f005f12f414c82d90ce201f42e285e1002600bc4038853112608249ee8845107e20f417692810eae1ffc3b787ef111609ec42b825f04c21bac453856b034e4e9c2b38293251a0a5a375c013097a0b6401e803f0bb61bac29988af0aaa19fc33295fd113d215e009803d007e181c95d85552c1a229a403c2d90ce201f42e285e1007a00fc9118259117e1af4ad8883f12621ffc2ed95bb0a6512f6338807d100e215c9118259097a23aa42bc6710026224cbc1888c900f004c42f88630ce201f42f082f52b4112f616c807d0b8a178401c803f23f60bd442693530ffe12d4ae7860885b301f42e28013097a226416c891e897b01f44038a570026215c44f8893292e223408e82fd002648e40a18151097a228a42bc07d0b8a17841fd931b107e1ffc304825910ca01f42e282d985e60b62403c8490de25d123eec67f0d4d1e3e34484d90c610b6610597ee80fb0b6403e87dc868b23fc4318745117901f6009907f068a19fc34388af11b227a403e895d263620dc8ba87f112791d862eb878e80fb19c42ec878f1302275403e8755137d0d163b088070bde1b1c42b82f312460bf426786c50026019c8eb9677023a0d1242bc0132d0647242f6889a900f004c457855b11351d8640387611215201e485867f10921bc498d88f111e64d143aa88f88fe30bcc41047dd8ce221ec00988ab244624e216cc2d902ae586c49c47a3807a00fc2eb85330f1e155495289e885b3004c16c88af2c36224a3c7c03d007e5dba16cc2d90f1e47ec42486f12636213c3798039007e231446c839f0bb20f449e5848111920fac25a97528f1f47ec42486f10d161e0c440884b0fde19c48a942d985b226fcb0d892c85b31a2c009934511361a2c9a7867105ea514413c82d88f1b09e42184769a4261d2e8e297228e8b0cdc26481fe8e733dd47cc85011f391cc608e82ba8e37118424646eb807a00fc2ed85368963178430341ffa71649ec8ad40138e72004c258871b0cce01a4033806b00da1d2c0ff87452c9220dc8a48f030dd61554a1189748dd7004c258871b00d601a4033806d0e9607fc33f8745106e452436582ed107a1fbc41f92810e72199cb24850f0e621ac440386a3085610cc40e82772b7a1baa3a5c4b10e62004c38d874b27ba20dc8a487618ab623ca2b5c56b0fde082433f86b104f6069c95d96bd28aa5ecc6234755807200fc1cf84cb29fd1d2e38d87390962004c358867f0e62143c3a5961b117d1d2e3c182cb04f259aa39cc01309621c6c333867f0d6201a401f806b0e721d1441e87ef05be1d2c47f88d30596)))) (q (q (ReplayFast.packedGroup 6 0x29f44c4899709d22a1a4cbca7308aa287c54b847b23021a4c549841d1312133c2f48793069e29943dd915d07d60fd42aa9215152911564cb8a43131213ac2748a7d150e29cc4cd84551525266e0dc84b724e9265e34b82ff14e648ec54996a1152a2a5c92a956714fa2a1c1fa899188f61eea4c4c989284a290a4c4ca9716f64b6450f934915262a542af96190ff220bcad38a2e9073141c41c86c0930317acb45497b8cd645424bad16f259d25c616586850d4d25b62e383fb0c19259e2f2880092c719e413d967c92bf171c1fd95628e971d2c52b443184f610c24aec125031d256e33a8679170d2566063877e8e2b1c54a8d43a98b8e1ffc1d4880492a7032ca9849518cfe135436345bb89b616ea401c511069e200a4a5c0cf0d4e1a8c42993569287166c2cc96da927b03ac0a54939923e135499b452583de149249ac0eb0892043a498c2f3278124b61bf9584923f135442793b5123e1b342f68cb2923f135442793b5108212ec48f492986925f8248fd2050d961b34319858f0d8632ca48bc5e72fb91e2626787892f7a133c3c484d309a25a8417f8917194e322c6528ca90b8a047425d86670d862d84499883704f6082c8ba940d05d11e2648f84d309aa133c936811d184a0bf4a068b6904f6082c17487890fb224b449485952b9124b625d8cb6925330945b4827b05d248c4421944b196d248e8b2952c8afb071c2be9680923f134c26a8cab09a61354936899515ea2466183811d2282073c2fd93b106b6239c05c96d6922f55d489e491184b2576a06ec0dd1e964c1c208490b85461dfa43cc031006a00dc0198f7d1daa0f2c7bd43b98b8a4f2452b43b5806200d401b85d10d8220fc3d587570772168c10d83b510f1240e3398902876b00c401b83b4888719c425f8443265a5c8a47fc035006623fa483d13b23be475a481c03500665b9a1dac3fb0769110e20c844291ff1f043b784430c8a0a5a47cc2a32c251eee346834f0bd213741cb841d234e0f8a008c0110f751c86008872091ef0044923415580220552479c01113ed23c6008938e91d70044aea48e780225802470c0112d81236600896ce91af0044a8048d580225662469c01122fd09b6008826c919f0044920439d80220e72466c01123b523260089142918b00448cc402d802200b203dc01100f522fe0ef81eb20e522f6b1a82f505e62eaa437c86f104d22de35b96949167208cbea48af80220e2c91948ab874e2e4a2b6c66b0ad9229e3578a2a914717a4ae0489f8d664d1a3aac5d30ea91c56153871487d313741f4489b89aa311244cc6732d39224e338948c80fb0fc403e4069897201a2446c673300d1e2e2f7878a911719ac9c2483589ce20d2443c2ef2fb521a626c8868820f048c083437d86d20df2014c3810051051e11e8146910b0304a7c48818cd246da252c681094921f6359938c8397083c0e5487b8d625da2439c6732b5121c6359962890df19b4a30486d89aa4d0a434c4c52699041e071810690cf0eb4148400b8246038c227800b29952196378916104f6512c2cb82e290c7500496a485f896e13144e2485791ea55ac44e4853826604c43534807809e012c02682fb05760c8412447a389f640aa3c9d2db25a220aa3b0d745238a295a3aac2092fa21af238ac22303be50b229ec57d235511ae1c3941c888b00c469840e9825a031c07480f686a33c0478c86a11e25002e38a87930162002c1a8443d8b8617145f8440d86e200dc06781310df10f5e09f91ae8763031c0678f0c87571a7408e846c86c30d3c9f9435f80e601c42c5435d8d06178c1a7855f0a7a1fdc1f1434585764e7c15f42d98cfe1a1c6744291818e54c210fc5e30ffe1ecc1f8970e80fb0e4c2f183e280db089c112907c80d73cec79982231e8101a61fd92db09a2481c3ef974a80cf17241038259042d00fe01a93ba807b120423a8c2e8077111431b843c8073056c0c1402f8022013493c402988c214a40148360802f0a7ca73401587ba4452009cf6121de08b484b401180220d7c1a28067007200fc0368411002a004c4fc895b0ce60f3c25a8017005e274c2ed83d107220e7c4dd84d322961f6442086be805f00fc01c8011068a256c1e784b513f20d7cb2c81a710f5005e0368345005e0044009895b02ae005c2aa807d13a60a444034013802a019c0368345082200441af8013007200fc01e8a03115e257433985c5079e00ec2aa807d13aa56c4440403d802a019c036834508220044009806900d600f444c83f5092a120413a886704b2429201ec02f043e00f42aa806d068a005c03e846b05231db4a33835c843f171416c403d802a00441af803d12be478440686f12add00f61af866d002a019c0368345005e104401c803f079e0f5c01d91e1101e1fbc8bd95a713565984488403b896a5bf4361401580ce01b41a2802f082200441af8039007e26244bd8951130219cc2e283cf07ae12d4361883d0fde00548bd95a712ce598447940158aaa159403e897080230d14008897b07f621a4009801111360d144bd85e5131217441af86730d5e019c03683a7081a00e401f806b040e096413a8ef9213e389c1d883ab23dd00460088013068a22ac2f1835f11660fc442f85d10d5e0e4c033806d074e103401e8783107e131c3d587ff076e182410982151c022012008c21f07de019c1a2801300d6) (ReplayFast.packedGroup 6 0x3bb269bc0cf1a6d3496096812b02463eb2691cd251a4527f602589fc9a6b3f6477e8867214134b680b90211a5a3f4c817812d1a6935266a4912706de44126a4c37906d6445253eca7d018e033c77c4a7d9dce032c80240bf94fa3c8c05f8ee69a8f351c6a480cb018a3b226a4ceeb017e3c926a3c0c7019e03047664d45826204947b24d3da712034a69bc0c11ea934be9f493e51e6d34ae695965f215934ae28084fd214d29f606380c11d9518363ff860b8c1a163c30549e389fe42aa4ecc5c50cce278a4eac0c31e4923e62c58d1700f51df61b5910a8e57449c27f91368e371c6c27f850122551c6e89084fd22350ad6095952a827304e415a811e8e2b049438a452b81860324764411181c60442058d81d016103e607c811e851f0dec3be42698e7a59b2029c6b904d2014c147852b09ee13e46a28e931b0a059c0ae8381027e13342468d3d1b6e0e9c22384610522369438480eb0e5652fa295c28f00a609a474f8d8d0a023abc1c094dc851f014c134828f0a563a7c28094cd1d5d14ae27b84f9299a3a4a147c053051e396427c8e4c851f014c1478d4502d6058c27c8d3d018e1ae46a28db70a563524a98452b82564682147c28f00a63a7c280848b1d5d0a3e0298269088e14ac74f850109fe3abc75c84611b56038c095816b02c6351c6de8081021e503c5c88729051e494c43392e912a514ae22386b909ee13e46a28e9308c2369453e872924a605ac0b18d3d1b6e1334063954e80a709a469b8ddd1bd234bc2788de70a56014c065816b1a5518864ec89d48a570e04090852b0e36365a295c12329ba35ca029cde900a6365c230926a80a718841c08ddd0a56014c1bc92451bd9014e02288f91ae6059c0ae848d1a5636c4223943301d6014a47cc04500661bbc2d9c727091a111c40f452b8c42050409f8dcf1ae601146ee86b70b6616ac373831f0c5614ac5c8961311f2111c14c91951b8d14ae019828d1b8605ac0b18d2b1b6214ac69a8dd48c430e0435b84950282373c0f581ef1b9618846f64d518276124a6a2c4f909e63a626a1c049243109a66a186510cb61ae435b8269136e11c409d8d450929353e09d84949a930e9c26642699a8a350c69b86b71bd23a7c74484ff019e01241b58eb904d20c8472c81310c423b040f79219006600c46c681671a8d09a674f8e3704d24bfc72c42699d120dac02480cf0d7207ac09884cd074e09a46c6815d02ce36f42228d4684d304c40f580cf04d135166a185b31a6e1adc2d5838f1a8a18ac3734d45863e34da6a1c65b0ca2119c9358de91d3e14047574d3b89aa136c69cd7b7193534de7528df309f23b1269ac3712a8934ce223848a9a6316a42dc83d09a5f37a427a8de29a5b01240238ff89a4f349c69681ed03be41d2696cd2720d6078c84c4d2783c207bc0f5906e9a4b078c0f78ff69a473ffc0f090149a4323cc1c7933083a308f40f981d09a3b055c684c3fb07ea317267fc69908d933ee26a939312a10aae16782ab02521a9a644d1412b6a4cac01595be80170f840054c459e7a0f748514b93a1ae0f7c1ed8f4e97173f3c21c8fc2971313aca124b8789a611ec3e8967292cf082c4b3494392865a1a31bc5d3040e1abc1cb85f1170e20143eb883f24fa18dc9734b878c8218d4a454b7ba38a4b9a5b0c3f50bc60e5c25d83e324425c8a58ec57110a6486243dc4db0bda1744104848f0d8218ec43d883e9537107497996728c7308242e9863905c52a6633991cc908b08244224a97a2ea452413e82f128dd2a562e997f095274df48fd4a878d660fec1ca8609101a4794bbb914e91ef012c47b4197832e06b21c6c1ef006604b4143412f825e04cc09a8f6e81b7036c1c2953681470e34051470d8f4a1c3253ec0e3297d29ee35796a894e701d4b8e4a6588ea295c26c917094ab415485c828d1f21290e288868d08ea105c4cec34f10361f248d94997932e267251ccf251ff608948024a2fa0c20a348624a2b84f609f459e4a1f943e135426c8a7a943f2a442688a84943314047f0499d933a297a508c259045d282661984d11879280e2808f9a93fb035403d49f99f1e3de47b58f7f12163d9a4fbd017219a1404863452b8a5606d24f8c5e12e8127b606a832293d3013402782ba93cb1f7c28241f7809e07dc03d4939883224e24efc5e50bc6177c57649d989aa13645b549d5970213445bb46758cea19e45c449d3a86244924e7c07300f209d24e4d3a913870fec1fa8c08937f3f647f086031fd526ee27c84f72239267650d82f51471265e4cb899c85531a2c15449b7a4da499a4d8c1852e5a02ea4d5c07900ea12324d2cb4504f22e8a4d0cbaf04f22d324ceca4d05de28924cbc2f305e2286222ac6732f050cb652a899d1532115454d8997065a2a1c26a89a1109229cc2ad8a9693434b8454c432d88aa2a6cb4d815114fa1a2426c8a7323ae212c4d087cb05e6287cadc832d152526864248865145d267654c8a97096a199c22a8a9b0d7e20dc8a4855b14e521ce179887293372194424499788aa2a6c5218a972c36295244fc89f0fa9115618284550dca2a6454b866713365a8c41f87ff27362a544cb8a7d14e647842af94671525265e22a86e515322a5c333899b152a11ec9058a93112a133c4cb499b898a2a624cbcc3514e52626268917b0c065d2a22ac9890d2a11548c08a1e9313)) (q (ReplayFast.packedGroup 6 0x38760f481ef1a4e06bc8234e13852209a692982689a8735246d7812b006603447098d431c2f13e48554e1389f2449a6a1c1ed0c06350c8824e118e761cf43939253282e043a6e0cda7088e26fc6e08dab824a35d60758d749b1b494c1484d85903e4934a984d838e761cf439392531b060a447d4881f1ed1360e7718edf1af303aca5f48e182a62382383c70701ed35de12c8a5e9abb34f475f48e78e761c9c7d1881f1f9d0afe47382be9a7b055493248f189ce23c2451c6b311450b5e09582d6927312dc49c4a2b8d6651924d0ca2b134124d609989349223172448848ff8cf223fa51cc5c523c10446091811093ab07ac6ae48eb8bca4de2242c66b090911160638444858319ac16048d78bbe443a395c6b911ad1b4634c88ea8b0f14ec3fa406b80d605042c3815b233e059418e9245092a0e2c1c383cf1b55161e03581410b0e491424a94cd06ce0e2c6d78da7006604ac6c284ff13c61cac88280cd03da350a2c3c31d00d7161c0b28d790da201ac8cf844713aa0c8c1808a3893ab40f47d18fe91b0a27546eb80e5248a063c09d873b2e7e3f3a51cca391c22278a51cce1120191b462c386011b0628e46bb86e70da234f26bcc5870c0235e26c1c6011b19275606680cf214d161e6c1806b233e384c2c38dab13aa04fc9224e1380d627543008313234a061c6c6c4eb0dcd28e60358a389b07161c4ea813f235e0f3a6bbc6e70d2a13ac6b5c3130dc5161e2c389d49acf1b0433896be9ac71a54b2a4a39862606724eac06b02d906760c1845f031101ae0ce806b02ea0c8a45bc6672fa506760a8815f00d627540ad806b017e34940ce903d1e2a3d746b590b2833b056c035844724ca0e9c0ce818b116e0c0470849239e2a3e8c7ae8fcf1246207a4eac171064522de70990b509e6403228dd09d1f760a7c84d419d82f20c8a0ccc0d72fed01ae035809302ee065434a938926c602ea0cac6010dcd01ae0ad8151062601aa059c1951ac501ae035845d08c6062a035d2771c2a2754300806b0c9e1b9c8e384eb2712225437185a70b6a5c5424a924500f20d9c1c38d8303ae0f340af8d8d24ca359c51c8d7680d749dc70a8601029a057c37386b709d64e24b2688952b8e062c3718011022e116428d942b116e125492295dd033206741b38d831ace02cc932806a816736344ea80b3147328e490c4e158c025fe2709cefb1f723cec7c2955b249a207a708d4451c1309647044e0f86de48626e3d0fd1b8e428249ec0871279382625b84c516110ebe1d78dfe9c033de421c90209bff3c9ca058eec9bfb4494a1390b49bf73d7ca058f169b6736cc7ae457586f215d251cca39044122f645e8dfb18a60bbc6024dfb917a2c9a6fbc5a70b5e092a570ca6304b22b826fad51d265e0af26f9d03f2016180c8154ded91ce591a6f4c66d22f5379e01992a09bc7473c3044ddd8b8617241964dd59baa44026edc38f23512e4e5c9920f21ad373e0f381e1208914ae6e79084817f14ac05f4dd7825604c47c74dd587c23d426e9c1970b7d074e0ea882303a50ebe776903d075e40ba6e8c0c1018e3b3a6e7c2a31f8d372e80b8fb10546400200ac015224d371e30190f69b8b03446d389bf1b62063c383c707052134be69790b6914f19c4453452b819a14aa6e1c12502623efa6e0cfd11f76180c7e54d2fa0e214ec85149d59a5e27526dfc2a7054642ea6decfc11f6a0a747df4db58e6a052a6d5c4cd1b5536cea058f149b633bf478c86031e1935fe4118d7e9b5f3e1c7d386031f3536b60f592189b5749946c2d1232166180c89b4a55860a0c8a32fd7c3216d01b6069816c80d752746c2806d00d6197c52a4da7a3224032297c5ad0a5d02661d080989b4b16a42dc83cc87ab16a42dc83d48cbf08b483640ff8cbe197407f413781e204da6d1c38706551b5e2fe86d72ced359e01b80311acd35b676b8eef051a3bd26b1cd631ada411c0f490989aef35dc8144201840227f2036c06d00d535161828186835719b440d81aa9a4b35146924da187020d8a356c8950bfa5794b7d46ab8d5618cc3564d9d841253226cdc5e1301536661fa8bca9b2f0fd45e64b85abca0c2c6bf4b838c022e142b28b829ab300cc6abc12b243128e609581311aad088609581311f1102ce6c68d59205a28e480790231e4a365c4ea8ffb006604b41b7853b0165084e10982210139067615b819d03b1146e08e851a9b1f363c7b843c39eda0f0c8014d97a0563c941f090229b271714a3e956e9b1f403c1468fee9b1b012402380431e593586019803700623b6253ec1ad283e3582068ca7d01a134966928f63024e3dba6c2c3f52ea1360e0ed81d71a4d358e6b68d629acf359c77b4a7d819a29f2068ca7d01a203247754d81806600d40188ed493c35dac4f0832c9aff1a5c1a24d7d810e02c207fc0ff1199146e28d92969af30e2ca174d77a012180c81d4d55808a3552697c0cd1a5d35666ac8f7093ab27546974d758ec652fa6a2c12b1a8935ce092925d031d275606889d49adb07b40f281eb032a41426b5c07f01ee608439e82592951359e78486031e0d358e0ca8d5c9ac31474331419583b606546934d5d83ce07bc8254d5b806e48626accf6d0c063dda6abcf810c063e326aac049008e3eca6a9cee91dc9274e27c8501215d26ee4dd89d2851f07bc14742d7825e0b5a065c0cb019e) (q (ReplayFast.packedGroup 6 0x1e0f281eb117e54748274005800a001c0a54e478102021c7674743810e1d0a131c5ad0b6a18aa04cc2110131077e11181df04c516de2d785b70c55269682084f5205d25667e689591e250f3e1e789a49c8b19cc13d83ba9c8701bc2084e3d825238f2000c001243138f609a8fac9c7304c40928fbc9413033c3bf452d8a5a2822175c2f305d538de3388e289a575f040ab44fb9a564f6427d90049c6b0e7c20440dd81ba102227dc4fb200d38ce2af8932810b0dbc87f4083810a020c402471b8e3640b481d84fb206938be33f897a816303040584bdd98662f741fe8cda851f04d41474e2b824e3eba714c67f09025d921d0c5d30741389e1fe8bf899fb31dc9cb8cfc9c4b5efc68d4e2385ba0b6c03d4e15982a3204b0d8bbc9c03199c9c84dfb8cfe513435246698cd21a9227fcebf1d6a13f46f844ef89de13fa218c6b50861376e1fd84c314c9373e26184810b7536163d1949089e313c46c24da3a33648a231cd1610de218e227fc4ff1b4613dc27c911689ff40c481c84f5205113be27784fe9b97101c202807a9b6701dca094da3a23e14048944d85a07a44b427b91348f474e0c81b84fb205d13fe27f87a3206513c66c28da289df13bc27984f1204d13fe27e84ff223135f60608d7c9b63479ca474daf88ea3d5a6d3c4fd2161368e82084fd2261366e48f87d9094d361627784f3206d186e61183ef1829184e309861a87cb0fbc1f24d838b5a16d43164d7f9652496462a4b8589d6598408e85f91709358633f917283e70bfc91d8d7f057607cc19146998d324c726a7d0a92112088c86f494389aa12dc4a14307823a0c1c15d4d47a8b2458c9da49438832250a30dc61b0b7d34962e98d249a5b0e3c1c5862a9a4b08241dd4d23871e0e2c31749f980120dd41b48e8a93db09ec93096a1172926fe17e82db0645248eaa5837c90a348c4428490b8832495a41cc5d1098e0fbc41c4879897e161a419c6b10d0e4c1490f4547896e151a3dcc41924e2593a3afd1ad2c9d161e8f386bf106e481c8a4883288bb599c1b887b888b34cf43ef43cf84fa09ec59943afa2c624c21d0c5cb06590e362f685d5041251649d292310c764b121c0c4d50976140a087cc4d05e62c82065c4b719e101ae1d080ba807301ac6d7831b063e00e406593f90c02051c087845f02ee139c26692651f9e40f48678fe921260ec4485410f9b5e00e4065806b06220c7c08788e7030d043e03583112e62575c18d831f27f218040a389ed0096116409d846102de05b426695b302a6368c05d8d6104da0d9c1c7810f08020e32087d08d1a8e078c89340cb807236bc0358311063e111c93b819d02a2057c0b1815b0e6e117c9328f5d2222448c1ee8922807301ac18f83110072495418d89ed1b5e18040a3845d00f20e041c7838704ea5ce46cd806b075e0c7c18d84472dfe1d7c22f80cb02d605942c38d25080221e46d840cb874e0f3c0b48d251b06032c1fa89f9137e599c39d810f0f3a3f1ca978fc28ebf01ac188831f0636094cb98875f2bae1cdc25a816b1ac2353c065838d871a3bb47bc8d231a590e366eb818f09f23e9439f90d122260e3489c4d4fa18e438c8928dc5211a0a749578c0688bb01ac6d7831f007211740bb88e782c61cdea4a8737205e13cc892473789e213fc820445d80d636bc18880391a9e117c22e845b0c0201ac0a38d5506365bfc18f84471b0a05ac0b280d31a4a09042a98ddb1a92161cbbc84010e6e567c0c888791ef240948008dcb208600cca854879831e13fc47347379a4a1cdc6e784ff10f248622c3d123220a42342c391269b0b01ac18f831b074e53743008147088e34946c180cb13f226fcb33873b0e7a1c9c9298d849b0740bc6c183b1031d353e6a781869a8f4414817822100920ec490c43af82be058c1e740399b66116c22f83a700d60c4418f831b1b5e111c01c81831a4a057c0b18d471b4e063c817931f075d371e2e291d3055936ce6d98dc68dbf1a5436f4dc780d60c440c54db39b5e01ac188831f08c20e9c0c4815f02c62e4c1d78dfb09e636ca6e2c5c52af60ab26d8ce01207936be30093ab00d50eb6177893284d35f1c266406b80d6058c13486010dce0eb41c7924500ea519c2c5426980d605ac1d69245028236bc1c7806b29ba36c42738269099936c61d6924502820c8c18093631b5e01ac0c28db1099a37068ec83a5017536c61d6924502820e3c6d794dd04d136beb8883ac86ab0c9c1b483549b570dac90c4269874e34942238269201a3bb406489be84d309a47dd8efd1fb2031c6d54269819a09a4087818e84d303347b38fab1dc209a4a98410f8e761c9c40f810f1c2203ac7684da78e761cf439392531b4e556c7088f1e9b4f3b7440f8ee09b0b207c7d589531dc1350e3ce8354937f3de47768fd31b0a3ec239bcf79202e3ec47fa8dcb051a584a2a3c4d329110eb670a8d4300d61804711816b1b8204ec0b48547023a46bc24a80791b5e369c0958163137e03946d8808101a2133424b8dc51b8e052c1d6873705be449c863838d22093706300806b1b82388e37384cd062637f60b18fe29a8701ac0b58e250a8e01ac711845f02d237f46a18da69c4b01ac0b58e2300d637060b180d11b81388e30086e706261a54711845f02761b8c2d385b5235e5f1a711c6010dce13ac30086e70d2a0c4c37193630dad) (ReplayFast.packedGroup 6 0x37c2021c16900860c7c094804329be05ac074c3110ca616c436e81c30d6214346f88e5f1c1636440748d4c82530c6c021c1690a2e14740d9812900860dcc18e816b295627e400483310b62145c2d48d1513c2281c3158d2d0cb1281e1898009066216e42d486e7140e5fe4be34a078b62122ca3f84cc86e705ac6c3936d0c9504a6021838f26da5ed2021c0090662145c28e8a07025205ac6948d4102360c740d989e101660dcca5e817d00850dce1b98a7c9a8316c42d4862b04d213a43734129940e02441348497095205aca5a831d00aa357c6b88dcd0252350414694c29ae3533c6b84a0780120cc45034d5b9b2a002232cc659023652f253ec009006e35ea32cc00f1b3e356a325c6530cba196428b864b14f935ee90c812b026235ea6c3c0090662145c7164d5b9ab600226a0c00f299e5e1ca794d1f8a1a13dc68f8d871ca238140748d408253003ca67940929e500fe1b98129001a3aa47038ebb1b523a1c01f872d29f9373670285011c05372675d84fd1d61362e0048d8b086e3ab2694c00f1b9203246944d95886610e46c3426980120cc42dc85a904d1357ea7b8d2886e70dcc0044d159b2a52e40f28df882533454094461f9b9a187c6f040438092010c6af4e4d9d6e3a5c27c8de49c43493c75792629b9b04d40998dcc9b2b52e471041299bc204a46ca4e318a76267a716d7b1300a0cb2696c5b10b5234b26cfcd9f1b9a049c6ca4d9f824a04c46cf4dbb8bee4bda57dcafb19ad36de7829057042a42726b4c3dd1db13596871850121d11d0e3a18d650a0239340f58e2c9acb38c40f58e528e8735a42808e2d1cd236dc3a18d649ad338c46dd8e6d0e8635a230cc6671dd5184630886189e5f09c46e54dbd9b7a0a7c797476583d6099c3b282d49a5b117c6964e5988ea3962696cd2d1aa1286650c8fe686ff0dfc71c4dbfa10236fc7e04f4988f63be27a3c47517b13a1603b807905bd22ce17f82db0d2e22ca71cc3c7294122e631788b90c590dce1b483731d091df61bc83770ef938ae71e8e391c5640427a2c039091522ce45982c49e8319fca3186a69e77562c1334f379d8a30f2792cf2522393c363428f0c9e67079c0f790689e5f0a9c83b42bf8d3a0afa796c4db09aa326a792c60322653c8e5468259160d35de6bb8ada846717bc1194f199492296c510822f153d39fe73f8acc9c9339247894f1599ee134c65a4d83a88e47646c197032e753c4601b803520b53a665948e9915b1189e33f868b0c4d3c3e330846c9e1b1a045fd4dd58d3a0d12313c68717ed119e313846687bf0f7c6ea4ef79dee2df21efc3db07be3d32784c0d723253a2e08e82fd0315196e27a900685af196c233412fa04e1a84816412d85ae04bc09641d983b2075c0118071017538f60998e3c94533a2c6124a278d3a3c221e8ca2914660ff4513406b80d60f42096d011025a04c47b94a2d946e13545164f09823a4f448e34d31823634c25b0c4d316c13b4e56483fd15b12c362af85651619354e6a98ed29e0f59dc03993632ce9374e0da81fd0bb6374a780c14109193b0676096889df72e9c8c2882a86131a3418444578cc210541a7868d0f96470c22b49e5a67a279277ccef918ae0fec6464ef987ea4ef259ac93307fa2cd277bcb4507fa2cca77ac2090d6a580a777c4d707ea5d2a532c3f514c925c623d89709dd7157cb9191d11471100e8bd840310521654bc6489f913e49fa774d7bb22f53b9e2aa83490eda24ca772c1ef0df53b8e28186a307d61554b484ee18aaa508c5e4485185e62144bbd4edf84b2371276ec3ef2ecd28466288aab02ae2c946018a111a1d21f620e84d110f9257e2af895e9db719b44b84ed986d61eda57dca7f15f6335454a8c2c8a2730f42898be89d3b1a2474e4ed78d1a1a0c6884ed58ba62a2a768c6672e453b362e9919c84a3137435985e904a13a763458e9c9d97199c9eb4ec997a20ff465e4ec599ee0ff45f44ec18fb2213c7814ebf8b92096410382189d73326c1fe8bc2906714444194eb5ae163362757d2511afd03e60c580f903112ece1fe8bb29d4b199c3514e9d8cfe2f62737c67f0d1230ba1f4c4171d3909461a78511083a49f41f48e770fae02ac10287f91cde0942750c22d2729152e995854a9d3f51cc59d4e9d8d6a09ec33c91789d332b24b0d8b249d27586c5254e91af5a32ca445c33111152efe64183fd177d3a2e65a83fd179d3a267818e83a38a4ee2740c67f2d0539fe57a8af12c362b0a73ec41714f506ae13d81aa9cf75e8c6534e79ac56202a289d2951615115e22b97e2883f144c20f881c8c0b573430248eb8f0e17e447548d791ae24ca217c42f094d39de1cb91bd2ce539d62b293a684770e941d1823b0059087e2e3821e9ce709bc9089141039e24b41244e7185fa1a6c6fa442f8d6a10ba6fbc26f2fc644ec0db85551bee4a0a737c1b72fc5399e94f86bd0ba60cb2732c55f13b129ee3398a7a9cc7199ca4093b89cc31074a2e4e5ba86e0922410c69104fa20721d7c2f3075e2082175c93122c60baa4eac9d51c3a41440f290989cb3120464749599f9a40dc7f390e9219a0a7c4ac4e1d83da3872698c009066234c2065c4c50195392e2409796934b11d44d24e4380ee390a4d2c48118cd22fe4d288be943328647e94e499dda140478649a59376269245fc9bb206d16062c0857f00f5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bf484e80291e7a031c85b8125054e06f485895070e5a044c565844988923f642d9c177216906f6092909d1dfa031c10190b700e201e403a88c520e207ec0ed81bd1f0e16cc0c741bda09a00d402383d721420dd437f872d1596056c7ec407f9dfa0204063952902d242ca014c0c720e2011c85b807f045a547c389874d288606f414c82a70a7234bc7dd8029216204ccba44c6389e642ca62bd407013d302e6d390b2976713cc85a4b518716599c2d9c5b30e752c5e1bb836b06e22c3e85890a32142116c9954a0394063e82586c50121952b7e27c84f7218118161f59166886f17942af86052c31016602c8f1b086e3d5a569c20711451b762fe86dc87d3021c071873b0e7a1c3c39387330e3a53e440f8149020e1a441f44acb81d60a9c0864ac3844e608a543cf3505463c7a350c671150d158635090c686970d2c2b093d295631abc76642178ba62114ad682169537013495b4a87872e12fc48545938d1a164a381c5c72be5126e2f48511072e1ad42e982091b3a3bd4381883709364b9a53ec57925125474aaf4a638182033c1f34a6191e25a7c41a864f2e8528b62ef8e6489431a0c8fb86b30cd6105c8f287bf0942127c479827b0b3e206a250c41723ca1efc250849f2bce0234075961d29cd282623a84b70f9d27e6333867f2cfd27764ee8c6b18d22d4463389f910921bc43c18a6093f3156c62b49dd98d228245a88c0b289620fc3ff89f92d42315c77c8c651472178c30489dd15be096453049dd8aaa5a84632942313ba319a504c5d314c1281e17a868b2d1d27e65d98c6693cb12ec3e949e1883213544f249dd8abe318a37bd5a5152e1bda4e8c67f276a4f348fa457d8afa484417d8e731b960b741e94593869e144435a841d072e206ca9287030f5e3a842c941ab8d0206aa3e7c7d90de61f3ca5885050a06282490b491787ea151a479c4d1083a47dc23a84b72c2610fa470c5c52ebd23361fd83f518b121ee33993bf0f05214691d817f269121162e986bc8feb178c40042f78fea0bdc58b856516311fd65888b0d161d1fa613e8ab08f73199ca414779986e161c60f4721a37e0c2238ac15d03091c2e32782bc8db70d3c00846d797ce33d41fe8c3a8dab174c2e88a628c23184459346a590c62e82331ceb91835197634293ac8cb3179476f46538bc22b4a325cb2d07fa2d5a30fd75d122d184656d83fd1595024e04995888013002430846138012374a2dfc0090c2503ee00480fa8b7300248cb45b180124b0211cc009047116a6004949a8587002416140f5801203d22a0c0090b7d148600486628a3b174c2e88a6c8a331384760451789c25e9c93f450d9d92309a27fcacd15e20ff4561446da92e2f2a1f2d1c52f250e8e2f08dc6804b009401583a311910f56be5815687a709bc955437d8fd2590a1b9c2ed2dc90afe6798be32c3630da0d5c5110abe06aa155d1d12be509a633f86a483ab578c68d41c393d20afa0dfc5ef10a106c61c983e4835f12ec6d841a9896e1ee20aac66111c104a62aa8e1c808701dc021411b819a1c5207fc67f1e1903ce01b81be81d31a1415540e18b8e2a1a050c9e91bd9024636a86d6808701e4690401189ba2a6a007c4c710f500362e988448013002419885170a3214740078063009e01442a0800d249637ac4e881b129810036007806100c6019428e8011001a13f40d684950a82014402780090a2e14647028e190a422742006c00f01d2003401fc4471de50046007854100c2019402184951b9100362a0805113f20134006804f0082010c00480371b52386c7438ebb024a078c193853b1a861bba007c04300120cc401f800f1b4a0e2ca6e8043001e002419897d7007e36941c584950276004407f400f82aa010c6f2800f007e0024245936326da111c3bc809100f623cc1c58e871d2e39340248327289236a409280e1009200240218ebb06ea00dc1f7837d0f3a1bbc0f480a12a3a381a070c0431d763794007851d035a00241ba8043006e0cc4c008e07067207a498c40918012010c3bc8ebb06ea00dc28c851d024204fc0a0813b1b1239546d480e303de1c2c14c82a303aa386a01fc04300120cc4079812907aa00fc26284b71ab6506490e85170a3233d43fa855919c500fe0048331008604a428b94a301221474754811b1d0e012421b8d892fae233439080e1036600fa094c12902ab010c69e41298252010c28b8de51d5213dc0048481066e340c9b0815519c104a602194a31d52046c00486530cba269421b846d234a3622079c091008637246f540918086002419880f31b4a024427f40f3808603cc0488d5c81e7010ca5140e981e61504028804f009a010c28c8ebb1c363a1c1e98e3080ab017c0328410808705a402194df00aa05ac18f80e880ab0c6c021c0430252070c02a82691a2a05ac0d480090662145c4f085b90cba56cc2d485b10c56133469889f90cb20dcc09d962280ab145c0d481af1c1a192c134816b02c616e4021865d2b6613349b683a70c3e34c44fc89dd00aa00241988d8b301e13dc2228db886e7347c6c54269863a04a20e1c6530b6235ac37341a98252024402185b90cba56cc1344129825205ac6948009006e145c6f88ec71b22361c1ba81a9035e387c0238d568253010c09485b90cba52ccbf381fd2b6605ac2d886530db63b0cc019805145904a67618ea309f2) (ReplayFast.packedGroup 6 0x44e00b90b1201a04f47dd812501e23cf403a84490225036e00b90b1027a3eec0788f3d201a05d40c08fd9126a42d2014d00d1dfa031c39e813d02b9005e8068017215604f47dd812500521cf4067818e8053403400b89e3216600a40b3802924a603c479e900d002e42ac27c90b502ee0f5c69a40298e6a1c74929813d1f7603c479e900d002e42ac27c90b502ee3f6407584731f0e157433c80291dfa02044a9886725d2052a014d00d002e278c0b590b2802f403409e8fbb01e23cf401488f7027e05047c3909b0292427400b87270e7659b477e80db214205ac21c90b282933e1c0788f3d201a05d40c08fd9216a13cc8598149125a0e9c1e38e131df905260788f3d01ae04f47dd80292146113c40f8b910e5e0a343a7904d2a3a06b48388023032250442ab413da01a03c479e817d216a04f40788f3d201a05f485a8029027623dc70b40f181e23f64806814902f205c485a414981e23f640a48fbb02e642d4806817182c6318a0a4d00d024a05240788fd90182063c39e92530646056c0a0816302be3e1c5a890b31dfa557485541618ec6207a0a4c0f11fb240340b18c0a81e340340a48fbb024a050c055818501e203040b08305031e13b439d84970e6624f20b0c1491f76403409280c1088e35d20a4d1a5029103c60a481430156060c0788322829340340608f87056a3e1c806812b1afa40347c380c12cce05842f88f87201a04ac0a1961102e23eec0728087015638ec39d873d0e66494c0a4814b092e10640bd82ed0312133c0c98c452156548485896e9086a036c93e8efd0fae0a44b7894e283271194276932b10a23684b74417b810e3e1c072873b0e66052c1cb81610292082c39e92530be205c47dd900d1c7e38ec84e817f216a13e41f084992156428c859837f1dfa0a44a7185d5237651620b8cf87201a050c06080ab1c76042c0c182ed02e21cec39383e900e905c67c3900d0182599a09ec4f7216103c6078813c82c34034442870f0e7603040b096671f0d058680688850e1e1cec060900d234a05764ae8fba80eb04949f5405b8e22125c6da402980b65b94014405b80b642c403a8fd902f2403407bc4f72169016e03a8fd900b6057c77e405b80b600a44d584611f76049c02d89ab08b642d42308fbb088e403427c90ab018e01c403c80f72b1a384203ad36d00ea0e9c01490b1026a05c477e816102b905c6383900c82c30f2c0b396e882bb4034079c4fd216501d6038807900ea42d480684f902b901d603a80f31dfa403402d81db125a05f48558fbb162e554203ad00d01e63bf40638031005204c40ed832f24323cf4806807100f203dc6be873d24a6102c03a829081e705ac806807929420aca03ac3ed2155016e80690a3009200a40ed813101e63bf401880c700b636ac855405b80f2018c038807503b600a4851805b01e63bf406380310092104c0b090b70b0205c41b6836921620d1c8504171818e00c460e4161805204c402481db1c1d057620590aa81e705ac859805b00f252844f1405b80b603cc80690b309e613f44f190b52a4242c2079c05b2166428c8068bb300520b1c8598fbb024e03cc7ec815d1e7a0604191415d9f76057425b949882bb3eec223844b135642c2079d00d1f7600a4163807500f2302c07990b502ee05e479e851b0182506c6b940f398c6403202dd00d00b63bf401883a72146012401481db0262031c07990ab078242841b484451fb205746ab8f8681e7428c024836b088a50cc7ec870f01e654b427c85b31e7903ce8518c4507b616ca02dc3a72146012401482c703b60f1c1e590ab21420dc401b900d0262033c02d80f30dde413462283db0e9207f40f880d3216a41c4697821d030205f428d81c080b7428c193803706e2012401481db00ea01c403c8131019e103437787970e9258bc85b81f720e2064c0798c4501a6087402d40f380920dc401b81db0dde1e7403a80792a5e03ccbc8405b8052076c2ab81bb1f760a740bd909c805301d40388079213623140fd820320e2413485b8193201a00a402d8171215606f48518161074e0acc1e590a10cbe0c9c19c87990f2a1d3c3ce94392a2608740698c4482c342ac101805b03f64134038807900ea231483881610567278c859416183b605847ec82b30256059c7c342b3819e00d402386ef0e1e54649fc8f3c837b426c03c900d02e242ac27c8501216a42c422d8f0082e3426c101802900b640340fd904d006a01c403c8075118a41c402381db01b6428432f94a1285e38e41d383c90c024e1c859853d0bee034c79e80c102e255dc41d8325067213f43cb90b10df211840928fba82e342dc8518d2f064e15ccacd833880ff05647ec405ba16e0de41ba90ab01b64282014d09b201a01c403c8075118a41c40238203216e3bf4014805b00fe42d40bf81791f763f640b8837b06ea0dbc587417183b601c403c9551088a5634855407fa01a13dc9b690b080b7403402d8125026604ac7dd90b11f0e05fc0b882b302f603c41eb90b51fb204dc2948f3d2142111c8518d2f00fe0f8438683568053403477e81fb209a00d4038807900ea23148388193040642dc0ed909d00523cf40de8fbb02fa42d427b90b108d61bfc09591a51f0d11ae1ba836f214211ac85146ff818e41c40239218837b076c038807900ea231410181fb209a41c40c98035201a)) (q (ReplayFast.packedGroup 6 0xdfe1a382ed240a2124378837e86d30bb490288490de2212c3f785ed009600fc02881e306d20dfe502929f13ad0da633f837f0cce0da46fd437f80a2013c4ed866925fa15542a789ee868f0bb4902884d0ff201641a38a05078e19ac1bf43c785da0164a3489ef0696175c16392e510ba014402c804b007e01040269211116a02b49908dc324310d1e02c9469068e27ac17e89332c3624121a3c2ed240a21343fc834700b2012c01f80ad05da014402683c70aaa241c9e992a507ba3f2c6b99320878f0164188862e86ff17b4025803f00a237ec0f183698aaa5e821a3c2ed0bae17b402c921110c2003444b41e3a18e0f7485f41c185da26144c693b5109a212c42492810fde1bc40e0897328d225dc43585e705da003449341c18cfe01440279351038215542ac854f12ed07062e58ea508664c52089d21f240a25da088c34f0d1a17a41cb8041097649d4b3980110fae1f6423e84790f661fe442083e322764d441fa83f703c621642bb405983820164088811302ae0d1c27489c1130a17142678892868f044c373423f82a259ea089c11103821b9450689850bda21e44e08a0d1106091c4869719127d04460e0805900c2017c020801b0032007400f806300ca044c3738d1711f213a4275823f10b2334c4de8111134508fe0308065092608fc25a84bb0e36157c4dc423f8cce5c8c42086f3047e267c30c896a847f11ec777920b12ed044e0e0805906260d5c37284cf00c20144025804d00ca060c0a1815109da044c11f84950755044e3338051003a1a6407f8369022612ec1a3436980a2013c025894f11762474bf9899505de3cac83c83dd20f50d1e49788fb2ad62292089d15526fe0d1c497811311f50d5e027804b2d950d1e45d87d311490b0e4a788bb123a222413e85d30131070602c8a05068e018402f804f00960134031806513f61b9c68b86d911f227bc161855f1ea6422c7e490e1054e08b40e04347928e1b942678a152c362454159880713de22d4288921f1096213c3798347048f05441234347938a1f04179867f0d6a19ac42f848113c2106449c92cf26b25e2219fc9cd125e0bcc452433980a2013432b8f0e864b09ec0df42c387ea26320e0c915100e22d202cc059060a571a02cc33900b2070426e844700c201440258065067d0706030806503820c944da41c185860ce202cc059246e271202cc33900a2012c26281c100b20b0c4e6433f891a36ba02cc061003e0194265833f064a016426d84d7136901660328061091a0144025804d0e2a016219cc98d132a012c026833912d65a14bbe896e867301840328325892a2a6a161c051009a0184032849508d2012c26d8f57056b120423a89a68567014402782918be6568a123c2fd2cf5090eb5085f51a2e012c031826f06064bda115d2cd0d8107f62e8977327b507ee2f191e283ef134c93e41f18d1e26020e0c3df1eb506f62bc95e8837711ec268841d1db6395c437419389f2196a0c6c4811e8d0606ae186be82f709ec3f441758d2205c625d887c82cf512c9808eda82bb09f4177820b0bca20242af96190372050c3bb87fb02161bd4b3c818c82b7134496541598cf258da0a4c5f50b7104fe2f1839307e20f9a09ec5d10bda1abc26384db25ae20fc41b87ab0f6645248b692b5240a1b1c04e822b0c765b4a088c4bb072e204490387df0faa1fbc3e584dd083a199c341847b170e45ec22985050d4e033c1f981252d9103de105859281e72e64078c11116fa03cc078815702a22d941fa80f716ae1024bca902f1fc205ac7a2816907625e1c50140f782222df40a89447048a2dca078c11116fa2d2446e83591736054407880f716ad044e13e868b05d504460898b9b02222aec079830324762e349698b730bfa2d9425d91ff04a104465a4820b02262e6c07984bb24aa0c145b9923b171a17ac0888b39037249d45b2411182262e6c079925516e612ecb508b650222055a079c0f31691049e3e093c68237177c1fa963108dd03ce0798b98822317143598e770c6a2382079c11b01e62df437281570b8a044455d936516e60be45b2411181e62df425d82ad107e1714088411b81e62df45cd811390f22d92088cb6504165fd2079cb9911ba0544079966517361b9c5a480f791b22aec54a8a3281e72e6407981570dce5c1c5b9824516c903ce5cc8b570dca2e6c5a480f196ca003c51940db9aca407a04cd7170d7901fe0528098807f3c9c01f8f3f009e3cd40268f1f061e0c6c7a1811b002d00fe027804d1e3e2a1c01f80db01e201fc78e40f181b600fc027804d150e3cd40f08f1f024e03c40ac8f271e4254346bc40db803a018c06d81ad1e5103c6793803f009e01345438f1f1ba235ca06dc03f009a3c7c093828d1e3a05940ad81691e4e3b3c7908f5d1c8e35e4a0787290972363201fc0511e9e013478f844b007e3d6203fd3c5022100a602392f0802f40340788f3d002e42c4014807f1fb100a60788f3d01e642ac80680db1dfa031c0149253002e42c409e8fbb024a03ac14883a7125a428c3b194fc81e7005c85885012019036e0788f3d27f2005c858900d0a0242ac1e380f280ff05dc07b4029827a3eec80687290052036c40f8d7900fe3e1a06dc72901b6427409e8fbb02260a9c8388029002e42c480680f11e7a390422590a301a6090c123813f0a0242aa09fc2c31259) (q (ReplayFast.packedGroup 6 0x50c26786c502f20d5c025833f072e013c17984bb19f622c2027c04f1dfe225c19c82f523fa23ba025c013240a21248f2804113ca24ba020c2e5002500fe0a184cf002626340a88179138a0d5c4a38397116a0f1c3c58d9a803b004c025804d0306139c176830105fa016400e898d138a247c3ec885f2d110076005805f00ca1044028801d0d32139c26780130096044c01f884b1092213c3ba91e50de6010402a804b007e004c027804d2c36249c42a8933112e0d1c1a58a93015a3ed480085632a4d0106009800b07d6010442d89c1130a27ac49f88b1121a0e0443281b9152602b413e828f05510166005805f00ca10443008051003a1a6417684cf00260fac0278041009a0c6418b80a30226349c313884d1092213c3fc86f10de6006c02c885b138226144f588b1121a12ecb4c8381072e2a4c4c085071c7a1ed41b793de80b30bb42678013022621248f28059124e4a6c4974059a3ca133c009961b00ab23d494d88fa803724544a3961b140900568b886c68027002c02f80650816004c00a801b096e273200dc0552c15004e02a80150026002c1f5806100be0144027804d00ca283405189950822102c2a789f32c4611a424085470036132c4e64055802a2834267800b07d6285426284810a061f8437893b8803f12ec0c0401580261b9400a401b80a226d4779834f08ea441a00cc4c5220d004e009805f0016019420584110032132c71c8d1700c21254409801b00be002c032840b074e012c01f83eb056a151ca058f12803701444dc899912de11d42e640198032002c02f80650822263468b89ef00a2013c0269669102624544d7834f210a3f1c02e82a7061a436200cc00b00323bcc26282b52259006602f806510261042009c013001628344e683eb0902151c4ca401580aa002a009c00b00be019420584cb2dfe26d477989f51429002e009800b00b2280400d8019003a007c66985ed0029017602e88b480b3018c2f1801580b20dfc1618013002a133c025803f00a24c8469b8125031e1cec387872701620acc17e8301018a0a8c0f18315002e0894ac880af1176225c044882c818b04940c7873b0e4e1dfc6b9810d123a23bc448868901da0baa058c2a7049e547a031c05900260054267804b007e0144027804d132a178449380632cf6050c05888f513d2232c16389850cda4c9c2aa855f2bf625da058c2f1105a3f0480f820d024a02c2031c92705fa23d4b0d8984802b017c0288019009601345c98995124e571c4d882fd0602050c42b4013801601640278d170026005403192d9284a25dc44e88f503720c148404063802613ac2458051009a25ac1828d65261101764f781b91229005602c800b00260144025803f060a0aca009cd1700a2012c031806500ba03142c58013115a22a42af803f222a449c1ee889c8027018c68b8065018a162c00a8667009603dc009803f045a0b0a07bc2ed1a2e007402689e7127617ac177890913d259bc4599425171226f413b84cf134603dc4bf40c580ba22c400a893f05de0bb468b96f713d6261448689a7047e50944e084cf0221005600a898c8027345c009855f12ed004e176804f0096004a00aca0500c6345c032858b00ba017c13a89fb002a22a443b8259002d0056028804b0abe005401f405d85da345c028806300ca1b7434a858b00ba27ec4f7898d135e041c502405d80c6345c03282ed0dba162c34a80510096013c124825300ba031449d8933127e24ac083c55f25850316176804b009e092437084cf0dba1a5433e82531046345c06289eb134e08fc08889c0818b041c2f480c4820f241416182a706fd031633382ed1cca242443f827d093608fc4de405d92fe25dc5168984801701640e083690016015c9458697048623d444e82ef124d015e4ca805706ae227202bc2f3124d002e02c81c106d2002cac0806100ca25ac4c2849308f643a2005c369132a070402c90e300a24364025803f018a013c840804d1f820f5c1b4860100820074031805d28d25c847c980330246002c6b481dd035a415a005c05121b201347e0836b009600fc062800b21da015c38993e71fba131c44d90eb095226e454c88d080af17440268fc1024600cc027908100821c7c37e8029020e078433984c900ae1aec4f5405d803e01947ca905700ba0d0c869405d809e42040ee803500a24364025803f009a3f04020832700ba5c847c9405d86d60314091805d1ad219c43d291cd06a50f5e1b4898c878f0bcc4a3436980b20b0c025803f00a20704159822d06d20d5c45a437f809600fc028804d06fd0da60e0805906d10dfe6158fc686d30b0c025803f00a20acc1168b93099e0da41ab88a1047e2294b3d8897072e10744308143094e1f6c3ec923110821d521b4d5810586012c01f8051056608b41ab823f067e22ec8f688608567438c1ee90d881e31fc407841c180b20704028804b099e2e4c4c284cf00c201440268065092a12042348fcd221a113c4b541c183820acc1828a14868f24cc47781b9112d0b0e025803f00a2013c84283dd21190ace0e082ed060a2834333830105fa0b0a0e0c059009600fc176804f009a018c03281c1240a213442487f9068e0da41bf83d713b60f6c1ee8fcb211a0a8c48a82b30b120f1c4f743db80a2013c026852b1032245415989ee87af1bc43338e66878f156440c83dd224d) (ReplayFast.packedGroup 6 0x2e9400a8bb70ce211aa00ac01517be12ec5e283a123d10056262801488d72f14234c00f027900560a8839f2c16132cb7f935d178a133c5e9841514ca19c42f6868908ea2fb4224843b002a1764afa445987d61ce427c84f51ee5115e30786170a81099606182650e2e53e2140c41909aa12dc99e88270f7a19ac24083fd0e4647d41e6843f03de09ec140943a889f1a1c436444b907a212c99f44498f7a1f048a4883d267d1116b1e9815190901ae2ec806a80a3014480d8c7b203910e621c8c9909a2323221cc4d709a632ea21ac2f10c3d10ce2e98e44882720f43f7884109a21a0c23d8edb0f9d1046178827d0d161bda206c5532a761532201cdd724310fb6024804721090fa67108d7e87c31ad441043578cf20d5a1efc6b512cd07f626481fc87bb033400b41dd86da0772021c07300850f6e335895a87af0b0407941df808e077a1e9c65508ad0f363598942878f341c0ad8cf8878717641e6439d96b230541d78ae4873736f46df439987fa2d1a1c5c6490e150e065508a5d28463a4a1bfc67f05e63a0cb414045824a0112075c0cd1b5901160758045019e50f21bbd2530ff90dae1c58d5086d317b426d83e68557171c155931a866b1f5c109c3930bc6171c3d587b30ffe20141db92b5042607ea150c1fb0606202a136c725284507fe414826d104d056e25b851f0cea056c0ff91b5196d07fe25b815b2d320e5c25b84190a1e1acc5ce81f70fae1f543ed92810ede48c455785cf274e46742aa8b2903fe301c3c68b9d04f22abc62a8677054251620ffd4231a2628ac1048c5482b7106441b920702b607dc65b415b82b65e1453c415b906e481cb2785cb0a3e19d441e883722ea1dbc41f875708322da44c981a70c4a07fc19a8369184a10c41049459111a5ecc150815a86d31dbc14b827b18490d5e0828483087d0d4e0d3850f0ed6189444c869f0e010d2e35986ea868f521c61243038d660e5c3fa408b8b861b0c41e876f107e1d5c940827b034e08243128899070639d4bd982970ace15a4045421f87320e6c374415b8d3e07bc6f3408b8542379a026c08b02b6087c618804d060611ec6284303891630c44558c22809b1b94026421fafbe056e026808b02b61b94626415b82b6022c628415b82b60fec267808b12ea30ea0adc4e5009a1b4c267808b0bfa30c4611821f0fca2e9a045c04d0dca022c0ad93651859056e26383fb02b631240459759185e1a4c46b415b81164d946138c2f18324da48e883468117013404586e502ae0914610408b809a1b9418183a713921a0c2e8847b26d2131c19f87b91082307c2af86f31266595c281404da5b213a4026815b011630ec60d833f8cce11ec19f415b811601340ad834a8117308461c804d0f264c8c499404da5a630c402692d3185d013610e830325a64b6491d84cf126613a46139369106e481c26383a7009a0e5442086f3107e1ecc2e886af18323ff41f785e92c0a122428383e70116608a10fc5c70ffe087c71995f286970e9c30d8c2309722e1a1a1c7f710550cfe26b932886731b94921431995b2131456b831915b62acc11b8acf08f60d0c41e88410fde1bcc76d8ac12d422b547778acc86332b5c5598237159e11ec19f8ad5069624cc19c8ac11db60c64413434b95b208dc56784d920fe487a19fc237159e295c42486f12e8a2b6219cc237159e136456b83392dc6212a193c4bb228908de56c8ad7067e2b542e293db106e452411b832715b508de56b833f15aa13141608236868f12ec3338b610c323b9c51c433f867e0d1c568433f867e5a5c56d4347868e20dc903964f15990d1e25d834395ae199c9738a1a867f41fc19ccad7064f156c5664319a292475c5664315897e1b02175c5c707f61292172c4170a221a344ce42c38c9255c215ac4811e810ace33f8bba85530fd45d8425d970603ca070c5e507f60384281850704ba096c244848724310a9e31e849e8547593ca6d81fa851f460c48f402f840600ba02ac0552022403c27a901284db1e84250424f99de33cc2688cd681eb03d408442478cce5d7a121c151106908fe07b83d2844b082410b420d8ce61e3a064c0b701ed031e06480c7019a35b2064c3c30192354a0f1c50109ea37ca0eec37706f6440a0e0c5ef2f35064e13e82e282f312ec33384028017002c48c415580162982091c00b0af9009600580248227002c797411180161602083c00b1b9503de0058e22818b002c0aa40b1801622ba057c00b11e102b600588d88147002c39540898016235203dc00b11a50196005826c80c7002c467406180160e7202fc00b119100b6005802c80bb002c03d405993a6429202bc9d32151015656f8b0d2189014602890e50a02437a028c4f72e4d013e7e68fb10a023f2a026d4b109460e544ee404ba5b60fec3e8401da016064c802401ba8fa5452009c5e11bc5002e009801d056a006c025868900162704ac18a048017217c00583eb0026136401f84170d12140c3ef933d1389012e00e801300160fac4d38999083212dc33f804189aa1164281401b803a004c00583eb246e133c00d89a7007e26ba00dd237099e004c00583eb0d12091c11f82ed00361b2c42786f322cd00fe33884c51c510076028804d003a3bfc234401d8016017c0328411003a050c26780130d8a00fc0a881790096015c02089268097004c2f6801d007e)))) (q (q (ReplayFast.packedGroup 6 0x24cc61287030aaa508c5d78edb0291075e6198c550cce02a460b931b107e1ffc61297d914bd02a662a84cb2032133c0548c2482ff0d6c67f4141871e050402e41139f9e44b408e81171b0a13c481e817302fe05f423281331fd243ac1978f5d2222021c1b6903d1586005c7a591370226608c10e822d1ade424c1c294571e220304c119219043a08b40f4909328ae419a089d03d1586608c00b821d045a09c47a581130c3a424c13981d687330b7c191437b81ca4a64b08437588ea245a157c4f7210d02161bc837b010906f661284d71865066e13d86af1096212440e86f116dd040e0a4827b0d5e105c33c844708ea13149fd848b107a21040ac86f30206066c22a96270d2206041f082ed02e23acc75381bd1d8a132c5df8ba7196906f623a82af037a1b9464d824502ad06f6223848b037a5c7a157c5fd0bf22c620dec6930da6329c26b8eaa83374fec41e86af04f6056433c844717ee066c33e8e9d180a17e415781bd069f174c00c42af84f65bcc00c41bd85da1b8c2748bcb2ebe2f920cdd3fb107a210437984c508ea09ec35784170cf205c440e8be51d4e132c5dd8ba71795040e0a48679098a4fec41e87c1278e040cbcc841706ae23fc357827b0fde1f2c223848b08ea1a0c9ac917b2bf2107cbc585a10b223a9c1ba82d11c8a14540b58d3f1bbe0204af8414981e606f40a483fd16762cc40cd864b067e2cba0cdc14901e60ff459d82af033619340a481bd01e60ff459886830cd620f43e087cb11e61dcc77b419b81e605241fe81bd16620d3c0cd843c869f2cec2b68b2e8337066c2ec80f302920ff459d84c5037a2cc4a36883d055f4f741e8419b81e606f40a483fd16622cdc59d8245165d05260de8b4b168605245a382451681052615780f31696066c0a4834f167e4d841ac8ef6869f2d2c26280f3055e06f45a1847716561a14460819b0292599477b8b4125f62e1c97c86a1019e0fcc1668d58855f03cc0cd8149099e480a0dec0f3033605249b2869528ce3a34b838b351dee12dc0de83fd07324c3c18c41bd96760f5c59b419b81e619fc335819b169606f45a18477082e131443484d91c6e112422580cf2bce1f2ca9c80e308a506f60cd8b4b01e619fc36295831dee5bfc157419b833603cc74f961b0cfe19ac0de8ef7268a2cba0dece9f01e6586cb7f864b08d22cba0cdc6c501e60524b0d8b311d3e5a1477b80f32c362cc474f866b02a2066c59684af099e2cbc0d7c4c51d11066e0798e9f2c361324b848b2e82932d341fe8b3c827b0e5c9c5883f106e5fb45584019827a006409e9477002904f65268149147e066c5208a3d149619c409e419b949a1354525934f0cfe29220a4ca4d149605242be8a4c829329040d78a3c802b005400cc577148d005600c8a41002a292200cc5f5147e292c25d84d1147a29241cb847b09ba2914349930c802b28fc525801514760cfc51e4015947a28fc26b80150996006200ac5f5147e292c3498149002a5ad494f41498d2605242fa8a3f149615e40de819b2d5616dc3f18604803328fc5258a49067e28ec2ec847b148a20ec1a7848b003115f651e8a4b23ae213c37988490de2212c3e084d90ce2131460793db22ce5e6451d85c107d60cc41cf92e2827b292c09e96ff147515de51e8a4b0ce20914b2d8a3f0ae65c1c520457389765c8c41f87ff0f66171426983f5291645dc32088708ad3343c71389328acf054405145639e9234722a9c5531936134464740598016329a02bc68112f5007600e805709ee01622aec2090541012e25b847509a2012a228c47b0d061f344178ee908a1137e26f853c8aaf4e9c21e455389ae134c65e454f8a6214dc2bf832a889b29e45428efb15450abe5a68b411b9e2cfa11ac7212fc507c687490ed09ee407a077c8132cd203bc5ec8bcb06b24dcc5f284bb0c6e2922077c6af05de4a543c3878524621d743fc876f10860c1491d80f30ce6240c3c18a9f0eea09ec2f5820b03721a3c443822f26f64a940f89249046a0abc0f582c901de030c226836f25b9153626b8a428753081c3ab83a91d7d14f6178955322c61f9a295c41d0d06144499283608a531ac48a493670e0107fe26881fe8a3f418c1468f9c8a3758b414581588a0f19b4a3893a68907323c60c83fd1781053e2418a5280ff053c05c807e8a03002c644406d830e06248d2806c89e721342e4944e89cb0ff461b44dd8d1a1b6a23ec5c50d862104379883f0ffe0fd426b81fb23c230d428381ed06f611f4ba644a9af5634620c2c18519ce16c2097c12f201d10ce0268318881b073420643c9841210ca00dc5c500350efe0ab8a5907fa291a11cc3c9077e08e413a44a782561d8ca7344a38a0213e4301912e80af015c80544a184125d5c174449f83822bf224cc4b70a2e18ec1a544958d224c0ca584483ac36290223cc4d909b62b9a11dc23b23b111ce61d84d3184511ae7968f14887b2fc400ac01508d62f4c21e947717d911ae5f8846b002b00545f9446b88d62fc43578447087a2fb447e890108ea105c26286710dca2fbc24586831d660cb41d092e70f7220f442087c10fde4d643799799087e1a9c8b3850506e204ac0f7970c88d7135c5e2443d88d62fcc21e8bef060a2f141fa8473112a12945f5447388d62fcc5e28bef17e2199c27484eb17be23845e9446f8cfe0a02235cbf1002b) (ReplayFast.packedGroup 6 0x37fcaa6932080b70e9c1f784cd00b654b21e8c66d05a206943b843a988264ee21c7c4c50ce2112421f43778c6a4dd21b6c58d25ad0b9e432884927da48b4173434389aa136465f4233823a1a74745892908e1019e00680671e462aac078c671097e5c8c41b92072c9e29d2033c00d155608cc53480672e0e03c2119caab2dfe03c61558a7480cf00345568aab14424c6c41b917501e2296a006c067005222f41a185e101e60d84006823306310d86601971918a10d0e0148067117a172468d8b27180a314c13e867101310c0e6b788be85470c44189801680cf019c15186b10bca09642e480f306063afc1a182f304f60d1ca2c9405037e202c3c383a90c121d7455293ce868731443c1883722920d0c14991d718410d0e12c85e50b9231443c1883f0ffe182441b91490d62081c0e28933243e55cc1ec8c2086071d443ab8347107e1e0c62842a38052346c03382590b9208de079956f107e1ffc0fd8cb484671ac410385e504b217243c186732b6220fc99982170eae1d743ff863b0d0e069475f8233122218241d4834280cf0c640148b27164a178400682ed0412172407986731c8a050c3c78293023a061c5788029164e2c942e491eb160e139c3b08292805308dc10385e504b21724014853901e6019c0d381a5054655bc41f87570eba1ffc75f89110c125dc42aa85752bd21ff40db92532ab608c2151c305060600a42fc82590d2e1724b8f82a28687556c1bb857480cf03cc12c85c900ce1d5c3ac883f102e1e0c0fd8cb2805300a412c85c901e63144ab7883f0ffe07ec61040298052343c07986b5040e09642e4827b0cf232cc2a6811b05265c1c67a4029ae8a20fc3ab8ebf098a19641fd840107fe0fd441b9175107a1f043ae8259040e19c410b80350bca371c2e4860101e609ec722953128161c2411880291a3a0d5cb3284a119350c0e11b830306c20d0c33884c50302366432c42a399660a8c67a43618d260c0c11b82070b921804508836105de5c921b0c69505261a4c32a8bf717961ad426b82f910062f943b98bba86870c0c11b820704b217243008c0314220bbc47581928607308411b82590b9207ec40686f10b924f6c62842ab848a0a4a11bcaf1164a5d1412288370526481cb83964f160d07160e285e10bc6519c65a41c5906e45d48a485c90c021ffca3386e7007208dc10481c501e63914a2c814305da22f408e969f030611ac05582ab196a0d1c57842ab8ffe1ecc0fd83f507ce0e5c79141c5a2921724005830323c21554a3597390692071415581fa860711b465a42ab84a608248ba82ab180a0c043f6839927ae050c08b8b61030e139c67b42ab841245242e494970556003cb7f8bba846f172461081fb04b208dc0058c531756136c90042aba292525c5f283030c764d2a149ccd9185e0aac66d8a81152a2bf41ad81570bc25c645ec8343107e1ffc14994230aaa28e46474293999a14446178a810556336c1ad81570bc25d5464796f1072e27741498cbc86b7336454082ab19b630bc54a8afd0ba60d6c662866f253e5e0c41f8bd925020d8466686870a46323a1b0d4230f4e03ca1adc2ab19b630bc66c835b17b21154079435b8bae336454082ab19b630bc54a8afd0bee591466685e70d0e453465e856713ba003c64742ab99b20aac65e835b0dca055c2e280f3289620dc903964f191d0d6e66c8cbd097630bc1828c8f24760e5c6668a810ba63bd441b93b6855730bc66c86af05562bf410583052cca13a41ac8c8f13ba22540ab85d107264c6c6669573106d0aaeb328c8f19b227741ac815709d25d643248655055607f48ea95b30aaa0cc42978cc4868f082c17985ef0d910a4e1a188370526133cb054343a7f63362149c4cb19b6452490f8ccd02a2323c2f686c71d3a56e424f8c2e8427084c3f241dd80ca0c8a042c77d010a077488d424782ae2f8c1238bc884e7273c53984931ade36120ebc3432fc500262d785ad0b56508c004943e8297052c60b8c15182619fc333829304e6075c31842738296305c267827313ba138c604427384e62e7c17e96b9181a052c60b834709c230221a3cc0d0832305425f814b182e4d5460942938296305c2f68c0884e7302459f8c150ce6052c60b868b0a46075e2e98a4e8297052c606970713ba304c0a58c0d09d211ec90189dd1812135c4e48409091644620a5cc15029627746048c13097610740fb87d50f9605e49f983611dcd052e2759203182a304c3338c111812052c47089dc8297305433393650ae60c62046c16b19f24ae425a8b81187a2a44339878304f608242e9883d106e0e0c722876f05da075c00b8323058e21ec14980e50342079410a95551a9604ac1ee818f0e761d0439987670296023440082292efe099a0ebca9119f22e043c1883f0ffe174c0b1816904a60c6c0eb826f19e607ec64f41d7952233e43c1883f0eae30f41048253257633943398225034a06842e984b504f60e0c176883722ea20f43e587c10ffe271c4e58b0b0a26075c0888cf3139e29cc0a3865912220804398838b06f25e9429a84032a6a4bbc67b411181aa33e454885d3187a08242eb8cf703d2061c08e811519820444445853283d305f416182bb228e53ea0ebc1890306133c085811d1982592c67b40a9890230cc62a8667068e30f405481d7182e0c6498d84c9107e20f490587ff0fde)) (q (ReplayFast.packedGroup 6 0x55b403c405b899e094c02d808700f62aac52e8a350abe15ac1c08a2280f71784267805b0d8e21343ff82530b9207ec65985e1099e016c363884d0ffe094c2e481fb16ce094c26785e100b61b1c42687ff0b9207ec61182530bc2016c363884d0ffe021c2af85c903f615ac7488af3284632a2035c4cf04a61554035807b010f021cb75884d10961ffc3f784b10b922a0c6f48a34810f2aac1ee829280f717842e289d900f303cc106829280d7155426782530072139c7a580610f460e8a030c061155629dcb7583f50c1a2132030c5e10b9212c440591492dd61b1c6288cb319ea18ec2ae405f87f60fd462f405b8c7e1a2c34492b3186206fcbce404787f62772021cbff154e14f462640378a1e4aec3ac8646802b19bc00a402b9a3234043378aa929ea0894627401f8b8a17245574015834e0892000c31f062248ec010831b04a64954274800106725a848c4801505263c6400f839b021600ac6288d0f045e2c92015c5d300560c644998c3915a63082015c58501de2c1c58c88a315e1007e5d58c0301de2b1a00ac31f24aa000401084e9257a5a8418d8339062248ec267801f002a00ac5d68b3b179a2f9c9308bdb00522fe2015d2bd0cce174c422883d005600dc1e78bd102b22cca01bc845107a00dc5d08bc1165e09ecaf740378976174c17c8637158900ae5e38bd505f22f8200fc31f24aa0004188923b06360ce4b5091891d1a19f401084e904a600ac1cd813702fa00dc16582cf0086199c023893316f2007c55c4047808e0c6455b8ab502f6126c50b4047837208bc7bf8fd51e6a021c1bd404396962e3c1178abc806f48ec8c4839b02fa04dc79f901720ee3f6c85d8dd7045a607a015c173073500a6336852a80030c7c92a802b053200a4188923b0636010c10e918104d61924023807706ce122c02d94c701ba0e149638149000240dc9778e5927660aac7254001865e000479f90cd217a414c0608133285200dc0d2921880030cbc79982cb05920a4c02f80c10002608a02fc4751eb1016e14c923b1b0a27dc06d816302d205ac14e8183143204b408f805b303e009c0e98f34808f0c7c188923b24aa00a40158043043a0c6c6b781dd23520d8c0908d4909160cbc6c289f702c605a40b581831432392402d981f00625db40f78f6080870a6418f832f06360c4453989cf231209cc04484931ade0d8c1cd816302d205ac04289f71432036c0968e49053a016c018976d03de425a015c31f00520cbc01084e924aa0c4491d831b04a600ac0f98823022a05cc4e78089092635bc1b1808504e627dc50c816902d6016c50183b11ab2076c1f28f3280570064015804700862f6c6cb8bcd17f226445f340438b92199c4228a2d107e577c5e3402980420c7c92a8311063605dc0be81f3005209ac05c8042808f2ffc5eb85d3048d010e24581470736035435b818d12b2036411c816b1b0900ae0ab85c90526300c5f282f9179500a618f831b004205f40f99255028e0354188923b01a629cc4e7950504ea08046b78d5503b6124c715808507360064015802902ad00ae1a880b125dd008618f831100421b7c90192d9284a432407c8a7301aa3972010c31100420efc01583110042061c0c5831f02c6066439b402b862200840c3831f008d0086021831f004200ac023c16309e100ae1b588e68043010c18f83110312008409d88bf1c8609bc30a861d24de16c2010c3110312010c03d802b023e009c01080fd03a20c440c48043063e0c6c02f807906ce01ac0b58047136e03fcad94047a12a011c030405f81aa0c7c18d831103f100ae188818900f60354021831f0636017c01580230506051c05082bd033e195425981e103f3077405d41e1862206240218147063e0c6c03c836700d605ac1b289b707da01820cfc5bd0506008c0158189028e02840cf913f03f20fb44fe806b06ce05ac03089b701ff38d407f4061a1a2410484a8f1702620784058405f82320c440c4807b00860c7c02f8061081203fe24588be80bf010c18f805f09260c0a02fc3110312010c18f831b00f20d9c4e7823d0172017c4db90d1208242540358131008e07840b58f17016300c4bb6407b81aa09bc2a480bb012e0c7c021807b117e49bc2d4407b8086122a035c4f101621cda032c2d126dd018e08b81868087010c18f831100ca058c0b581870312045c06a807b04de018c07f88bf235e01ac26640ff880a133203dc31100ca058c0c48147030e047408b8043063e133407f88bf00f63c24acb82bf05ae09042ff42bf82c615240c440ff807211849228157057e34ac1ea959701fe560a16bc8bf077a0f1478485410ca20b5a032c31f09e201949d5873680cb0c44137806d062201941dfc26f2191019618f816309e204ecb118736808705440218311030d010e08e842102a212cc1cf83a506220c7c08b818901aa02ec13780651c6a22fc23180390086055c2548d2b153a19c41df80ff14ce148c2f38bc92e32307a07cd2552406509453980f887e330f425d8c5487cb1a5c6fa40bf82ee02fa1eec5e109e6295a1dbc6b10d124c1452b435587e20e4c41f88370f561ecc3ff91492afe0edc09f807d2412481490f82271a1a1c641aa4285a88256f4a1f81cf050a084436843d994b60b9c07943278fb6210c19343d787ca5d1202dce471b0a22fc8178f791dda3c9c07296b700b6) (q (ReplayFast.packedGroup 6 0x288417983d8802b09bc2c28271099e0c7c18d831104a6174c54a853d158e03cc00a87831c8a2c4441f883702861d5c8a481e9243e060c58c811d0055000600f867f006e1ac4009827104de000401084cf06360c44129805b00c208240358abd1d3209ec03d84e70d3a0474b9a8af316120b0c6ea839714fa0d04589407b8cfe1ac413784cf00f65cd4363407b84de2bfc1388253109a212c3ab92bb162600ac0ac8b1a80d719fc2b581c1037e0bcc74f884b0c8a09dc6b087cb238e06dc5ba82bb08f65972030ca35075e288a02dc05b00c213141bf4061899e06bc50e405b8cce19fc26785d3152a55b429185e700b6139cac18ae880b72a5455a8e7f15da00540158aea806f007c009802106360c44267826f063217bc01b84e700b631446118c3b0cfe5ea202dc05b0ba6294c43c8a5080b755b4021cc3923d6308201bc26f063217bc2678e6f0d8e212c3f7884d0eae1ac40218c51169630c401b847b1db62eb2021c26f063217bc2678e6f20fe1b1a01bc7ef0f9609bc18c8271099e094c6288a5d169630c4336820708f64aec3538c3f0bae00ac499964b0a36042c161401f803e004c13780010042133c1298ecb0086399c41f883d0eae016c0358037155a2a1451b832d0d0611ec13d843102e21054548877314da4ca4030403784a60004009826f003e010c7658e67107e1d5c035883722ea01ec94a805b107a1fbc01084cf006e03cc59e8b7722f65b8cb46403784a60004009826f003e010c7658e67107e1d5c035805b002a3414664847b091600da035ca5f169a3104adb831880b70004009826f003e010c765802104a601ac52f8b4d00b60c62035ce67107e0e8403d820b09ce0184bfa806a80f72afc5128015162901ae5488b81002a3392030ca7916d200546514043803e004c138826f0002008418d82531d96010c6298a5f169a0c644228207107a085c3f7805b18661a0c23d8edb0d4e2ebc144802b2c7224ca02dc4cf09ce309461e83f10279010e021801f00020084267805b09ce4fec53c92251521016e0108001002609bc00f83110086016c13d8ecb063e0c6c1298225108a34940d081a3107e20f441b88410f82481c3798757099e139c10485d304a608640408143098a5ebc03588930fe60514030406b99ee3b14046811109020674896405b899e28dc55f84e7098a2da431b8b80808700840008013003e3b2c267831f0636094c24597cd206e4334098804301e628dc47488e516ee174c1128683098a08ac0f393710f71010e18f848b062243a40008ecb0d5e09c4137831b04f600dc542899700564fec20b96f9154500de13d831b063e43341888253044a349414681431f4205948d28958803f000468d8481003d00ae2eb85790be61a6c7388042803f00040098c55173a09ec68d866d0d6a2abc1378b29040e09c401084cf063e0c6c1888253003e00ac22386830f2232dc712841727de0b9401b85551a26341c2f98e710d36175c021c54b0a6500ae68d866d18aa1ad4557826f1652081c13884cf04a633742738cb719f217c41cb83411a0e0e5c66e8e252ca612dc2a381a9023a321448580cf06620b0c6ea8dc32b2605845c5401f80022e7468d827104de008418f831b0622405c81b901f0596493c00f8cdd09ce117c22d83c72e52375200fc31f1a6640da009c00100420c7c12980130056007c0218d1b155e31545ce820904f60f4465b866d141e284c26783f503f6203c40688150fde1d4c37995c500b63374341847b22f61a9c284856f0979016e0fd880d23ca00e42738cf9054219047598def09fa07da021c001002600ac00f805b0086199cbe988410de620dc903883f0ffe1d5c000801f0042133c18f831b04a607ec6498a7909ce02a45b48c9f0412089472284bb2b8a068c04081452f5e01841d383fb12da1304204856080c3263c4c9809f0e0a087c8a5405b8002094c11b40438002004c01586672fa620f43f7883f0ffe1d5c3418253145a111c00f831f03f611ec8bd899314f2263c65586a70aaa15bc2b88c2516d20b4c1658209044a2f3cae2828d28465db413981691ef100ae010800104a6055c68c86671552313c0158225034234643338845107a1fbc658804319ae13b48bd833f0aaa31fc3b985db2e65010e6588d190ba6133c273889319e5004e01084cf06360c44009815700b601840218caf023a5b743988f03189a09dc0a38aa7109257fc0c1406182ae199c010805b09ce19fc00084cf00d6018443c8c1e80c3586c333867f00c22a7403584bb10f20dfc5e4807980162bba035cc991516174c2914061a43e179c424863125c23b5202dc15700b60084267800102ae199c0308a3116e227c42e9878e80c3055c0308a9d0cce19fc9fd883d106e1fbc8a48f030d8e323460f85ef22f6586c7708aee80c3487c42486f1098a4dda02dc0010042133c188804319aa2a9c6268b951a8e19b408784ed195e475c426884b0f661fbc8bd85552846342c41583d30ee631f2009c021099e0c7c18d825300d6016c01c84e700f2018403d867f2dd615bc2af857125de21343ff80130b92297451a83812dbe288a009c01303f60fac2008987131636140b4840280f717845558c51196633d42e4800d06c2082408d800b1a1d01e62f085c52ada03cc339956f0c6220fc34387ff03f629d40e28ca680b71784267805b0b8a) (ReplayFast.packedGroup 6 0x22a06dc2cb0375032e2688a08818312dc4f040b18d6a06aa051c6af1096212440e86f10b221af204fc4d526ee4b8441b8849240e0a9c363408f89760ea203cc2ff095500462f6848e801f004435784c5001e0c140ab80790902023c26788950182027c0518cbb17ae332cb3885110d0202c42da8b71107a4d6420a95b28147027c06080a301962f8a04fc09f0183003c182808f099e22540ab848100221abc24b841909a610e465285110d02032c5b18bc91d3620a476d408f82ae120400884c50ce20304970922f26c21f844148503019e036c342808f25f23a9442982cd06f203744be89790f6d037626292e10fc2140c06784190ce21abcb2786a129161f542c8881d04fe54e206dc0c1083201e400884c50ce2036c646948b0ba629fa06dc00f28ce055c00880c125c220a424084c501962f245fa8b370d42144434080570516227a065c00f01430c1405040c180f2003c182809f018232ec0508be28183003c0ab848100f2004433880a3191a4ca4b3289dc81475c1c007409f80f2003c0ab83fd013e5c1c616409f89ca055a03cc00f060a055c00884470146122c03c809f0182139423a8417098a19c435792fb25c2023c97c87c90fc2114c8b3829f0536033c73596e12f0e1252060c09f001e0c140ab807907fa111c2458475002219c435784e9183e225487289330a9a0a9411a409f82ae01e41fe8b1e80f3111c008800f060a131403c84cf08722ff426b80c1112a09ec65296a726ed01e6223800f0916028c23a841702ae004426286710d5e01e404f84e91d564d64b0f409f8196055c00884c50826027c64c40c189ae2d8a051c68302ad01e623a841700221314338807901464f1c06087c90c45030635786f106ee206a051c6af0f7a1f04380883d06ed01e623a841700221314338807901364f1c3de87c10f421f8c2299167024a03b40679434813711d4b0980e723ee54e43e580cf28b501e623a8505275e1f8cb098126801f004426286710136003c20b847509b221a4344838f2682112c8b387cb019e114c07180132a7209e4253401388961abc294881d106e0dda007c011013613143388079001e5bfc53380a30d16104400940a3814603645d440a380224fec41f87b3106e0d1c273842102a232b4b7f839101462bbc0aa8bc88147004433884db0bda11a41198bb8801f01e404d801127f620dc8a4867114fe05446168afb2f062f5c64684db001e487c4ee80c1153901e604d8011098a036c03c809b002219c406e841910da1a2c05140dd802213145f18411186d01e604d801127f620dc8a480dd068e01e426d8879243e2c140058a9c80f3326404d80110ce2106422780791539037600884c50ef1036e65d85871919036617e96ba8147004404d84c50b0e2f2204dcc4f019620dc9038b9704f60044262867115520e0c69282ed0286028c59181811802026c66b811d030e32c4273964f19e5026e06588410de6026c63f8ba71961026e55480d9002219c426280cb107a1f049e3810101462c8c5cb827b1a4a050c10485d310821bcc41f875713fe582c26584cf02da32c49ad91672f5e026c1f9821904aa356206cc0110ce2032c41e87c1098a5e649e384470412174c42086f3107e1d5c1278cf326b6459c44997af26c21172051c011172e2aa406584c501b22a7406d8cd7014633cc20981568147004433884c5019620f43e08b9704f62aa4692814301b22a7406d8cd7278e04042fd88410de632c45d38c7f0ee6132c05186610caa10a4213816d0bb6072c052802c81b7002c69540d980222e5c13d85d3019620dc903883d2c72335c658964f1dea33cc06ac3911959032e9fd80108163004426293b8813f1a0c26b8475082e131433886af0d7e4d6c41f883d0f661f043e59359087e47dc2cf859914c6129a008c011060a3464176809e811b133476e911e802331340088157011a519c9b28d0b164202845ff888705962e52050d36509d6495408e967700e20c745c2408d82ae31340468cf108de346204fc08d19e2247c3ec80cb2d1232ba046c0112e0e004465796ff18fa34646e7815680233354008809f1a3100460468c4d014233c46578cd509a21acc0ab868308ea2e544f6866d0a56342c008876d0aaa45ec504883080230d240658010814302345ff82ff014206dc66a8caf09d2225468581d72cca31f2050c08d17fe035468c82ff19aa11d40ab8b9501622c840508cf1195e135c06c8cae814319b466a808d17fe1a5c35980db04ee028465740db89a2107434182c5057a042c163845327ea5762050c08d17fe3354336852b1a1617e4af480a12b450366b3284e908123b740008d4e81ab335404fc09f19aa1a240588b21172a0ebc62640c1899656e2058cb9502ae19b40588d19011a2ffc17d8cd50dce136401082c72bb2209c8a48f03195d02c60468bff189a09ec35a8cd50d2e5d64657815719e219b42958d0b2282508c050c3490aaa4fcc9fa917a813f138c657408d85320f52044c73908b23e5c27b8f70810f30ec584856b16fd01ee26e8cb307fa308a035d7350d9d01860a88dc10311016e33f868906b500de372958080572e7474f8b4a80430004191401f826204d48194015911e005447682f31235005644782f505de2532009c523183d00060008037003e004c1378021099e0054592832501e5005613784cf002a))))) (q (q (q (ReplayFast.packedGroup 6 0x10fc13d809a832f19c4344841709b2004a01fc19702561314338814b05ce056414c88c7118603cc5a7867f007e472c4e8848127e20fcc1fb88531dca1a9a0cbc19713ba05640a5812b09aa136c1428c5b23f22124432824316a50a160ac814b0256002c62e8add1d02266c5a7419789b21a24095907f0d9505660a5812b02b21154b0d80f282b32cb4095867317620acc1a78522825738545ac829f0002320433f866d0542213442587f90fde056414e814505f60a1463b85e7023a0a941638307058606dca8e8a6b025614fc0cb8c72854b3204150884b0fde38ba14ec29d190219fc1ce4159853a320433f89dd073a320433f8b590cda11ec150884b0fde1a8c2aa814b04f61ac4a11815918ed0a8614e8c811e06317a14fc14b16b21b142f08c81032a19fc336856b15ca0bec01082c7053e0a746fd429f8aaa157ca118c76853b136c62f41b5822a040409a81b4803f000402a801d03d6007c976429b9e260854832426d80ca308a12dc0fd051207e400d40359ff60abc8444031806a00c477841bdaf7206f211ccf0b042a417a116d149152e47ec18c41ff88f207fc5938b01067e2ca20ffc47915e9078e0e292fe82230004088418d8c06094c1f581e3094640d20bcc4d709b62f720bac00f2dd905c609d818c808f59940cd83fb008e12d4684817105520bfc0cd83fb07ea317c2749671112a16d462d8cad045a482a0b8c19b1a120ff44e14047ad36066c4e1848b07f60fd40238c5f08ea105cba284c50ce23a9c41e83e105520bfc256415d811201546c78ff3051a13d47f8412b86fa2092045c7ef12e10196032804500960034045948707fa32a464884b703fe1512045c0450096392c032800d0a721a4c2fc808b02560a643c49487130e262c648866b096e5aac34187d50fc6203c40885030a0a16542cd81ff08020ffc58e860682570114032812b0019022e0228065001a022c095d487014103c61fa85e30f661ffc99c40a187fa2f32045c0650a721e2414c85f90d260114025800d096e521c648866b2d561f8c0ff898880cb0114025800d197e1b5c64e866b2626105c34b8ceb0bf2598c26784512d561ecc3ff87e31dde019454785c904da3822032c3f50bc607ec30585950aaa46c41f1404580960114032808b048a3b22045c00d0cce1714185848107ea131412284a5186a595c65c4065801a01141fe804b1786321c34b847706165d14262883d24165acc64b4045801a012c045866709763964768920b107a20dc42087c10fde481c37983fd0886106421f8045178225a464587890a0614148a583ff0b360194573812b26de096c2b889d880cb25a4a11855516ba121403286aa808b110c25d8ed110821bcc41b9207107a1f2c0bc868309a252bc8fb92fb0ae215bc02285028117521c006404b80960034a33808b0976521c05083fd05822f1a045d36528ce13ac34a830501160474783408b8ad23b4c0ae94871799012e9b29467001a120402585c52e8a131441f920b0ffe325c58181fb04b22a22025d467001a327467583f5094a1724547400d84a2012c64d82ab00964d940068a8c809709440259365001a03c2025c04b04a2171414982f9052610742e28ca7184214443468a7b097613442e28671062a4bec11c817104fa026a025c25128ce022c14e829302ea012c62e41758b8a0be2045d4670526094414d94670aa60a4c34982510b8a107425d867101e61b04a458c21130629d413d800d02e205d48c0830d01162f2c65081cf0bb6322418e838a853b519c14982510537091464d425199ea0944659946706ea0a4a13bcef51015094612885c91555094667a8cb307ea343c628829b164a17f4186936505261eec13b82508537343c2ef851104160d2a148cb272b56314a145c43707590a267698b248397025cac4809503950a0e72d818284ff19fc3428bae84ef13147254097812e562213ac3eb04e5091e123824084e7177c2af801a84e3199c3368b4a84df1a1c687426b801a2aaa131c61100ce35dc12c83fd0031093e00c8a5d2c362aaa123c0671d32096400c961b14b909065578259165108fe9808970847b155408042398ce25d1499693c6846f136c1aa42358aae006204ec09d27a9065e2aa81a8811b065ca8e820080b71804046400f80b6003a01bc037001d0026004800e84670f0c007422f8522003a116c6010ac503be077800e844b115c007421f9b76003a10cc23f001d085e53e800e841b5b8c00741238246003a100d20d001d07e630082f683ef22e400741f39b06003a0f4cee3001d079e901800e83c355a400741dd9bee003a0ebc263001d074e3008e3483a348fc00741cb8b7e003a083c107001d0716691800e838318041da41bb8c02455a0d7d681001d06ae300835e8353557c00741a5ad86003a0d1c6011155067e9c3800e833b3a34007419b86b2003a0ccd5d3001d0636908800e83035a8400740ad815a003a0bfd6d5001d05ceb22800e82cb1804a4f41579026003a0aad283001d051e2bc800e828b17dc00741418bea003a09ec5f3001d04ee2ec800e826b175c0074127880e003a092c6e5001d048630085828237101400741158c5a003a088c62b001d043e314800e820318bc00740ff964a2c2457f806915c903f60068a2081f319cc0cd40ef8bae153a073c42302fd038e3448ed681bb080c0a0408b8c66) (ReplayFast.packedGroup 6 0xa346c784f720bd00c601c84c50095006e1828895006a1a5ca129663063a006c04880710689006e03c8305112a277c0338035284a0c7434b950501a63d14000816f00da01c406b81ab1bea01344ea801b008e12b40978031096a05a4110803680370c1444a89df0036019a026c697284a0c741828df5244e22540dd9781009901b60b78079060a225401a9425063a541406980bb004601cc03b804d860a22544ef806700da019402584b5007a013203bd2272c165744326838880cf0034033826b008e13146e24073860a22544ef8f45000204840d989d5234a01b40968d81096a00dc006806704d6011c6e2403787b60c1444a81211bba277c7a280010036011cb058029006e551c1b68dc504e60344042812f03f2096443a921880370c1444a8f450096048400d856504ba157c66f808f1985006e00d818d13b100d603c8305006a5cdc75e9676806b0c1444a80730242076403c950513be034c7a2800100fa351403691a5096a04b401c80472c16096c01480372a8e19640e08dc501a2014401a808503bd01ce03c8305112a1adc03e8d4500da01cc25a86e30072169c2da960b004a56cc32680fb00ee059203ecf4502c6024c27740738caa192403c8305112a01b425a80392c1656cc0a980250b5a02ec039816480f30c1444a970700f9012e025807881030c8416f81f5049500e6032803d001a24cc905803880fb0034240800d00ca24cc02584c5241501e60328c3118760dd41364045801a131402282ad18322d042098c1a809709b4006804b290e30ea034c4c30051017e4d5848d020e0e1c119405b8832135425b828e809b482c499403f806e315435a8f45007e337465b954709ae00a41fd8cc708ea2e9c7478212807f00dc01f8c550d6a33e465b84d32a8e111401483fb099a593c74a8334807f00dc0ca8f45195a139c0e988be806f00a401b8079013613a401f804d01fd00fe014803700f2017caa3809b09d2016c04f85e3099e0c2c245803f197e094423d8e8f0102436a01fc029006e01e404d84e900b6082c2e3803f099e027c34b825100fa01a42fc80f10fc9016e618805b187501a625c8069135226b4070407d809a00a401b807900be027c04d84e9007e133c2e3825101fe0274288835d12be39e4618404d805200dc03c805f013e026c274803f099e171c026807d23c21554a1182510abe0276667806919d501f610e85c7101a202c8f287a90f5a01f409f8349228202846678cbf1dea0272050d2db105633aa04fc09b09d209b204dc30b2bca225404d8ca905d632ca04dc8950916026c6188933013e1e4c61d409b8726225424585c70d6a026c57f8ccf0416580c405895f0525020635a83930b8e082c15885a5246a04fa03cc081006e122c01480791862027e2748c23013711d40d14079810200dc245802909d23ad472581a300f1020636b80371d6a00a402dc06904a100de0408c23006e551c01484eb061653441218c3b08e612e402d4081806e0c2ca688243009500fe1c98395193900deb8393650052171c01b808108662c24579839504d600fc511408180be00a428885c704da094421b83930abe2eb41ef880b0e0500deaa3805f26ca00dc01485c70136027c93284cd0102437418b9122813f0944a33828b17f1026ea338b1a8103499426690c280f30284659403f84ee257a01bc03705320c146b185b5195a094401cc26d290e1b5a01bc30526ca0b1c01485c71ac653442da8cad006e243c5d68913179a2b245fc8be7041658c425c84d304a21f7c070403789d63d145134029807200fc642814b0d6a01e40cd8125030231bc5de8c8104fa00dc4ee83052476317c5ac802918ed00de01f8039006e321203cc039007e321404082ff013631bc04f89dd1bfa01e204fc03f0072321404d8c6f2a8e317c0238c81088e11ec26b848b09d2446204dc14b0072125c01f80651909020601c814b177a0ff46404039807202040a0819d000204940c0869314aa5cdc742840b03ee080c08040818102277401c8305013613a444a89a5048a131462e920b18b5026e01c800d013600e400695470102122c2e289dd0ce225544ab88cd16a6316423d847d0bc655940b38d93096a31b45da8555000213eca118ae0813702044ee867111c2023c5a74081807200de0a583052e0e019401b40398102171401f896112ca2d6cab7883f0ffe29b404d89dd00723184aa381fb1472098412f8555190606542b791912eb63c9204dc03f16b60204339896112ca3184663847c8103052c01f808104f62d6a040c03f16b600fc5df803f14da00fc64186730d5e08242e988451a4a20fc41e87570ede026c63a81a70102131420c8352813700fc10486731a4a026c1638845107a1fbc3b787c1107e1d5c0a185d305fa320c09a809f18e245ac4ee917b0aaa02040d08533198e222a040c29704365ecc072808118ad04ae16182bb2a3a06a204fc03f05fa320c04789dd0d3a04741618c61042e28ac63c409b8ce6211441b9207107a1fbc0a1803f05fa320caec89dd023a061c63084e72c9e31c201fc159013600fc0058243032e04ac14284bb10f231745a78c5b0cfe4d549c085e7093a027a142c12b0ce20b6462c86d50a45065e26a9760807f04ac0a5803f05e62b8c7ef88490ab62b7204dc9dd0d1204ac0ac814b0ce20a644d284c5082e21a426c81970892)) (q (ReplayFast.packedGroup 6 0x19ac240809f2c9e151c3ea83eb0126096413d819927420282082c02100020b1c16e82db063a1aa4083823c81f701ec0fd977a81c301e4b278076816301cc0d1935f032d029e078815b00c9017607d813e808713346c2403f801632a201dc18f0e823564aab803a8043065405382ed008600fc02e8021058e02c433f897b104e4524b7580dfa55e03260a8916b256102c633f897b104e45242ad8e90814f00fc02e867f032a010c46d884b0fde029c4bd82c700420c0412382a2814f01740ca803f0bc20bf4010866b058e0ad204ec2c712f501760218c51007e178455585c90412029c601805d0052376c7a282932d3e0272053c04318a22aac104803f05e2525c4249161032501760218c51155608242e4803f0bc203cc13d86791e8a017404eccf5093232ca02ec195007e010cb7f87730526392c20a8eb3076d00fe01f8043042d00fe021803f00ba5bfc04d80e5290e027a02ec0430126035c20b80d301ca075405880a10d361a0c01f81050bb609ec35a82fd0cda07040dc809d0b92082406485550ade15c4a1180e1048217940d081b7038e5474299853106620cf432797e900ba124405e80a703561d6c406882904621824afc96bd01560fac163921901be0c7c97741ab8f7e206c2208d591bbd068634d85db0aa24cac299961503420e2c16387708193010c04e85c90126035c20b80d301ca075405880a1007e04142ed827b0d6a0bf49f795fd0b3220bc3ff89110c0e03841299423039e1404124857b019257da082c0430126034c13d86b5007e03940dd85650376143c12c93ef2dfe035a07dc0fb022e1d1c09040a99cf624ca021c043032a02a40d582c7020906ae01082ed13f1041605480430cfe22dc41e80f98fde25ea054c1950002005c05482c706460c0417e82628153010c45b883d0fde199caec80a91e8a010c45b883d0fde1dbc0ca8001002e199c07c81f702920a54481888d03ca12041fe81050d5640dc0d5856f2e9903e67a28043116e20f43f786672c1e2104379876f0f8206540008017090213144bd86ab225a40dc31e860302c605ac066843f0a063f9c78987892f0e502410a888c808703e41498043048a059a07cc671046e5bfc273819501f108de02181590b8a12ec3618837240e593c0b3405980325c645f288791795010e0ca804300b21d8414984e701f3551c7a288be8087010c02c96ff0ee60a4c20a868914ae03e4079405984b6131402180590ce21d2c3b483d705261a2c16c82f317ca03f60058b0680b317148f580430ce21d84329934f2dea0a4c179868701fa01645e540438b8a08dc014876105265bfc0214237899219c4be985c518420ee411b427f84da03ca13ec4c5096e1b5a13bc3ef0f6909d626280d284e70cdc196400d801a09fa0dec00d037907fe00681fe82f300340bc426d801a0a42120c00d0481091e0068246832b00340ca4263801a098a015c00d005509ae0068610815300340544261801a113212fc00d17b90976006852c84b700342354259801a0f1a0adc00d02b509460068f368497003428e4243801a3b2a0eac00d03a908ce0068a2881c700340714221801a3aba10dc00d07d1085e0068e2484270034be641fb801a265a0fcc00d0c4107de00689a083eb00344db41e7801a287a0efc00d24d10056006801483b3003450541d3801a297a0e0c00d142506ee0068d068373003450741b3801a2fea0d5c00d1235068e0068c32833b0034649419b801a33420cbc00d16ed063600689b2830b00346554181801a30920bbc00d164d05be0068d0482cf003465a4165801a314a0acc00d19ed055e0068d10829700342764141801a2eba09fc00d187904be006894c824b00344a44121801a2e0208bc00d161503fe0068cec81f700345f440f1801a327a072c00d1a3503860068b2881af003466e40d3801a3152050c00d1a25027e0068cb6813b0034557409b801a33e2049c00d173902460068b68811f00345a64085801a28da03ec00d155901ee0068a2480f3003453c4077801a2a42039c00d150901b60068aa280cf00346644065801a328a026c00d19c9012e0a891d90b6a16b4b0586b926c607cc02281170309011e7bc844709ce207c26696b70e520e9c1e083cb24a63924817955b12a63c9c0bb8fd2808b49145aa811080734ac406c92ae806b0b2c01a4037898e310c9b440358d0a06e4bfd401b8ba2006a018c4c70455006e26387b8801b00340c0801b001a066c36b8125033a055c3498e4b1d6a15a40188bcd096e1372018c4b700f5006e00d8031001a06040a48035024a023c0ab8482806b0034610827b033a079c33e84cf114d00c600d800d03360604331401b80361a54006819c803700340cd84c500360a4c0188c39007a13744998693033900c600d8293001a0604081401b89161314018847b067e006a018c031001a00d40008125033a295433e82c725f100d6006819b03021432018c00d0282066c26784d309ae598c286401b8052003409d81410d6e0004092819d060a045452a923b225a067c324811b077a0f04a9186130a6d003600d84cf09d213ac00680650cd6012c01e84c5186a011200dc305003606240a8800d02c622547a28065009613bc13a893280370c1444a8f45000201e400d86e12bca4e2418e8655029200c4023960b095a56ccaa381690b7a015404486ad145e) (q (ReplayFast.packedGroup 6 0x16742f787dd2f5e01c2027c02f009e0004021805d03a601b418c830100b501b6017804f0cce211441f87ab0ba604940c0812f0002005c0218255040e5fd409f815100da00a42638839265245b409984872ed901b6a2384cb042609d449b405d805e010c0278077010a48c403c866700ba082c03f830100f5017602e806c810b210c9fd407f8042000410285970b3a168c10586bd00f620fc0a2824d0f6602ac1f392b507d605c4014406d8042000403b808504f601e4017804f0cce005c02182e902864fec24088372652481c036802901c202b403d406d80421eb43e382e305d201fc000821d0be2088c07d92b5137e5b34014813b020e040408a8555027a585c036407f8042089c1324077805e013c333800100860824422883722ea017402d4071890e1224623405d85da0bf40fb82e280b70c8c16380210cce211441e87ef0ba61314240822b0d560fac11e404f800200bc0b380710ce203cc03e81650ba60824422805d04f60eec41b8293028645d4a2c82ed0646061c163811d009e016a038c16700860004017816500e2056433880f3064e48c403e945906e6013a038c16502ce00bc273829300bb008400080170ce203cc13d807d108a20fc41e88370ff21dbc8ba945905da0c8c163867702de05fc0ab81dd2fc6088c0bb404f804209ec10485d309764b9c44c883f02de28ac0bf8156808f0084180800102a2062405b81f28087133c000802f0ce2011c02784d300860bf402e811d030e0544035813f04f6048202ec02109ae133c35781df032e01cc0d1960b0f06174c1048029107e027c1c9817f2c0a066a021c02f008e013c2698671099e07dc035804300b605e2021c02f061e0c0402180292c1601dc2e9805c80d7050c0a880771a4a04fa02dc02100020c8cb9b81f304a1013e33884cf0002059c048807903021e0c2e98209107a20dc72287ef22ea050ca2c82ed0646061c16395d9033a04741194047899e00bc26d84d509b2011c0fa8a711a72306c5af811d0ba6082417e940d1c89011e010802f0ce20004b05815100524fec41e87ef008e0bf4191916b058e3964149800f0d4d011e01081510002120c0f9807100de5cdc1cc80438002005c176802f0ba2131c33886c3106e452441e87ef0eea010c18080470632013c503825704fe023c0fb8971059603a432e887b02c2405a027cbab1d020502023c3830c7e07dcb41817a80870bb43388301003208b40e9807b03ee026201ac021008500be0108001005e0bf419181e30042000401782fd2d9a26fc14c803500b6052c22380471b0a041c9328113009e057c05f8d732079013e08e818327f224b40b683ab084a0422023c021005e00d400089bf05fa5b3402d814b023a0a64266816302d205ac0838a1901a2013c3bf804680b7008445f84f1020e1332021c009024500be03580931d220e5c017821b00b500be010806b01263a441cb8001006a051418083232e6e3a140218171033e0fac101802f043e02ac1b4827d2e261eba017c02100020c0419197371d0a0514021819f005e03742aa817107d601fc03580931d220e5c0158035288205fc04e836901560a0c0c5814d0296039c016409d81261ec43d992350f36213448f82350ab60bc46284043804200041808323006a102c08080dd008501ae01a8c9d01264abc0008cf50dae19fc78182fd10960c8c3f7809c806b0084035803501264ac4725800f000205245b380f300be19ac781802910960bf43f78105064501ae01a842109ce5b1c014805f81262d9c6e780f2806b008400081470126054401a82ed064601ac4df916b2d9a032495881390052132c1cf810700be361209cc0210326024cb9a82ed002e05d442687b3256a51e405582270692060c8f9822f023204e20c9c09315e60bcc61140c9804205448b58001137e0c8c04980ad050603240468029015602dc9fc8219038a064c6598c9108f60a6c00b41938042024c2f692b50f6621340ba406b80420004176832302a2024c7429737043607cc0a280ad0506393c014840b1d224fe400b81b507de392c11c4035804205440008093006a0c04056832300520a0c05580b727f207cc00792b100d63a441c9827680d700841808001137e02346db4035804205440008093006a0bf48b58323001e0b1c0c984cf00d6212c42487ef22c2516462882712bb230c20c9c48b03e100d60108093051200d40bf819309b63a420c9c09303263144601868b075d064e04986b10cfe19b46a393b5175a30fc426884b0596069c2e7878d25021fbc353842b0a4d00d614480930c4e15a474884db00d60ebc4258c51175a1dd401a414781260004555866d02a22974b0d801905fa45ac1918a83058e5764413914923ae29da07ac41d0b36167c982878081cb024c14984df1805035e04985170a3209ba069cc392f062f92052c4bf08321354ac193550d162f2a050cd3b1a723a242f68c39151a5c645f2409f8126019c3a281968127024c10b409b8d02156428340938042026c06b809f012600a494281bb026a3bec050869b028e06bc0f083292a3a14ca04dc0d90135024e04d87730042026c21081d501ae109c21486550c9a039433584cb0d720544b05809f099e034cbf586b5012603d413d816d05ca0294050802d027a10320adc0210ee60e7c265813b1b45026e010809b08324af400080d301ca) (ReplayFast.packedGroup 6 0x115422585231832022c6104027a91e034c0a7897126022112011c67125a9002e00581430046024c12181f7004e0544003825d1a4a079a013c02303ee024c121800b0286001c03584bb230e4e8c73080b08047002c0a18017063a054400380230ce2009c06983cf029e34944228ba3168a08fc61340278042001c00784d5005d008e0108007001e1ac4015804f0dae0d0c011827b0a7a03945ed866d083a03d42174023975a4af4003802b0dae30c406d8c508023001c0fa400b830e0624008800a8037001c12f4011800e05e411984d90905002e0108007091604dc005951d0022076c00a800d9c96084ca1484c5001900560108001206642bc8728f9d211e0334b3382231e7500460108007026e002c000808d035a008c013811f00de02ea005c021002e0524003848b063a3fcc0058e4b042650a427e800d801e004472c400b8a3e432a003c00b01b2008400381450016005c0008149006e00a4034815109ce32b4180818700c616b42de81892e6208ec10091a501024fe405b8191288206dca8e8d81018e0114096800d0d5e19c42e886c1107e20f43d5801503ee08cc8b6801b02ae24cc1fe81b2803700843fc87b30156002c6568029006a108400085110bd206c4041804906920d3423386490cfa03bc29f881d0252106c8be40158042005c01b80690052001c0a483010002002c273973102a208eca20818927f2061c8d2800d0ba21b0441f87f90f5619c40318145195a16f404085ad016e011409682012a3a031c6c081b7072200d422386270a4602a42f3972b0a8614fc2aa81d707d602cc49183b2801b024c748804f008e15a426d8c51086a300a003c021002e002c35c80070396054427383130311001e01080350016000401b802900d201340a884e7195a0e440eb8555001a0bb410d81fb002a061c03180610d5e174436091a5248a02f4b9b8837003a02240968055000e00cc97680eb040e08a46ec8800801b01a401481490096024c12181f704d6092c1368099001a120400d404b8042052400080570ce21744360883f106e4a048a4804b2e9e066427f88630469015e748804f008e136c1c68c50809b0524014806907de08cc27f8e9110e619c4352404ba3f25d3c05440479b9e3a4201fd3fb012500d601a8037adfe002a01ac029006a024c26383f9006e4da441f87ab0ba2002c19980d5076500de01a809300165bfc0148167066607f201ac00b006e00fc24396ff02a25a6c2738029096a16ec01a8e90807f00dc1b3800b2dfe139c6568029065632cc1fc833308fe136c87a90f91b66588a01bc00b0ce25bfc65684c500520e4496a83f90ba220fc3d58333076500d617e96af015d002e01f8035006e002c26280a10ce2560cb7a80a50cfe17b402c403f806e002c01a84c5007e560c33f868b175500fe69d867101a6198c5298b7b1e0500de01a800b04a21d7c119400b804200d4262800105fa0474338803f006e04fc0ac812101e2120435f883d106e21043f791750de6011c07f813d0016045cb568143030e133c994850300520fac09d81110332155402691f50d56172cb2c863d051a359a023c0210ce21afc41e87ef02b21204285868100ae013473182c70aaa04aa01bc021007e00d4338811d05fa131435f883d0fde011c60d8c9b06fe19fc2408ae91cc625ec01b85550ab20b1c0958c94808f00d433884c5007e1afc41b914909b63a24ba7921f18720bcc07e8ce8807f00d43af8021006a131420c8671257a000401f80910302059c053827b0d7e20f442093a10de61e240c292cf07d6066201fc035098a106433884d526aa113c0798c21194e21cc005804a806b00d4023803f096e0174b27840f00b501760498c2308de32ca02dc09309aa25443638c5100b618fc0df800b1649011e0498035008e21248f2964f1d2100d636b8cf50902024c33f8a8f257a000417e811d18762dfc043827b01be00d40058c9d19d6373c7818511013600a44258ce30fde10b433282c70676070a02dc0d7196500fe04985ed0bce00fcb9a404f849e024a023c09309aa3a44021c0930bda3c0c363868b180500de0058c96806b008410880b903a100c604985d100f209ccb9e402f89764dfa00bc021005e00040218017009e016c01a961b008e0c8c163806d0aaa07b4080805d07d600a401b84c70ba203341bf803104ce1224bb1406d8cce09a46fd88290b1e51ea02ec02102760004080810f0236049c2ee80f7069e55b2023c02f0086013c02d80352c360bb49da88490c720bf400c4035805e41fc010805b009e00bc02180f305ce0bcc90f8035008e05d402e8af0806b016c027802f008603cc17382f305da19c4025805d10f2034c01a8ce880bb016c0178043009e03cc17382ed0ce25e0c5e58035194d012e5788879160d011e010805b005e010c02782e705da05442738cad208206240258047012e26ea02dc021009e010c017805b184217b443c867114b630e42e988450a4620dc345800f22922eac36682ed2d75016e0178043009e000402d832305da41fc9da405b8086013c33f82c700b601b4781405b804200bc021804f00b600a409d805c80db03e4425405d8042199c52885d3108a5b1441e83190fde05542aa826880b7008433f86670002005c26385d125ae1bb422593411c0220fc41b87ef05da1d5c8a48323124224943638a51058e)))) (q (q (ReplayFast.packedGroup 5 0x840678131031e1d043b3873b0e66002c00082c702a2125c1f5800d0022001c2458299082a19149ae82e900521dfc001800507f2005c00f80eb02fa3ce200cc021000e003c3388018802b00840088007001e20dc8a486c70b32163c41e87ef0ce2003400a82c700331f740798e7d052500560108011000e003c41b91490d8e17bc2ce800d10821bcc2828503019e45d4245800b05320054715818f0e761d043938767002e043403a80ed05d1005e01080011f6e3ef40f58266802b0084006867100222104379850307d620dc8a4921f000e003c36385dd0016005c33d85ef0b32163c2ce81750a0a033c8ba883d0f96122c08591a5025a063c39d870f0e9202d400a82b9056e006c20a86450a420ba40a1801880370084003800f0ce20034008933b08a629ec5b5401580160bf40068011000e122c14c8001002a05f479c93e31e61005600090cb215e07ac00a40198042002c17e800100a605f43a140178042001c0078001026a066408885551cc60a4cbe78ce8801b0084008800700190046010800b002e0bf400c8093099e1314008960b0052008c41e87c1107e1eac0a88187023200940c480c50d72001c10986710916000418e93f9003600b41d280b9012a054c11281cb0c9a105432a801d057a54740d48031087608e419b83ef00c9006e0108019099e0044b05800b02a20bf40c48187002e0c748d293f900521ae400382130916000400d81ff0396014400e8223189654740e68261047213e41f7815d0121006e010800b0002072410782008033006c2628018803700e400540198042002c26c800705264ee441e87ef106e19ac26d800f0d62133c8fa85550032508c0fa81bd16ba29bc645827b0ba6082428885e72742200420a83912b6500660108007001e136414993b9107a1fbc8fa855512f61f0441f928100160bf433584cf0002006cb0581510052062400c95b302a656240eb401b8042001c00781f904ba15ac57b40198042001c14984810c9a105421d8881066206946148b6d10e62be2005c0170626001c0a4800b012600fc109801b107a1fbc00c8edb0206050200cc01b0126040c0b2400b8292002c2678007003200bc3388455007a00ac3cf80270fde3b6c149402b804211543388279000e003c2678151005600a43b980ad082a0c6405191fa805f001c01740198042001c007814900323ad45d68c0312c60a0411086d702a202b402380288033008400c8007001e052400584cf0ce221142e98523107a18c42cc8021000e003c3588bcb1cb2120c20b84c526b100ae003802b005f013c748853d008630c4628884b0cda022a015c021000e003c33884c70ba2) (ReplayFast.packedGroup 4 0x30c420b80090c864d64425921f12661a6c0b987c3187d004e003827b19220026010800b05f6001c049800f001a004420b88330a521fac3de87df104e4f1c35381e9051a04d40048cfc800b00840038093001e1ac4006801100163144149841704f620cc3e28d0f02e6340a000c4c50001000e0a880ac80034e8c0108011001a2104379850307d6141441e87ef0f961dbc33886af000e00040018005002618f431f80150d061a040cb807303360d4c0cc8066802b008441e876f0f961fbc006801110821bcc2828503000619c400280130c7e18f406783eb0f8220fc9408007000203cc14981d900fa0d5c071979903320dc40b7803b0a4a19da009c0cf0ce200440058299000e004c079829300fa47dc3bf83c88027033c006801100160a640038ea50d4e214c0f78379031e1cfc3bd82d512064dbc143931703190016006801110821bcc2828503019e20f43e587c100160a64003816503461a0c9e384a723ed000e010800b05fa21043798837229220f43f78671001a0044003800f02ea487c36385ef00060c64499800903d23082001c0210022001c007883722921b1c2f785990b1e16743658175001a210437985050a06033c8ba883d0fde19c4245800b0532000400a8151003204c40c7873b0e1e02d4001801314f60b843b28fd68007)) (q (ReplayFast.packedGroup 3 0x2bca009c00500025b7c04940058042000c00080070126003c0088c51075e2c92001c021000200240038093001e0014014800300262dfc07982811695004e01080130002002400280290006001c049800f001a002c14c8015187630c44a08945083212dc06580c10a2e0104418894a802b00840098001001200140148003000e024c007800d0022002c13d8281197e105c419852919d6209c98594228007008400140138042000400480050052001c049800f0022002c628829304f6105c41983cd1a1e33d40ad9140801319ac33c80f2800b000402f8021000a0e9c0a280070126003c358800d0022002c2618dcf0026) (q (ReplayFast.packedGroup 2 0x2d2c46f88e3157a105c17989310bde27447a0884b03de1f2c1069317247a2e3c1b7853b0df65e7c0618846800b008400280030002001c049800f001a0044005801318620c642f786c710961f2c10689330612308a009c021000a000c0008009000e024c008800b04f6004c57f841710662c6c106884b0ab6) (ReplayFast.packedGroup 0 0x21001a00440058299000e0004049800f0012000c00280f316ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33094 : (runProg 6 (evenMask 217) (s33094,get4 s33094 0) p33094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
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
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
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
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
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
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h48 h64 h78 h79 h94 h96 h103 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33094 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3801,(R (R Z7422 u64 64) u80 80),(R u1 Z4 1)⟩,⟨(R u68 Z1015 68),Z4720,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u48 Z2050 48),Z5505,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2859,Z6377,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4178 u86 86) u124 124),(R Z7604 u64 64),(R u1 Z180 1)⟩,⟨(R u57 Z1254 57),(R (R Z5162 u86 86) u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u48 (R u42 Z2254 42) 48),(R (R Z5705 u124 124) u126 126),(R u48 (R u42 Z2254 42) 48),(R u48 (R u42 Z2254 42) 48)⟩,⟨(R u57 Z3001 57),(R Z6626 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z440,Z4347,Z7819,Z440⟩,⟨(R u96 (R u79 Z1587 79) 96),Z5284,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R u48 Z2472 48),Z5859,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3357,(R Z6838 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4542 u103 103) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u68 Z1853 68),(R Z5396 u90 90),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2705,Z6145,Z2705,Z2705⟩,⟨Z3589,Z7107,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3840,(R (R Z7467 u64 64) u80 80),(R u65 Z28 65)⟩,⟨Z1132,(R (R Z5070 u86 86) u124 124),Z1132,Z1132⟩,⟨(R u121 Z2121 121),(R (R (R Z5539 u93 93) u103 103) u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2903,Z6450,Z2903,Z2903⟩⟩,⟨⟨Z251,Z4220,(R Z7666 u64 64),Z251⟩,⟨Z1348,(R (R Z5185 u86 86) u126 126),Z1348,Z1348⟩,⟨Z2318,(R (R Z5740 u103 103) u124 124),Z2318,Z2318⟩,⟨Z3072,Z6666,Z3072,Z3072⟩⟩,⟨⟨Z546,(R (R Z4377 u93 93) u103 103),Z7838,Z546⟩,⟨(R u96 Z1650 96),(R Z5308 u126 126),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2576,Z5954,Z2576,Z2576⟩,⟨Z3417,(R Z6931 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z864,Z4606,Z864,Z864⟩,⟨(R u117 Z1907 117),(R (R Z5420 u93 93) u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2732 53),Z6202,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3647,(R Z7166 u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z88,Z3878,(R (R Z7487 u64 64) u80 80),Z88⟩,⟨Z1165,(R Z5094 u86 86),Z1165,Z1165⟩,⟨(R u42 Z2160 42),(R Z5576 u93 93),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u57 Z2926 57),(R Z6492 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4259 u90 90) u93 93),Z7718,(R u4 Z339 4)⟩,⟨Z1391,(R Z5208 u93 93),Z1391,Z1391⟩,⟨Z2356,Z5795,Z2356,Z2356⟩,⟨(R (R Z3182 u30 30) u64 64),Z6704,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4413 u93 93) u126 126),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1761,(R (R (R Z5329 u90 90) u93 93) u103 103),Z1761,Z1761⟩,⟨Z2637,Z6010,Z2637,Z2637⟩,⟨Z3472,Z7005,Z3472,Z3472⟩⟩,⟨⟨Z942,(R Z4640 u124 124),Z942,Z942⟩,⟨Z1961,(R Z5455 u103 103),Z1961,Z1961⟩,⟨Z2753,(R Z6294 u80 80),Z2753,Z2753⟩,⟨Z3710,(R Z7264 u64 64),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4124 u86 86),Z7554,(R u68 Z161 68)⟩,⟨Z1198,(R Z5129 u86 86),Z1198,Z1198⟩,⟨Z2224,(R Z5662 u103 103),Z2224,Z2224⟩,⟨(R u121 Z2944 121),Z6570,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z387,(R (R Z4306 u90 90) u126 126),Z7785,Z387⟩,⟨Z1459,Z5250,Z1459,Z1459⟩,⟨Z2415,(R Z5825 u124 124),Z2415,Z2415⟩,⟨Z3261,(R Z6763 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u78 Z687 78),Z4509,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1815,(R (R Z5368 u90 90) u103 103),Z1815,Z1815⟩,⟨Z2674,Z6077,Z2674,Z2674⟩,⟨Z3545,(R Z7036 u64 64),Z3545,Z3545⟩⟩,⟨⟨(R u4 Z978 4),Z4691,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1995,Z5483,Z1995,Z1995⟩,⟨(R u53 Z2808 53),(R Z6330 u80 80),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3759,(R Z7387 u64 64),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R Z7430 u80 80),(R u1 Z12 1)⟩,⟨(R u53 Z1032 53),(R Z4726 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z2077 u103 103) u112 112),(R (R Z5521 u93 93) u103 103),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R Z2883 u64 64),Z6394,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z187 1),(R Z4188 u86 86),Z7620,(R u1 Z187 1)⟩,⟨Z1290,(R Z5167 u86 86),Z1290,Z1290⟩,⟨(R u48 Z2261 48),(R Z5719 u103 103),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u57 Z3011 57),Z6644,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4356,Z7824,(R (R Z490 u90 90) u106 106)⟩,⟨Z1597,(R Z5290 u126 126),Z1597,Z1597⟩,⟨(R (R u48 Z2479 48) u64 64),(R Z5863 u124 124),(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3375,Z6861,Z3375,Z3375⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),(R (R Z4546 u103 103) u126 126),(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨(R u68 Z1860 68),(R Z5407 u90 90),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2716 u124 124),Z6154,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3595,Z7122,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,(R Z7475 u80 80),(R u65 Z32 65)⟩,⟨Z1138,(R (R (R Z5074 u86 86) u90 90) u93 93),Z1138,Z1138⟩,⟨(R u121 Z2128 121),(R Z5553 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2907,Z6470,Z2907,Z2907⟩⟩,⟨⟨(R Z277 u86 86),Z4236,Z7675,(R Z277 u86 86)⟩,⟨Z1363,(R Z5189 u86 86),Z1363,Z1363⟩,⟨Z2325,(R (R Z5745 u103 103) u126 126),Z2325,Z2325⟩,⟨Z3076,Z6674,Z3076,Z3076⟩⟩,⟨⟨(R u4 Z555 4),(R Z4386 u93 93),Z7843,(R u4 Z555 4)⟩,⟨(R u65 Z1689 65),(R Z5312 u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2600,(R Z5970 u80 80),Z2600,Z2600⟩,⟨Z3424,(R Z6958 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z885,(R Z4613 u126 126),Z885,Z885⟩,⟨Z1928,(R Z5427 u93 93),Z1928,Z1928⟩,⟨(R u117 Z2738 117),Z6218,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3672,Z7182,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3882,Z7506,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1176,(R (R Z5099 u86 86) u124 124),Z1176,Z1176⟩,⟨Z2196,(R Z5580 u93 93),Z2196,Z2196⟩,⟨(R u121 Z2930 121),Z6509,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4270 u90 90) u103 103),Z7723,(R u4 Z346 4)⟩,⟨Z1397,(R Z5220 u126 126),Z1397,Z1397⟩,⟨(R u42 Z2365 42),Z5806,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R Z3233 u64 64),(R Z6716 u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4417 u93 93),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1765,(R (R (R Z5337 u90 90) u93 93) u124 124),Z1765,Z1765⟩,⟨Z2659,Z6022,Z2659,Z2659⟩,⟨Z3498,Z7013,Z3498,Z3498⟩⟩,⟨⟨Z954,Z4646,Z954,Z954⟩,⟨Z1966,(R Z5460 u103 103),Z1966,Z1966⟩,⟨(R u53 Z2757 53),(R Z6302 u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3718,Z7281,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4146 u86 86) u103 103),(R Z7566 u64 64),(R u68 Z165 68)⟩,⟨(R Z1208 u32 32),(R (R Z5135 u86 86) u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2237,(R Z5678 u126 126),Z2237,Z2237⟩,⟨(R u57 Z2948 57),Z6580,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4311 u90 90),(R Z7790 u64 64),(R u1 Z396 1)⟩,⟨(R Z1472 u30 30),(R Z5260 u103 103),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u79 Z2443 79),(R Z5829 u124 124),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3317,(R Z6782 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),(R Z4519 u103 103),(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,⟨(R u4 Z1822 4),(R (R Z5372 u90 90) u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2679,Z6084,Z2679,Z2679⟩,⟨Z3550,Z7062,Z3550,Z3550⟩⟩,⟨⟨(R u4 Z986 4),(R Z4698 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2003,Z5487,Z2003,Z2003⟩,⟨(R u53 Z2818 53),(R Z6340 u80 80),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3763,(R Z7394 u64 64),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R Z7439 u80 80),(R u65 Z20 65)⟩,⟨(R u117 Z1065 117),(R Z4730 u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z5528 u93 93),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨Z2892,Z6418,Z2892,Z2892⟩⟩,⟨⟨(R u65 Z206 65),Z4196,(R Z7626 u64 64),(R u65 Z206 65)⟩,⟨Z1308,(R Z5171 u86 86),Z1308,Z1308⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z5723 u103 103) u126 126),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 Z3015 57),Z6654,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z517,(R Z4362 u126 126),(R Z7829 u64 64),Z517⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5300 u124 124),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5867 u124 124),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3384,Z6876,Z3384,Z3384⟩⟩,⟨⟨Z811,(R Z4550 u103 103),Z811,Z811⟩,⟨Z1871,(R Z5411 u90 90),Z1871,Z1871⟩,⟨(R u53 Z2722 53),(R Z6166 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3613,Z7141,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3863,(R Z7479 u80 80),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1152,(R (R Z5084 u86 86) u90 90),Z1152,Z1152⟩,⟨(R u42 Z2145 42),(R (R Z5557 u93 93) u126 126),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2911,Z6476,Z2911,Z2911⟩⟩,⟨⟨(R Z303 u15 15),(R Z4244 u124 124),(R Z7681 u64 64),(R Z303 u15 15)⟩,⟨Z1372,(R Z5193 u90 90),Z1372,Z1372⟩,⟨Z2346,(R Z5749 u103 103),Z2346,Z2346⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6682,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4398 u93 93),(R Z7847 u64 64),(R u4 Z563 4)⟩,⟨Z1712,(R Z5318 u90 90),Z1712,Z1712⟩,⟨Z2608,Z5982,Z2608,Z2608⟩,⟨Z3430,Z6966,Z3430,Z3430⟩⟩,⟨⟨(R Z914 u90 90),Z4618,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1942,(R Z5443 u103 103),Z1942,Z1942⟩,⟨(R u117 Z2742 117),(R Z6236 u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3683,(R (R Z7201 u64 64) u80 80),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3886,Z7520,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1181,(R (R (R Z5104 u86 86) u93 93) u103 103),Z1181,Z1181⟩,⟨Z2210,(R (R (R Z5584 u93 93) u124 124) u126 126),Z2210,Z2210⟩,⟨(R u121 Z2935 121),Z6514,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4284 u90 90),(R Z7731 u64 64),(R u4 Z353 4)⟩,⟨Z1409,(R Z5227 u93 93),Z1409,Z1409⟩,⟨(R u48 Z2402 48),Z5810,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3242,Z6732,Z3242,Z3242⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z4470 u103 103),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1787,(R Z5354 u90 90),Z1787,Z1787⟩,⟨Z2663,Z6034,Z2663,Z2663⟩,⟨Z3527,Z7023,Z3527,Z3527⟩⟩,⟨⟨Z964,Z4676,Z964,Z964⟩,⟨Z1973,Z5473,Z1973,Z1973⟩,⟨(R u53 Z2761 53),(R Z6314 u80 80),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3733,(R Z7292 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4166 u86 86),(R Z7577 u64 64),(R u68 Z169 68)⟩,⟨(R u96 Z1226 96),(R (R Z5140 u86 86) u103 103),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2241,Z5686,Z2241,Z2241⟩,⟨(R u57 (R u42 Z2952 42) 57),Z6594,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4322,Z7797,(R u65 Z415 65)⟩,⟨Z1566,(R (R Z5265 u103 103) u124 124),Z1566,Z1566⟩,⟨(R u48 Z2456 48),(R Z5833 u126 126),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3331,Z6800,Z3331,Z3331⟩⟩,⟨⟨(R u79 Z743 79),(R Z4530 u103 103),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u4 Z1831 4),(R Z5386 u90 90),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2684,(R Z6110 u80 80),Z2684,Z2684⟩,⟨Z3568,(R Z7076 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R u68 Z999 68),Z4706,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2033,(R Z5497 u126 126),Z2033,Z2033⟩,⟨(R u53 Z2822 53),(R (R Z6346 u64 64) u80 80),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3780,(R Z7406 u80 80),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3833,(R Z7455 u80 80),(R u65 Z24 65)⟩,⟨(R Z1100 u30 30),(R Z5058 u86 86),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R (R Z5533 u93 93) u103 103),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨Z2898,Z6430,Z2898,Z2898⟩⟩,⟨⟨Z225,Z4206,Z7641,Z225⟩,⟨Z1341,(R (R Z5181 u86 86) u126 126),Z1341,Z1341⟩,⟨Z2299,(R Z5728 u103 103),Z2299,Z2299⟩,⟨(R u121 Z3039 121),Z6660,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z531 79),Z4366,Z7834,(R u79 Z531 79)⟩,⟨(R u96 Z1641 96),(R Z5304 u124 124),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5871 u126 126),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3390,(R Z6883 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z845 65),Z4592,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1888 53),(R (R (R Z5415 u90 90) u124 124) u126 126),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2726 53),Z6178,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3639,Z7160,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3874,(R Z7483 u80 80),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1158,(R (R Z5088 u86 86) u93 93),Z1158,Z1158⟩,⟨(R u42 Z2154 42),(R (R Z5563 u93 93) u124 124),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u57 Z2918 57),Z6486,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u79 Z321 79),Z4251,Z7701,(R u79 Z321 79)⟩,⟨Z1387,(R Z5203 u90 90),Z1387,Z1387⟩,⟨(R u48 Z2350 48),Z5791,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6692,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4406 u93 93),(R Z7852 u64 64),(R u68 Z580 68)⟩,⟨Z1735,(R (R Z5324 u90 90) u124 124),Z1735,Z1735⟩,⟨Z2613,Z6002,Z2613,Z2613⟩,⟨Z3446,Z6977,Z3446,Z3446⟩⟩,⟨⟨Z935,Z4632,Z935,Z935⟩,⟨Z1949,Z5450,Z1949,Z1949⟩,⟨(R u117 Z2747 117),Z6274,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3692,Z7234,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3958,Z7540,(R u4 Z154 4)⟩,⟨Z1186,(R (R Z5111 u86 86) u93 93),Z1186,Z1186⟩,⟨Z2219,(R Z5655 u103 103),Z2219,Z2219⟩,⟨(R u121 Z2939 121),Z6524,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4302 u90 90) u124 124),(R Z7781 u64 64),(R u68 Z372 68)⟩,⟨(R Z1420 u32 32),(R (R Z5233 u93 93) u126 126),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u48 Z2407 48),(R (R Z5814 u124 124) u126 126),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3247,Z6740,Z3247,Z3247⟩⟩,⟨⟨(R u78 Z683 78),Z4494,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1799,(R (R Z5361 u90 90) u126 126),Z1799,Z1799⟩,⟨Z2668,Z6054,Z2668,Z2668⟩,⟨Z3534,(R Z7030 u64 64),Z3534,Z3534⟩⟩,⟨⟨Z969,(R Z4686 u126 126),Z969,Z969⟩,⟨Z1979,(R Z5478 u124 124),Z1979,Z1979⟩,⟨(R u117 Z2782 117),(R Z6325 u80 80),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3739,(R Z7342 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4173 u86 86),Z7598,(R u68 Z173 68)⟩,⟨(R u57 Z1239 57),(R (R Z5147 u86 86) u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u48 Z2247 48),Z5701,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u57 (R u42 Z2956 42) 57),Z6610,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4338,Z7809,(R u65 Z424 65)⟩,⟨(R (R Z1578 u15 15) u32 32),Z5279,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u48 Z2463 48),(R Z5837 u126 126),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3351,Z6823,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z747 79),(R Z4537 u103 103),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u4 Z1837 4),(R Z5392 u90 90),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2693,Z6122,Z2693,Z2693⟩,⟨Z3581,(R (R Z7081 u64 64) u80 80),Z3581,Z3581⟩⟩,⟨⟨(R u68 Z1008 68),(R Z4714 u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u48 Z2041 48),(R Z5501 u126 126),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u117 Z2843 117),Z6358,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3789,(R Z7416 u80 80),Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3803,(R Z7423 u80 80),(R u1 Z5 1)⟩,⟨(R u68 Z1016 68),(R (R Z4722 u124 124) u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2053,(R (R Z5506 u124 124) u126 126),Z2053,Z2053⟩,⟨Z2878,Z6378,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z4180 u86 86) u124 124),Z7613,(R u1 Z181 1)⟩,⟨(R u121 Z1276 121),(R (R Z5163 u86 86) u126 126),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u48 (R u42 Z2255 42) 48),(R Z5706 u124 124),(R u48 (R u42 Z2255 42) 48),(R u48 (R u42 Z2255 42) 48)⟩,⟨(R u57 Z3002 57),Z6630,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u42 Z450 42),Z4350,Z7821,(R u42 Z450 42)⟩,⟨(R u96 Z1588 96),Z5287,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R u48 Z2475 48) u64 64),(R (R Z5860 u124 124) u126 126),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3359,Z6850,Z3359,Z3359⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R (R Z4543 u103 103) u124 124),(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨(R u68 Z1854 68),(R Z5403 u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2713 u124 124),Z6146,(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3591,Z7112,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3841,(R Z7468 u80 80),(R u65 Z29 65)⟩,⟨Z1134,(R (R Z5071 u86 86) u126 126),Z1134,Z1134⟩,⟨(R u121 Z2123 121),(R (R (R Z5540 u93 93) u103 103) u126 126),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2904,Z6458,Z2904,Z2904⟩⟩,⟨⟨(R Z254 u14 14),Z4222,(R Z7672 u64 64),(R Z254 u14 14)⟩,⟨Z1349,(R Z5186 u86 86),Z1349,Z1349⟩,⟨Z2319,(R Z5742 u103 103),Z2319,Z2319⟩,⟨(R Z3073 u64 64),(R Z6670 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4378 u93 93) u103 103),(R Z7839 u64 64),(R u4 Z548 4)⟩,⟨(R u96 (R Z1657 u80 80) 96),Z5309,(R u96 (R Z1657 u80 80) 96),(R u96 (R Z1657 u80 80) 96)⟩,⟨Z2581,Z5958,Z2581,Z2581⟩,⟨Z3418,(R Z6934 u80 80),Z3418,Z3418⟩⟩,⟨⟨Z869,Z4608,Z869,Z869⟩,⟨(R u117 Z1914 117),(R Z5423 u93 93),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2735 53),Z6206,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3649,(R Z7169 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3879,(R (R Z7488 u64 64) u80 80),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1167,(R Z5096 u86 86),Z1167,Z1167⟩,⟨(R u42 Z2161 42),(R Z5577 u93 93),(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u57 Z2927 57),Z6498,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4265 u90 90),Z7719,(R u4 Z340 4)⟩,⟨Z1392,(R Z5211 u103 103),Z1392,Z1392⟩,⟨(R u48 (R u42 Z2359 42) 48),Z5802,(R u48 (R u42 Z2359 42) 48),(R u48 (R u42 Z2359 42) 48)⟩,⟨(R Z3183 u30 30),(R Z6706 u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z599,(R (R Z4414 u93 93) u126 126),Z599,Z599⟩,⟨(R Z1762 u106 106),(R (R Z5331 u90 90) u93 93),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2639,Z6014,Z2639,Z2639⟩,⟨Z3489,(R Z7008 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z948,(R Z4642 u126 126),Z948,Z948⟩,⟨Z1963,(R Z5456 u103 103),Z1963,Z1963⟩,⟨(R u53 Z2754 53),(R Z6296 u80 80),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3712,(R Z7271 u64 64),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4130 u86 86),Z7558,(R u68 Z162 68)⟩,⟨(R Z1203 u32 32),(R Z5130 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2225,Z5675,Z2225,Z2225⟩,⟨(R u121 Z2945 121),Z6574,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4307 u90 90) u126 126),(R Z7786 u64 64),(R u1 Z389 1)⟩,⟨(R Z1469 u30 30),(R Z5255 u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2418,(R Z5826 u126 126),Z2418,Z2418⟩,⟨Z3263,Z6773,Z3263,Z3263⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),Z4510,(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,⟨(R Z1816 u103 103),(R (R Z5369 u90 90) u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2675,Z6078,Z2675,Z2675⟩,⟨Z3546,(R Z7038 u80 80),Z3546,Z3546⟩⟩,⟨⟨(R u4 Z980 4),Z4692,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1998,Z5484,Z1998,Z1998⟩,⟨(R u53 Z2809 53),(R Z6332 u80 80),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3760,Z7389,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3826,(R Z7431 u80 80),(R u1 Z14 1)⟩,⟨(R u53 Z1038 53),(R Z4727 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z5523 u93 93),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R Z2884 u64 64),(R Z6398 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u1 Z192 1),(R Z4190 u90 90),Z7621,(R u1 Z192 1)⟩,⟨Z1291,(R Z5168 u86 86),Z1291,Z1291⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z5720 u103 103),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨(R u57 Z3012 57),Z6646,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z493,(R Z4358 u124 124),Z7825,Z493⟩,⟨(R u79 Z1598 79),Z5291,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R (R u48 Z2480 48) u64 64),(R Z5864 u126 126),(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,⟨Z3378,Z6869,Z3378,Z3378⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R (R Z4547 u103 103) u126 126),(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R u68 Z1862 68),(R Z5408 u90 90),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2717 u124 124),Z6158,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3596,Z7123,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3860,(R Z7476 u80 80),(R u65 Z33 65)⟩,⟨Z1143,(R (R Z5079 u86 86) u90 90),Z1143,Z1143⟩,⟨(R u42 Z2138 42),(R Z5554 u93 93),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z2908,Z6471,Z2908,Z2908⟩⟩,⟨⟨Z281,Z4238,(R Z7677 u64 64),Z281⟩,⟨Z1364,(R (R (R Z5190 u86 86) u124 124) u126 126),Z1364,Z1364⟩,⟨Z2342,(R Z5746 u103 103),Z2342,Z2342⟩,⟨(R Z3077 u64 64),Z6677,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4388 u93 93),Z7844,(R u4 Z557 4)⟩,⟨(R u65 Z1692 65),(R (R Z5313 u90 90) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2602,(R Z5972 u80 80),Z2602,Z2602⟩,⟨Z3425,Z6962,Z3425,Z3425⟩⟩,⟨⟨Z888,(R Z4614 u126 126),Z888,Z888⟩,⟨Z1931,(R (R Z5428 u93 93) u124 124),Z1931,Z1931⟩,⟨(R u117 Z2739 117),Z6224,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3675,(R Z7187 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3883,Z7510,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1177,(R (R Z5100 u86 86) u126 126),Z1177,Z1177⟩,⟨Z2198,(R (R Z5581 u93 93) u124 124),Z2198,Z2198⟩,⟨(R u121 Z2932 121),Z6510,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4272 u90 90) u103 103),Z7724,(R u4 Z347 4)⟩,⟨Z1398,Z5221,Z1398,Z1398⟩,⟨(R u78 Z2383 78),Z5807,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R Z3234 u64 64),Z6719,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4418 u93 93),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1771,(R (R (R Z5338 u90 90) u93 93) u126 126),Z1771,Z1771⟩,⟨Z2660,(R Z6025 u64 64),Z2660,Z2660⟩,⟨Z3500,(R Z7015 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z956,Z4647,Z956,Z956⟩,⟨Z1968,(R (R Z5461 u103 103) u124 124),Z1968,Z1968⟩,⟨(R u53 Z2758 53),(R Z6304 u80 80),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3719,(R Z7282 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4148 u86 86) u103 103),Z7567,(R u68 Z166 68)⟩,⟨(R u96 Z1213 96),(R (R Z5136 u86 86) u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2238,Z5679,Z2238,Z2238⟩,⟨(R u57 (R u42 Z2949 42) 57),Z6581,(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4314 u93 93),(R Z7793 u64 64),(R u1 Z398 1)⟩,⟨Z1473,(R Z5262 u103 103),Z1473,Z1473⟩,⟨(R u79 Z2446 79),(R Z5830 u126 126),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3319,(R Z6787 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R Z4520 u103 103),(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,⟨(R u4 Z1825 4),(R Z5382 u90 90),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2680,Z6094,Z2680,Z2680⟩,⟨Z3563,(R Z7067 u64 64),Z3563,Z3563⟩⟩,⟨⟨(R u4 Z987 4),(R Z4700 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2030,Z5494,Z2030,Z2030⟩,⟨(R u53 Z2819 53),(R Z6342 u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3775,(R Z7397 u64 64),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R Z7441 u80 80),(R u65 Z21 65)⟩,⟨Z1079,(R Z4731 u126 126),Z1079,Z1079⟩,⟨(R Z2082 u112 112),(R (R Z5529 u93 93) u124 124),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z2893,Z6422,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z212 65),(R Z4198 u93 93),(R Z7629 u64 64),(R u65 Z212 65)⟩,⟨(R Z1310 u30 30),(R Z5178 u86 86),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z5724 u103 103),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R u121 Z3036 121),Z6656,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4363 u126 126),(R Z7831 u64 64),(R Z518 u15 15)⟩,⟨(R u96 (R u94 Z1636 94) 96),(R Z5301 u126 126),(R u96 (R u94 Z1636 94) 96),(R u96 (R u94 Z1636 94) 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5868 u126 126),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3385,(R Z6877 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z814 1),(R Z4551 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1874 53),(R (R Z5412 u90 90) u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2723 53),Z6170,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3620,(R Z7144 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3866,(R Z7480 u80 80),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1153,(R (R (R Z5085 u86 86) u90 90) u124 124),Z1153,Z1153⟩,⟨(R u42 Z2147 42),(R Z5558 u93 93),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u57 Z2914 57),Z6478,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z304,(R Z4246 u126 126),(R Z7684 u64 64),Z304⟩,⟨Z1373,(R (R Z5194 u90 90) u93 93),Z1373,Z1373⟩,⟨Z2347,(R (R (R Z5750 u103 103) u124 124) u126 126),Z2347,Z2347⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6685 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4401 u93 93),(R Z7848 u64 64),(R u4 Z564 4)⟩,⟨(R u42 Z1723 42),(R Z5319 u90 90),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2609,Z5986,Z2609,Z2609⟩,⟨Z3441,Z6967,Z3441,Z3441⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z4619,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1945,Z5445,Z1945,Z1945⟩,⟨(R u117 Z2743 117),Z6262,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3684,Z7220,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3907,(R Z7521 u64 64),(R u4 Z144 4)⟩,⟨Z1182,(R (R Z5107 u86 86) u93 93),Z1182,Z1182⟩,⟨Z2212,(R (R Z5585 u93 93) u124 124),Z2212,Z2212⟩,⟨(R u121 Z2936 121),Z6516,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4290 u90 90),(R Z7775 u64 64),(R u68 Z361 68)⟩,⟨Z1410,(R Z5230 u93 93),Z1410,Z1410⟩,⟨(R u48 Z2403 48),(R Z5811 u124 124),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3243,(R Z6733 u80 80),Z3243,Z3243⟩⟩,⟨⟨(R u78 Z634 78),Z4478,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1788,(R Z5355 u90 90),Z1788,Z1788⟩,⟨Z2665,(R Z6042 u80 80),Z2665,Z2665⟩,⟨Z3528,Z7025,Z3528,Z3528⟩⟩,⟨⟨Z966,Z4678,Z966,Z966⟩,⟨Z1974,Z5475,Z1974,Z1974⟩,⟨(R u53 Z2762 53),(R Z6318 u80 80),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3735,(R (R Z7306 u64 64) u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4170 u86 86),Z7582,(R u68 Z170 68)⟩,⟨(R u96 Z1228 96),(R (R Z5142 u86 86) u103 103),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2242,(R Z5696 u126 126),Z2242,Z2242⟩,⟨(R u57 Z2953 57),(R Z6598 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4326 u103 103),Z7800,(R u65 Z418 65)⟩,⟨Z1568,(R (R Z5266 u103 103) u126 126),Z1568,Z1568⟩,⟨(R u48 Z2458 48),Z5834,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3337,Z6812,Z3337,Z3337⟩⟩,⟨⟨(R u79 Z744 79),(R Z4532 u103 103),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u4 Z1833 4),(R (R Z5387 u90 90) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2689,(R Z6112 u80 80),Z2689,Z2689⟩,⟨Z3574,(R Z7077 u80 80),Z3574,Z3574⟩⟩,⟨⟨(R u68 Z1002 68),Z4708,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u48 Z2035 48),Z5498,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u117 Z2833 117),(R (R Z6348 u64 64) u80 80),(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3784,(R Z7408 u80 80),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3835,(R Z7456 u80 80),(R u65 Z25 65)⟩,⟨(R Z1101 u30 30),(R (R Z5059 u86 86) u93 93),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 (R u42 Z2093 42) 57),(R (R Z5534 u93 93) u103 103),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨Z2899,Z6434,Z2899,Z2899⟩⟩,⟨⟨Z228,(R Z4210 u103 103),(R Z7642 u64 64),Z228⟩,⟨Z1344,(R Z5182 u86 86),Z1344,Z1344⟩,⟨Z2302,(R (R Z5729 u103 103) u124 124),Z2302,Z2302⟩,⟨(R u121 Z3040 121),Z6661,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u79 Z532 79),Z4367,Z7835,(R u79 Z532 79)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R Z5305 u126 126),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5872 u124 124) u126 126),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3412,Z6898,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z849 65),Z4598,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1891 53),(R (R Z5416 u90 90) u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2728 53),Z6182,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3641,(R Z7162 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3875,(R Z7484 u80 80),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1160,(R Z5090 u86 86),Z1160,Z1160⟩,⟨(R u42 Z2157 42),(R (R Z5564 u93 93) u126 126),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u57 Z2920 57),(R Z6489 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z330 u103 103),Z4252,(R Z7704 u64 64),(R Z330 u103 103)⟩,⟨Z1388,(R (R Z5205 u90 90) u124 124),Z1388,Z1388⟩,⟨(R u48 Z2351 48),Z5792,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3179 u64 64),Z6694,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4408 u93 93),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1744,(R (R Z5325 u90 90) u126 126),Z1744,Z1744⟩,⟨Z2623,Z6006,Z2623,Z2623⟩,⟨Z3469,Z6978,Z3469,Z3469⟩⟩,⟨⟨Z938,Z4634,Z938,Z938⟩,⟨Z1950,(R Z5451 u124 124),Z1950,Z1950⟩,⟨(R u117 Z2748 117),Z6276,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3696,(R Z7237 u64 64),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z3962 u124 124),Z7542,(R u4 Z156 4)⟩,⟨Z1189,(R (R (R Z5112 u86 86) u93 93) u124 124),Z1189,Z1189⟩,⟨Z2220,(R Z5658 u103 103),Z2220,Z2220⟩,⟨(R u121 Z2940 121),Z6526,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4303 u90 90) u124 124),Z7782,(R u68 Z373 68)⟩,⟨(R u96 Z1425 96),(R Z5234 u93 93),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u48 Z2409 48),(R Z5815 u124 124),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3258,Z6742,Z3258,Z3258⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),Z4498,(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨Z1805,(R Z5362 u90 90),Z1805,Z1805⟩,⟨Z2669,Z6058,Z2669,Z2669⟩,⟨Z3538,Z7031,Z3538,Z3538⟩⟩,⟨⟨Z970,(R Z4688 u126 126),Z970,Z970⟩,⟨Z1982,(R Z5479 u126 126),Z1982,Z1982⟩,⟨(R u117 Z2785 117),(R Z6326 u80 80),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3741,(R Z7352 u64 64),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4174 u86 86),Z7599,(R u68 Z174 68)⟩,⟨(R u57 Z1242 57),(R Z5157 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u48 Z2248 48),(R Z5702 u124 124),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R (R (R Z2998 u90 90) u106 106) u124 124) u126 126),Z6614,(R (R (R (R Z2998 u90 90) u106 106) u124 124) u126 126),(R (R (R (R Z2998 u90 90) u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4340,Z7810,(R u65 Z427 65)⟩,⟨(R u96 Z1584 96),Z5281,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u48 Z2465 48),(R Z5854 u124 124),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3352,Z6825,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z748 79),(R Z4538 u103 103),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u4 Z1838 4),(R Z5393 u90 90),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2695,Z6126,Z2695,Z2695⟩,⟨Z3583,Z7087,Z3583,Z3583⟩⟩,⟨⟨(R u68 Z1010 68),(R Z4716 u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u48 Z2044 48),Z5502,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u117 Z2845 117),Z6366,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3792,(R Z7417 u80 80),Z3792,Z3792⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3806,(R Z7428 u80 80),(R u1 Z8 1)⟩,⟨Z1023,(R (R Z4724 u124 124) u126 126),Z1023,Z1023⟩,⟨Z2068,(R Z5507 u124 124),Z2068,Z2068⟩,⟨(R Z2880 u64 64),Z6382,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z4182 u86 86) u126 126),(R Z7617 u64 64),(R u1 Z182 1)⟩,⟨(R u121 Z1277 121),(R Z5164 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u42 Z2258 42),(R Z5707 u126 126),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u57 Z3003 57),Z6634,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u42 Z456 42),Z4352,(R Z7822 u64 64),(R u42 Z456 42)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z5288,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R (R u48 Z2477 48) u64 64),(R Z5861 u124 124),(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3372,(R Z6855 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R (R Z4544 u103 103) u124 124),(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R u68 Z1857 68),(R Z5404 u90 90),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2714 u124 124),Z6148,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3593,Z7114,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R (R Z7473 u64 64) u80 80),(R u65 Z30 65)⟩,⟨Z1135,(R Z5072 u86 86),Z1135,Z1135⟩,⟨(R u121 Z2125 121),(R (R Z5541 u93 93) u103 103),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2905,Z6462,Z2905,Z2905⟩⟩,⟨⟨(R u78 Z263 78),Z4224,Z7673,(R u78 Z263 78)⟩,⟨Z1352,(R (R Z5187 u86 86) u124 124),Z1352,Z1352⟩,⟨Z2320,(R Z5743 u103 103),Z2320,Z2320⟩,⟨(R Z3074 u64 64),(R Z6672 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4379 u93 93) u103 103),(R Z7841 u64 64),(R u4 Z551 4)⟩,⟨Z1659,(R (R Z5310 u124 124) u126 126),Z1659,Z1659⟩,⟨Z2582,Z5962,Z2582,Z2582⟩,⟨Z3420,(R Z6940 u80 80),Z3420,Z3420⟩⟩,⟨⟨Z875,(R Z4610 u124 124),Z875,Z875⟩,⟨(R u117 Z1917 117),(R Z5425 u93 93),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2736 53),Z6212,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3651,(R Z7171 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3880,(R Z7500 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1172,(R Z5097 u86 86),Z1172,Z1172⟩,⟨(R u42 Z2162 42),(R (R Z5578 u93 93) u124 124),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u57 Z2928 57),Z6501,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4266 u90 90),Z7720,(R u4 Z341 4)⟩,⟨Z1393,Z5213,Z1393,Z1393⟩,⟨(R u48 (R u42 Z2360 42) 48),(R Z5804 u124 124),(R u48 (R u42 Z2360 42) 48),(R u48 (R u42 Z2360 42) 48)⟩,⟨Z3211,(R Z6708 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z618,(R (R Z4415 u93 93) u126 126),Z618,Z618⟩,⟨(R Z1763 u106 106),(R (R Z5332 u90 90) u93 93),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2649,Z6018,Z2649,Z2649⟩,⟨Z3493,Z7009,Z3493,Z3493⟩⟩,⟨⟨Z950,(R Z4644 u126 126),Z950,Z950⟩,⟨Z1964,(R Z5458 u103 103),Z1964,Z1964⟩,⟨(R u53 Z2755 53),(R Z6298 u80 80),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3713,Z7273,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4134 u86 86) u93 93),(R Z7560 u64 64),(R u68 Z163 68)⟩,⟨(R Z1206 u32 32),(R Z5132 u86 86),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2233,Z5676,Z2233,Z2233⟩,⟨Z2946,Z6577,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z392 1),(R Z4309 u90 90),Z7788,(R u1 Z392 1)⟩,⟨(R Z1470 u30 30),(R Z5256 u126 126),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2439,Z5827,Z2439,Z2439⟩,⟨(R u96 Z3299 96),(R Z6779 u80 80),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),Z4511,(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨(R Z1817 u103 103),(R (R (R Z5370 u90 90) u103 103) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2677,Z6080,Z2677,Z2677⟩,⟨Z3547,Z7042,Z3547,Z3547⟩⟩,⟨⟨(R u4 Z982 4),Z4694,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2000,(R Z5485 u124 124),Z2000,Z2000⟩,⟨(R u53 Z2810 53),(R Z6334 u80 80),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3761,Z7390,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3827,(R (R Z7433 u64 64) u80 80),(R u1 Z15 1)⟩,⟨(R u53 Z1043 53),(R Z4728 u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z2079 u103 103),(R Z5524 u93 93),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R Z2885 u64 64),Z6402,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u1 Z193 1),Z4194,(R Z7622 u64 64),(R u1 Z193 1)⟩,⟨Z1302,(R (R Z5169 u86 86) u124 124),Z1302,Z1302⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z5721 u103 103),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u57 Z3013 57),(R Z6649 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4360 u124 124),(R Z7826 u64 64),(R Z514 u15 15)⟩,⟨(R u79 Z1599 79),Z5298,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2507,Z5865,Z2507,Z2507⟩,⟨Z3380,(R Z6873 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4548 u103 103) u126 126),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u68 Z1863 68),(R (R Z5409 u90 90) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2718 u124 124),Z6160,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3606,Z7126,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R Z7477 u80 80),(R u65 Z34 65)⟩,⟨Z1146,(R (R Z5080 u86 86) u90 90),Z1146,Z1146⟩,⟨(R u42 Z2140 42),(R Z5555 u93 93),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z2909,Z6472,Z2909,Z2909⟩⟩,⟨⟨Z291,Z4240,Z7678,Z291⟩,⟨Z1365,(R (R Z5191 u86 86) u124 124),Z1365,Z1365⟩,⟨Z2344,(R (R Z5747 u103 103) u124 124),Z2344,Z2344⟩,⟨(R Z3078 u64 64),Z6678,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4390 u93 93),(R Z7845 u64 64),(R u4 Z560 4)⟩,⟨(R u65 Z1698 65),(R Z5315 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2606,Z5974,Z2606,Z2606⟩,⟨Z3427,Z6964,Z3427,Z3427⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z4615 u126 126),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1937,(R (R Z5429 u93 93) u126 126),Z1937,Z1937⟩,⟨(R u117 Z2740 117),Z6226,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3680,(R Z7191 u80 80),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3884,(R Z7511 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1179,(R Z5101 u86 86),Z1179,Z1179⟩,⟨Z2204,(R (R Z5582 u93 93) u126 126),Z2204,Z2204⟩,⟨(R u121 Z2933 121),Z6512,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4278 u90 90),(R Z7726 u64 64),(R u4 Z351 4)⟩,⟨Z1403,(R (R Z5224 u93 93) u103 103),Z1403,Z1403⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),(R Z5808 u124 124),(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,⟨(R Z3235 u64 64),Z6725,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z4419 u93 93),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1777,(R (R Z5339 u90 90) u93 93),Z1777,Z1777⟩,⟨Z2661,(R Z6026 u64 64),Z2661,Z2661⟩,⟨Z3501,Z7018,Z3501,Z3501⟩⟩,⟨⟨Z958,Z4648,Z958,Z958⟩,⟨Z1971,(R (R Z5462 u103 103) u126 126),Z1971,Z1971⟩,⟨(R u53 Z2759 53),(R Z6306 u80 80),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3721,(R Z7286 u64 64),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4154 u86 86),Z7574,(R u68 Z167 68)⟩,⟨(R u96 Z1216 96),(R Z5137 u86 86),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2239,Z5682,Z2239,Z2239⟩,⟨(R u57 Z2950 57),Z6584,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4315 u93 93),(R Z7795 u64 64),(R u1 Z401 1)⟩,⟨Z1553,(R Z5263 u103 103),Z1553,Z1553⟩,⟨(R (R Z2448 u103 103) u112 112),Z5831,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3323,(R (R Z6792 u64 64) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4522 u103 103),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u4 Z1827 4),(R Z5384 u90 90),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2681,(R Z6098 u64 64),Z2681,Z2681⟩,⟨Z3564,(R Z7070 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u4 Z989 4),(R Z4702 u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2031,Z5495,Z2031,Z2031⟩,⟨(R u53 Z2820 53),(R Z6344 u80 80),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3776,(R Z7399 u80 80),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3831,(R Z7442 u80 80),(R u65 Z22 65)⟩,⟨Z1088,(R Z4732 u126 126),Z1088,Z1088⟩,⟨Z2083,(R (R Z5530 u93 93) u126 126),Z2083,Z2083⟩,⟨Z2895,Z6425,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z213 65),(R Z4199 u93 93),(R Z7631 u64 64),(R u65 Z213 65)⟩,⟨(R Z1311 u30 30),(R Z5179 u86 86),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z5726 u103 103),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨(R u121 Z3037 121),Z6657,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4364 u126 126),(R Z7832 u64 64),(R u79 Z525 79)⟩,⟨(R u96 Z1637 96),Z5302,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z5869 u124 124) u126 126),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3386,(R Z6880 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z840 65),(R Z4552 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1879 53),(R (R Z5413 u90 90) u126 126),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2724 53),(R Z6174 u80 80),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3632,Z7155,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3868,(R Z7481 u80 80),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1155,(R (R (R Z5086 u86 86) u90 90) u126 126),Z1155,Z1155⟩,⟨(R u42 Z2149 42),(R Z5561 u93 93),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u57 Z2916 57),Z6482,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4248 u126 126),(R Z7686 u64 64),(R Z306 u15 15)⟩,⟨Z1375,(R (R Z5197 u90 90) u103 103),Z1375,Z1375⟩,⟨Z2348,(R (R Z5751 u103 103) u124 124),Z2348,Z2348⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6686 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4402 u93 93),(R Z7850 u64 64),(R u4 Z566 4)⟩,⟨(R u42 Z1726 42),(R Z5322 u90 90),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2610,Z5994,Z2610,Z2610⟩,⟨Z3443,(R Z6970 u64 64),Z3443,Z3443⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),Z4620,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1946,Z5446,Z1946,Z1946⟩,⟨(R u117 Z2744 117),Z6270,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3686,(R Z7226 u64 64),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3918 u93 93),Z7535,(R u4 Z152 4)⟩,⟨Z1183,(R (R Z5109 u86 86) u93 93),Z1183,Z1183⟩,⟨Z2213,(R (R Z5586 u93 93) u126 126),Z2213,Z2213⟩,⟨(R u121 Z2937 121),Z6518,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4294 u90 90),Z7777,(R u68 Z366 68)⟩,⟨(R Z1415 u32 32),(R Z5231 u93 93),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u48 Z2404 48),(R Z5812 u126 126),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3245,Z6734,Z3245,Z3245⟩⟩,⟨⟨(R u79 Z638 79),Z4481,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1789,(R Z5359 u90 90),Z1789,Z1789⟩,⟨Z2666,Z6046,Z2666,Z2666⟩,⟨Z3530,(R Z7026 u64 64),Z3530,Z3530⟩⟩,⟨⟨Z967,(R Z4682 u124 124),Z967,Z967⟩,⟨Z1975,Z5476,Z1975,Z1975⟩,⟨(R u53 Z2763 53),(R Z6320 u80 80),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3737,(R Z7331 u64 64),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4171 u86 86),Z7586,(R u68 Z171 68)⟩,⟨(R Z1231 u86 86),(R (R (R Z5145 u86 86) u103 103) u124 124),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u48 (R u42 Z2243 42) 48),Z5697,(R u48 (R u42 Z2243 42) 48),(R u48 (R u42 Z2243 42) 48)⟩,⟨(R u57 (R u42 Z2954 42) 57),Z6602,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4328 u103 103),Z7805,(R u65 Z421 65)⟩,⟨Z1571,(R Z5267 u103 103),Z1571,Z1571⟩,⟨(R u48 Z2459 48),(R (R Z5835 u124 124) u126 126),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3339,Z6818,Z3339,Z3339⟩⟩,⟨⟨(R u79 Z745 79),(R Z4534 u103 103),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u4 Z1834 4),(R (R Z5388 u90 90) u126 126),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2690,Z6114,Z2690,Z2690⟩,⟨Z3575,(R Z7079 u80 80),Z3575,Z3575⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4710 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u48 Z2038 48),Z5499,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u117 Z2834 117),Z6350,(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3786,(R (R Z7410 u64 64) u80 80),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3837,(R Z7458 u80 80),(R u65 Z26 65)⟩,⟨Z1129,(R (R Z5062 u86 86) u103 103),Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R (R Z5537 u93 93) u103 103),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2901,Z6442,Z2901,Z2901⟩⟩,⟨⟨(R Z249 u14 14),(R Z4212 u103 103),(R Z7659 u64 64),(R Z249 u14 14)⟩,⟨Z1346,(R Z5183 u86 86),Z1346,Z1346⟩,⟨Z2313,(R (R Z5730 u103 103) u126 126),Z2313,Z2313⟩,⟨(R u121 Z3041 121),Z6662,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u79 Z538 79),Z4368,(R Z7836 u64 64),(R u79 Z538 79)⟩,⟨(R u96 (R u94 Z1645 94) 96),Z5306,(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5923,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3413,(R Z6900 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z851 65),Z4602,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1903 117),(R (R Z5417 u90 90) u126 126),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2729 53),Z6186,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3642,Z7164,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3876,(R (R Z7485 u64 64) u80 80),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1161,(R (R Z5091 u86 86) u103 103),Z1161,Z1161⟩,⟨(R u42 Z2158 42),(R Z5565 u93 93),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u57 Z2921 57),(R Z6490 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z334,(R Z4254 u90 90),(R Z7711 u64 64),Z334⟩,⟨Z1389,(R (R Z5206 u90 90) u126 126),Z1389,Z1389⟩,⟨(R u42 Z2353 42),(R Z5793 u124 124),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6697 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4410 u93 93) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1750,(R Z5326 u90 90),Z1750,Z1750⟩,⟨Z2634,Z6008,Z2634,Z2634⟩,⟨Z3470,(R Z6981 u64 64),Z3470,Z3470⟩⟩,⟨⟨Z940,Z4636,Z940,Z940⟩,⟨Z1952,(R Z5452 u126 126),Z1952,Z1952⟩,⟨(R u117 Z2751 117),Z6284,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3707,Z7243,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3966 u126 126),Z7544,(R u4 Z158 4)⟩,⟨Z1192,(R (R (R Z5113 u86 86) u93 93) u126 126),Z1192,Z1192⟩,⟨Z2221,(R (R Z5660 u103 103) u124 124),Z2221,Z2221⟩,⟨(R u121 Z2942 121),(R Z6529 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4304 u90 90) u124 124),Z7783,(R u68 Z379 68)⟩,⟨(R u96 Z1426 96),(R Z5247 u103 103),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2412,(R Z5816 u126 126),Z2412,Z2412⟩,⟨Z3259,(R Z6747 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u78 Z685 78),(R Z4502 u124 124),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1813 u103 103),(R (R Z5364 u90 90) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2670,Z6070,Z2670,Z2670⟩,⟨Z3540,(R Z7033 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R u4 Z973 4),Z4689,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1984,Z5480,Z1984,Z1984⟩,⟨Z2806,(R Z6328 u80 80),Z2806,Z2806⟩,⟨Z3756,(R Z7369 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z175,(R Z4175 u86 86),Z7601,Z175⟩,⟨(R u57 Z1248 57),(R Z5159 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2249 48),(R Z5703 u126 126),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z2999,Z6618,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z428 65),Z4345,(R Z7817 u64 64),(R u65 Z428 65)⟩,⟨(R u96 (R u79 Z1585 79) 96),(R Z5282 u124 124),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨(R u48 Z2467 48),(R Z5855 u126 126),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3353,(R Z6828 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z749 79),(R Z4539 u103 103),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u68 Z1848 68),(R (R Z5394 u90 90) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2699,Z6138,Z2699,Z2699⟩,⟨Z3585,Z7091,Z3585,Z3585⟩⟩,⟨⟨(R u68 Z1012 68),Z4718,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u48 Z2045 48),(R Z5503 u124 124),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u117 Z2847 117),Z6370,(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3794,(R Z7418 u80 80),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3808,(R Z7429 u80 80),(R u1 Z9 1)⟩,⟨(R u53 Z1027 53),(R Z4725 u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2072,(R Z5508 u126 126),Z2072,Z2072⟩,⟨(R Z2881 u64 64),Z6386,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4186 u86 86),Z7618,(R u1 Z186 1)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5166 u86 86),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u48 Z2259 48),(R Z5717 u103 103),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u57 Z3010 57),Z6638,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4354,Z7823,(R Z461 u14 14)⟩,⟨(R u79 Z1596 79),(R Z5289 u124 124),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R (R u48 Z2478 48) u64 64),(R Z5862 u126 126),(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3373,Z6857,Z3373,Z3373⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R (R Z4545 u103 103) u126 126),(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R u68 Z1859 68),(R (R Z5405 u90 90) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2715,Z6150,Z2715,Z2715⟩,⟨Z3594,(R Z7117 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3858,(R Z7474 u80 80),(R u65 Z31 65)⟩,⟨Z1137,(R (R Z5073 u86 86) u90 90),Z1137,Z1137⟩,⟨(R u121 Z2126 121),(R Z5551 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2906,Z6469,Z2906,Z2906⟩⟩,⟨⟨(R u78 Z269 78),Z4230,Z7674,(R u78 Z269 78)⟩,⟨Z1358,(R (R Z5188 u86 86) u126 126),Z1358,Z1358⟩,⟨Z2321,(R (R Z5744 u103 103) u124 124),Z2321,Z2321⟩,⟨(R Z3075 u64 64),Z6673,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4380 u93 93) u103 103),(R Z7842 u64 64),(R u4 Z554 4)⟩,⟨(R u1 Z1663 1),(R Z5311 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,Z5966,Z2585,Z2585⟩,⟨Z3422,(R (R Z6945 u64 64) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z882,(R Z4612 u124 124),Z882,Z882⟩,⟨Z1924,(R Z5426 u93 93),Z1924,Z1924⟩,⟨(R u117 Z2737 117),Z6214,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3671,(R Z7172 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3881,Z7501,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1174,(R Z5098 u86 86),Z1174,Z1174⟩,⟨Z2189,(R (R Z5579 u93 93) u126 126),Z2189,Z2189⟩,⟨(R u57 Z2929 57),Z6502,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4267 u90 90),(R Z7722 u64 64),(R u4 Z345 4)⟩,⟨Z1394,(R Z5219 u124 124),Z1394,Z1394⟩,⟨(R u48 Z2362 48),(R Z5805 u126 126),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3232 u64 64),(R Z6710 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z619,(R (R Z4416 u93 93) u126 126),Z619,Z619⟩,⟨(R Z1764 u106 106),(R (R Z5336 u90 90) u93 93),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2658,Z6020,Z2658,Z2658⟩,⟨Z3495,Z7010,Z3495,Z3495⟩⟩,⟨⟨Z952,Z4645,Z952,Z952⟩,⟨Z1965,(R Z5459 u103 103),Z1965,Z1965⟩,⟨(R u53 Z2756 53),(R Z6300 u80 80),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3716,(R Z7277 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4142 u86 86),(R Z7563 u64 64),(R u68 Z164 68)⟩,⟨(R Z1207 u32 32),(R Z5134 u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2236,(R Z5677 u124 124),Z2236,Z2236⟩,⟨(R u57 Z2947 57),Z6578,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4310 u90 90),Z7789,(R u1 Z395 1)⟩,⟨(R Z1471 u30 30),(R Z5259 u103 103),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u79 Z2440 79),Z5828,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨(R (R (R Z3311 u112 112) u124 124) u126 126),(R Z6781 u80 80),(R (R (R Z3311 u112 112) u124 124) u126 126),(R (R (R Z3311 u112 112) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4518 u103 103),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1818,(R (R (R Z5371 u90 90) u103 103) u126 126),Z1818,Z1818⟩,⟨Z2678,Z6082,Z2678,Z2678⟩,⟨Z3548,(R Z7052 u64 64),Z3548,Z3548⟩⟩,⟨⟨(R u4 Z984 4),Z4696,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2001,(R Z5486 u126 126),Z2001,Z2001⟩,⟨(R u53 Z2817 53),(R Z6336 u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3762,(R Z7391 u64 64),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3828,(R Z7438 u80 80),(R u1 Z18 1)⟩,⟨(R u117 Z1062 117),(R Z4729 u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z5527 u93 93),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨Z2890,Z6414,Z2890,Z2890⟩⟩,⟨⟨(R u65 Z202 65),Z4195,Z7624,(R u65 Z202 65)⟩,⟨Z1304,(R (R Z5170 u86 86) u126 126),Z1304,Z1304⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R Z5722 u103 103) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨(R u57 Z3014 57),Z6653,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4361 u126 126),Z7827,(R Z515 u15 15)⟩,⟨(R u96 (R u94 Z1633 94) 96),Z5299,(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5866 u124 124) u126 126),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3382,Z6874,Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4549 u103 103),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u68 Z1864 68),(R (R Z5410 u90 90) u126 126),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2721 53),Z6162,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3611,(R Z7127 u64 64),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z35,Z3862,(R (R Z7478 u64 64) u80 80),Z35⟩,⟨Z1151,(R (R Z5082 u86 86) u90 90),Z1151,Z1151⟩,⟨(R u42 Z2143 42),(R (R Z5556 u93 93) u124 124),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z2910,Z6474,Z2910,Z2910⟩⟩,⟨⟨(R Z302 u15 15),(R Z4242 u124 124),Z7679,(R Z302 u15 15)⟩,⟨Z1367,(R (R Z5192 u86 86) u126 126),Z1367,Z1367⟩,⟨Z2345,(R (R Z5748 u103 103) u126 126),Z2345,Z2345⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6680,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4392 u93 93),Z7846,(R u4 Z561 4)⟩,⟨(R u65 Z1700 65),(R (R Z5316 u90 90) u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2607,Z5978,Z2607,Z2607⟩,⟨Z3428,Z6965,Z3428,Z3428⟩⟩,⟨⟨(R Z913 u86 86),(R Z4616 u126 126),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1939,(R Z5430 u93 93),Z1939,Z1939⟩,⟨(R u117 Z2741 117),(R Z6234 u80 80),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3682,(R Z7197 u80 80),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3885,Z7516,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1180,(R (R Z5103 u86 86) u93 93),Z1180,Z1180⟩,⟨Z2207,(R Z5583 u93 93),Z2207,Z2207⟩,⟨(R u121 Z2934 121),Z6513,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4282 u90 90),(R Z7729 u64 64),(R u4 Z352 4)⟩,⟨Z1404,(R Z5226 u93 93),Z1404,Z1404⟩,⟨Z2401,(R Z5809 u126 126),Z2401,Z2401⟩,⟨Z3237,(R Z6730 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4420 u93 93),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1782,(R (R Z5352 u90 90) u103 103),Z1782,Z1782⟩,⟨Z2662,Z6030,Z2662,Z2662⟩,⟨Z3505,(R Z7021 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z961,Z4674,Z961,Z961⟩,⟨Z1972,(R Z5463 u103 103),Z1972,Z1972⟩,⟨(R u53 Z2760 53),(R Z6308 u80 80),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3722,(R Z7289 u64 64),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4158 u86 86),Z7576,(R u68 Z168 68)⟩,⟨(R u96 Z1217 96),(R (R Z5139 u86 86) u103 103),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2240,(R Z5685 u126 126),Z2240,Z2240⟩,⟨(R u57 Z2951 57),Z6589,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4316 u93 93),(R Z7796 u64 64),(R u1 Z402 1)⟩,⟨Z1564,(R Z5264 u103 103),Z1564,Z1564⟩,⟨(R u48 Z2455 48),(R Z5832 u124 124),(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3327,Z6794,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z742 79),(R Z4524 u103 103),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u4 Z1828 4),(R Z5385 u90 90),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2683,(R Z6100 u64 64),Z2683,Z2683⟩,⟨Z3566,(R Z7071 u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u4 Z990 4),(R Z4704 u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u48 Z2032 48),(R Z5496 u124 124),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u53 Z2821 53),(R (R Z6345 u64 64) u80 80),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3778,(R Z7405 u80 80),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3832,(R (R Z7443 u64 64) u80 80),(R u65 Z23 65)⟩,⟨(R Z1098 u30 30),(R (R Z5057 u86 86) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z5531 u93 93),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z2896,Z6426,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z214 65),(R Z4200 u93 93),(R Z7632 u64 64),(R u65 Z214 65)⟩,⟨(R Z1313 u30 30),(R (R Z5180 u86 86) u124 124),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2295,(R Z5727 u103 103),Z2295,Z2295⟩,⟨(R u121 Z3038 121),Z6658,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u79 Z526 79),Z4365,Z7833,(R u79 Z526 79)⟩,⟨(R u96 Z1639 96),Z5303,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5870 u124 124),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3388,(R Z6882 u64 64),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z843 65),Z4590,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1885 53),(R Z5414 u90 90),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2725 53),(R Z6176 u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3633,Z7158,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3873,(R (R Z7482 u64 64) u80 80),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1156,(R (R Z5087 u86 86) u90 90),Z1156,Z1156⟩,⟨(R u42 Z2151 42),(R Z5562 u93 93),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z2917 57),Z6484,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u79 Z315 79),Z4250,(R Z7687 u64 64),(R u79 Z315 79)⟩,⟨Z1381,(R Z5200 u90 90),Z1381,Z1381⟩,⟨(R u48 (R u42 Z2349 42) 48),(R (R Z5752 u103 103) u126 126),(R u48 (R u42 Z2349 42) 48),(R u48 (R u42 Z2349 42) 48)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6690,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4403 u93 93),(R Z7851 u64 64),(R u68 Z574 68)⟩,⟨(R u42 Z1729 42),(R Z5323 u90 90),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2611,Z5998,Z2611,Z2611⟩,⟨Z3445,Z6976,Z3445,Z3445⟩⟩,⟨⟨Z917,Z4630,Z917,Z917⟩,⟨Z1948,Z5448,Z1948,Z1948⟩,⟨(R u117 Z2745 117),Z6272,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3691,Z7233,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3954,(R Z7538 u64 64),(R u4 Z153 4)⟩,⟨Z1185,(R (R Z5110 u86 86) u93 93),Z1185,Z1185⟩,⟨Z2215,(R Z5654 u103 103),Z2215,Z2215⟩,⟨(R u121 Z2938 121),Z6521,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4298 u90 90),Z7779,(R u68 Z367 68)⟩,⟨(R Z1419 u32 32),(R (R Z5232 u93 93) u124 124),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u48 Z2406 48),Z5813,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3246,Z6736,Z3246,Z3246⟩⟩,⟨⟨(R u79 Z640 79),Z4483,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1790,(R (R Z5360 u90 90) u124 124),Z1790,Z1790⟩,⟨Z2667,Z6050,Z2667,Z2667⟩,⟨Z3531,Z7028,Z3531,Z3531⟩⟩,⟨⟨Z968,(R Z4684 u124 124),Z968,Z968⟩,⟨Z1976,Z5477,Z1976,Z1976⟩,⟨(R u117 Z2780 117),(R Z6322 u80 80),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3738,Z7338,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4172 u86 86),(R Z7587 u64 64),(R u68 Z172 68)⟩,⟨Z1235,(R (R (R Z5146 u86 86) u103 103) u126 126),Z1235,Z1235⟩,⟨(R u42 Z2245 42),(R Z5700 u126 126),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u57 Z2955 57),Z6606,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4334,(R Z7807 u64 64),(R u65 Z422 65)⟩,⟨(R (R Z1577 u15 15) u32 32),Z5277,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R u48 Z2461 48),(R Z5836 u124 124),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3341,Z6821,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z746 79),(R Z4536 u103 103),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u4 Z1836 4),(R Z5389 u90 90),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2692,Z6118,Z2692,Z2692⟩,⟨Z3579,(R Z7080 u80 80),Z3579,Z3579⟩⟩,⟨⟨(R u68 Z1006 68),(R Z4712 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u48 Z2039 48),(R Z5500 u124 124),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u117 Z2836 117),Z6354,(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3787,(R Z7412 u80 80),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3839,(R (R Z7460 u64 64) u80 80),(R u65 Z27 65)⟩,⟨Z1130,(R Z5067 u86 86),Z1130,Z1130⟩,⟨(R u57 Z2097 57),(R (R Z5538 u93 93) u103 103),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2902,(R Z6446 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R Z250 u14 14),Z4218,Z7661,(R Z250 u14 14)⟩,⟨Z1347,(R (R Z5184 u86 86) u124 124),Z1347,Z1347⟩,⟨Z2316,(R Z5731 u103 103),Z2316,Z2316⟩,⟨Z3061,Z6664,Z3061,Z3061⟩⟩,⟨⟨Z543,(R Z4374 u93 93),Z7837,Z543⟩,⟨(R u96 (R u94 Z1647 94) 96),(R Z5307 u124 124),(R u96 (R u94 Z1647 94) 96),(R u96 (R u94 Z1647 94) 96)⟩,⟨Z2560,Z5935,Z2560,Z2560⟩,⟨Z3415,(R Z6916 u64 64),Z3415,Z3415⟩⟩,⟨⟨Z859,Z4604,Z859,Z859⟩,⟨(R u117 Z1905 117),(R Z5419 u93 93),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2731 53),Z6190,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3644,Z7165,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3877,(R Z7486 u80 80),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1163,(R Z5093 u86 86),Z1163,Z1163⟩,⟨(R u42 Z2159 42),(R (R Z5575 u93 93) u126 126),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u57 Z2922 57),(R Z6491 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4258 u90 90) u93 93),(R Z7717 u64 64),(R u4 Z335 4)⟩,⟨Z1390,(R Z5207 u90 90),Z1390,Z1390⟩,⟨(R u42 Z2354 42),(R Z5794 u126 126),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z6698 u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4412 u93 93) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1760 u106 106),(R (R Z5328 u90 90) u93 93),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2635,Z6009,Z2635,Z2635⟩,⟨Z3471,(R Z6991 u64 64),Z3471,Z3471⟩⟩,⟨⟨Z941,(R Z4638 u124 124),Z941,Z941⟩,⟨Z1954,Z5453,Z1954,Z1954⟩,⟨(R u117 Z2752 117),Z6286,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3708,(R Z7247 u64 64),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4122 u86 86),Z7552,(R u68 Z160 68)⟩,⟨Z1195,(R (R Z5114 u86 86) u93 93),Z1195,Z1195⟩,⟨Z2222,(R (R Z5661 u103 103) u126 126),Z2222,Z2222⟩,⟨(R u121 Z2943 121),(R Z6530 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z384 u80 80),(R (R Z4305 u90 90) u126 126),Z7784,(R Z384 u80 80)⟩,⟨(R (R Z1444 u90 90) u124 124),Z5249,(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,⟨Z2413,Z5823,Z2413,Z2413⟩,⟨Z3260,Z6758,Z3260,Z3260⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R Z4506 u126 126),(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨(R Z1814 u103 103),(R (R Z5365 u90 90) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2671,Z6074,Z2671,Z2671⟩,⟨Z3543,(R Z7035 u64 64),Z3543,Z3543⟩⟩,⟨⟨(R u4 Z976 4),Z4690,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1986,Z5482,Z1986,Z1986⟩,⟨(R u53 Z2807 53),(R Z6329 u80 80),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3758,Z7385,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4176 u86 86),Z7602,(R u1 Z176 1)⟩,⟨(R u57 Z1251 57),(R Z5161 u86 86),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u48 (R u42 Z2253 42) 48),Z5704,(R u48 (R u42 Z2253 42) 48),(R u48 (R u42 Z2253 42) 48)⟩,⟨(R u57 Z3000 57),Z6622,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z436,Z4346,Z7818,Z436⟩,⟨(R u96 Z1586 96),(R Z5283 u126 126),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u48 Z2469 48),Z5856,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3355,Z6833,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z750 79),(R Z4540 u103 103),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u68 Z1851 68),(R (R Z5395 u90 90) u126 126),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2704,Z6142,Z2704,Z2704⟩,⟨Z3586,(R Z7106 u64 64),Z3586,Z3586⟩⟩,⟨⟨(R u68 Z1013 68),Z4719,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u48 Z2047 48),(R Z5504 u126 126),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2857 u103 103),Z6374,(R Z2857 u103 103),(R Z2857 u103 103)⟩,⟨Z3799,(R Z7421 u80 80),Z3799,Z3799⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33094 ok33094)
