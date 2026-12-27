import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s29682 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8926396470) (lf 155653) (lf 155653)) (node (lf 33538393350181) (lf 1144009971319881774) (lf 33538393350181) (lf 33538393350181)) (node (lf 5839151171) (lf 1135026961187209306) (lf 5839151171) (lf 5839151171)) (node (lf 137454121795762) (lf 738668408375377934) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 42333143932939) (lf 139646903238768) (lf 42333143932939) (lf 42333143932939)) (node (lf 93091568025196665124454420) (lf 1144016568389681204) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 68725987057755) (lf 1022408384944848918) (lf 68725987057755) (lf 68725987057755)) (node (lf 3162391) (lf 693636810148102166) (lf 3162391) (lf 3162391))) (node (node (lf 5838921751) (lf 1135019264605519900) (lf 5838921751) (lf 5838921751)) (node (lf 13490495683) (lf 1144034160575987766) (lf 13490495683) (lf 13490495683)) (node (lf 6510338129) (lf 1022438073504071728) (lf 6510338129) (lf 6510338129)) (node (lf 3440975) (lf 8117450182627737239578) (lf 3440975) (lf 3440975))) (node (node (lf 4228046863) (lf 1035922479140749356) (lf 4228046863) (lf 4228046863)) (node (lf 121509793849485) (lf 9371909871923351961676) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056431) (lf 8117261023746805940236) (lf 2056431) (lf 2056431)) (node (lf 3408255) (lf 882802288551772208) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1597587) (lf 1008918475643289676) (lf 1597587) (lf 1597587)) (node (lf 130303739076749) (lf 8486421103894734667822) (lf 130303739076749) (lf 130303739076749)) (node (lf 120960373522580) (lf 9372081021903331885156) (lf 120960373522580) (lf 120960373522580)) (node (lf 2056411) (lf 936826793187852302) (lf 2056411) (lf 2056411))) (node (node (lf 96216999387275) (lf 94565516541980) (lf 96216999387275) (lf 96216999387275)) (node (lf 1126003273486450858) (lf 1135024762163740724) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 15101305037) (lf 1130506870898262042) (lf 15101305037) (lf 15101305037)) (node (lf 3162407) (lf 738672806421889046) (lf 3162407) (lf 3162407))) (node (node (lf 6107389979) (lf 1026940568519524380) (lf 6107389979) (lf 6107389979)) (node (lf 127008023044291) (lf 8043699252721969889338) (lf 127008023044291) (lf 127008023044291)) (node (lf 123709958095056) (lf 999902478013808700) (lf 123709958095056) (lf 123709958095056)) (node (lf 3359067) (lf 792721499508572192) (lf 3359067) (lf 3359067))) (node (node (lf 11476967587) (lf 9298077842039919706156) (lf 11476967587) (lf 11476967587)) (node (lf 52232238784583) (lf 1144026463994773580) (lf 52232238784583) (lf 52232238784583)) (node (lf 7315693613) (lf 7231916387398939181068) (lf 7315693613) (lf 7315693613)) (node (lf 123154362794012) (lf 999902477678215228) (lf 123154362794012) (lf 123154362794012)))) (node (node (node (lf 1237127) (lf 1008923973201428566) (lf 1237127) (lf 1237127)) (node (lf 91277957943849737030778894) (lf 9371927869829187059758) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122060220809414) (lf 1022420478901846028) (lf 122060220809414) (lf 122060220809414)) (node (lf 115457101795695841518534718) (lf 6493947549655459119124) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 5436088337) (lf 3624304668) (lf 5436088337) (lf 5436088337)) (node (lf 11658617006051033448476) (lf 138546787516468) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 52232909938767) (lf 124805307678752) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522869) (lf 891795194289569814) (lf 3522869) (lf 3522869))) (node (node (lf 33537051025421) (lf 138546787516444) (lf 33537051025421) (lf 33537051025421)) (node (lf 1646791) (lf 9298122885732774887482) (lf 1646791) (lf 1646791)) (node (lf 15906676933) (lf 1130524466708447312) (lf 15906676933) (lf 15906676933)) (node (lf 3424615) (lf 8191246169420499304480) (lf 3424615) (lf 3424615))) (node (node (lf 125355869642884) (lf 981879284283686956) (lf 125355869642884) (lf 125355869642884)) (node (lf 122609439695047) (lf 1026933972255146062) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523735143) (lf 5903624714399380570126) (lf 8523735143) (lf 8523735143)) (node (lf 1008900883591462956) (lf 999913472794493008) (lf 1008900883591462956) (lf 1008900883591462956)))) (node (node (node (lf 1138699) (lf 1026943869403299936) (lf 1138699) (lf 1138699)) (node (lf 97318524526737) (lf 113254932594740) (lf 97318524526737) (lf 97318524526737)) (node (lf 104576584816600607743361050) (lf 1022420479036063758) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178761) (lf 792714902438805524) (lf 3178761) (lf 3178761))) (node (node (lf 1812127763) (lf 139646432886812) (lf 1812127763) (lf 1812127763)) (node (lf 1548465) (lf 1008918473160097846) (lf 1548465) (lf 1548465)) (node (lf 122610245099727) (lf 1022431475628900388) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178821) (lf 8191075029336124031002) (lf 3178821) (lf 3178821))) (node (node (lf 2214813719) (lf 927836086473228332) (lf 2214813719) (lf 2214813719)) (node (lf 14698504387) (lf 9298194943326812946490) (lf 14698504387) (lf 14698504387)) (node (lf 893027) (lf 666609714825691148) (lf 893027) (lf 893027)) (node (lf 3424627) (lf 8191246171619522560036) (lf 3424627) (lf 3424627))) (node (node (lf 1400875) (lf 95661135921198) (lf 1400875) (lf 1400875)) (node (lf 101553901350691461298454544) (lf 1026938370301657174) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974965) (lf 5903651735997144842254) (lf 974965) (lf 974965)) (lf 1144009971924451374)))) (node (node (node (node (lf 1138821) (lf 139646903238710) (lf 1138821) (lf 1138821)) (node (lf 33538124849165) (lf 8043618181331607306286) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728707) (lf 1026943867859796064) (lf 1728707) (lf 1728707)) (node (lf 8523800679) (lf 747675609374965774) (lf 8523800679) (lf 8523800679))) (node (node (lf 81000834017446539126980612) (lf 1144052852877934716) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11437512784544503578646) (lf 1035940071326974004) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 68725718605853) (lf 124804636590102) (lf 68725718605853) (lf 68725718605853)) (node (lf 3490077) (lf 8117261029244364079126) (lf 3490077) (lf 3490077))) (node (node (lf 14362534022) (lf 1008919572671741980) (lf 14362534022) (lf 14362534022)) (node (lf 13758963909) (lf 1135030259721961526) (lf 13758963909) (lf 13758963909)) (node (lf 6510321753) (lf 138001326260284) (lf 6510321753) (lf 6510321753)) (node (lf 3244369) (lf 936833390794637338) (lf 3244369) (lf 3244369))) (node (node (lf 10551960982613844508694) (lf 7527109346167288709164) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 121510062301325) (lf 9371927886321861476428) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859755) (lf 720652910354235404) (lf 1859755) (lf 1859755)) (node (lf 3539327) (lf 999895880608235568) (lf 3539327) (lf 3539327)))) (node (node (node (lf 172037) (lf 1135019265344110668) (lf 172037) (lf 172037)) (node (lf 8707655931444491223180) (lf 8265069182209072152622) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232775721031) (lf 1144052852273938544) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389566525) (lf 7674737325460087685134) (lf 8389566525) (lf 8389566525))) (node (node (lf 7600842263877932630150) (lf 95661135872028) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1126002723126591642) (lf 119854284357684) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1135030266232520908) (lf 1022431474957811738) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3457325) (lf 8117315072439892623382) (lf 3457325) (lf 3457325))) (node (node (lf 102264984453258) (lf 1144034160575987740) (lf 102264984453258) (lf 102264984453258)) (node (lf 8486466154191170060422) (lf 918836586081779770) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 827491) (lf 16845045822) (lf 827491) (lf 827491)) (node (lf 3490139) (lf 7674692299359418548256) (lf 3490139) (lf 3490139))) (node (node (lf 12013887651) (lf 927836088755142700) (lf 12013887651) (lf 12013887651)) (node (lf 52232104501263) (lf 963883577471844430) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980484325) (lf 8117414146134136815628) (lf 16980484325) (lf 16980484325)) (node (lf 138547391594524) (lf 936857579513495614) (lf 138547391594524) (lf 138547391594524)))) (node (node (node (lf 335889) (lf 1135024762768031830) (lf 335889) (lf 335889)) (node (lf 792729753094504590) (lf 9298167915131978907694) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 999917328870719638) (lf 1022431474018287628) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204511707358) (lf 8117261028144852451348) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 11879456911) (lf 119852807651356) (lf 11879456911) (lf 11879456911)) (node (lf 16980091053) (lf 927843783054671926) (lf 16980091053) (lf 16980091053)) (node (lf 6376087631) (lf 1022431475360464928) (lf 6376087631) (lf 6376087631)) (node (lf 3506487) (lf 999881586957074454) (lf 3506487) (lf 3506487))) (node (node (lf 33537319477269) (lf 783720896786710572) (lf 33537319477269) (lf 33537319477269)) (node (lf 1663051) (lf 981886980865081402) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 1130525567025397852) (lf 1892455) (lf 1892455)) (node (lf 3359083) (lf 990879885126467616) (lf 3359083) (lf 3359083))) (node (node (lf 56628540203047) (lf 1008900882047959084) (lf 56628540203047) (lf 56628540203047)) (node (lf 8781650092566125297862) (lf 1144027563506401358) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523735087) (lf 7674512145478718750734) (lf 8523735087) (lf 8523735087)) (lf 1144008872278605868))) (node (node (node (lf 9597722763) (lf 1135030260326170720) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 126450682740788) (lf 1466419) (lf 1466419)) (node (lf 122610379350171) (lf 1022439170734014478) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293449) (lf 7674692292762348781588) (lf 3293449) (lf 3293449))) (node (node (lf 14161191059) (lf 1008908577555300380) (lf 14161191059) (lf 14161191059)) (node (lf 12617908384) (lf 1144026463994478646) (lf 12617908384) (lf 12617908384)) (node (lf 9371954918371161194702) (lf 1022420480646676518) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3342661) (lf 6936768489915630878746) (lf 3342661) (lf 3342661))) (node (node (lf 2214780943) (lf 1026915279751774252) (lf 2214780943) (lf 2214780943)) (node (lf 42336231399437) (lf 9372080998813587701818) (lf 42336231399437) (lf 42336231399437)) (node (lf 909387) (lf 8191020978444014092300) (lf 909387) (lf 909387)) (node (lf 3449251) (lf 8117360117232259432486) (lf 3449251) (lf 3449251))) (node (node (lf 11745468587) (lf 1008901980485484590) (lf 11745468587) (lf 11745468587)) (node (lf 114912858316945) (lf 1135024762163953750) (lf 114912858316945) (lf 114912858316945)) (node (lf 974947) (lf 693632412101591054) (lf 974947) (lf 974947)) (lf 123154362794036)))) (node (node (node (node (lf 1138823) (lf 1035930177802911802) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307651596) (lf 837765195719196718) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430134419) (lf 9371981940512506298464) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 7674638246268285353998) (lf 7986798647) (lf 7986798647))) (node (node (lf 918813498284261508) (lf 837764092583575580) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34638710399003) (lf 1008919572671742004) (lf 34638710399003) (lf 34638710399003)) (node (lf 68725718491165) (lf 124804636803094) (lf 68725718491165) (lf 68725718491165)) (node (lf 3473695) (lf 6936696430122569564182) (lf 3473695) (lf 3473695))) (node (node (lf 5972893719) (lf 1144027563506122780) (lf 5972893719) (lf 5972893719)) (node (lf 1630279) (lf 126451354222646) (lf 1630279) (lf 1630279)) (node (lf 6510288977) (lf 1022425979681292348) (lf 6510288977) (lf 6510288977)) (node (lf 3424599) (lf 999883785980543002) (lf 3424599) (lf 3424599))) (node (node (lf 1318945) (lf 8412553061706957799468) (lf 1318945) (lf 1318945)) (node (lf 130306960629901) (lf 9298167931624653324364) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224444023323630321834) (lf 8191075021639542636556) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 8925904924) (lf 103359999098940) (lf 8925904924) (lf 8925904924)))) (node (node (node (lf 1220741) (lf 981897977524863054) (lf 1220741) (lf 1220741)) (node (lf 1433647) (lf 9371873826633658515502) (lf 1433647) (lf 1433647)) (node (lf 52232641372183) (lf 1022401787203895308) (lf 52232641372183) (lf 52232641372183)) (node (lf 139105000063196) (lf 8191345238716696985614) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 1140973581) (lf 963865983540641820) (lf 1140973581) (lf 1140973581)) (node (lf 68723570860085) (lf 1035951066443415604) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701915) (lf 1022439171539320858) (lf 69825498701915) (lf 69825498701915)) (node (lf 3506479) (lf 8117360108436166410262) (lf 3506479) (lf 3506479))) (node (node (lf 981886983751221386) (lf 1135030259721961500) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4899528773) (lf 927843785336537146) (lf 4899528773) (lf 4899528773)) (node (lf 1876195) (lf 1022431477776384068) (lf 1876195) (lf 1876195)) (node (lf 3514795) (lf 882793492458749984) (lf 3514795) (lf 3514795))) (node (node (lf 55528894308389) (lf 8412679162496524402732) (lf 55528894308389) (lf 55528894308389)) (node (lf 100949364644899552838074382) (lf 8412697195586731589710) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980484269) (lf 990868890009976844) (lf 16980484269) (lf 16980484269)) (node (lf 94566925893676) (lf 990906273405468734) (lf 94566925893676) (lf 94566925893676)))) (node (node (node (lf 598057) (lf 1008926172224684122) (lf 598057) (lf 598057)) (node (lf 1071953480082833550) (lf 1035923579323858990) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1549287205854838808) (lf 1130525561656688652) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 8389533793) (lf 720657308400746516) (lf 8389533793) (lf 8389533793))) (node (node (lf 14026940557) (lf 138546787024924) (lf 14026940557) (lf 14026940557)) (node (lf 69823216705591) (lf 1026922976333217846) (lf 69823216705591) (lf 69823216705591)) (node (lf 8523604055) (lf 1130525562998865952) (lf 8523604055) (lf 8523604055)) (node (lf 3440955) (lf 8191345243114743496726) (lf 3440955) (lf 3440955))) (node (node (lf 51131384602653) (lf 8043564137036567134252) (lf 51131384602653) (lf 51131384602653)) (node (lf 6107553867) (lf 8486511182484352008250) (lf 6107553867) (lf 6107553867)) (node (lf 16040911047) (lf 639588117061419020) (lf 16040911047) (lf 16040911047)) (node (lf 3539307) (lf 6936768495413189017636) (lf 3539307) (lf 3539307))) (node (node (lf 95668720124038) (lf 1026915280557473836) (lf 95668720124038) (lf 95668720124038)) (node (lf 8781650092566125265038) (lf 981902374027870294) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040911023) (lf 5903633721598635327502) (lf 16040911023) (lf 16040911023)) (lf 963865986829303854))) (node (node (node (lf 10403045515) (lf 125353251962980) (lf 10403045515) (lf 10403045515)) (node (lf 12550824099) (lf 918836583665713204) (lf 12550824099) (lf 12550824099)) (node (lf 122610245001371) (lf 1022405086275698708) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 990873288056487956) (lf 3260685) (lf 3260685))) (node (node (lf 12013756563) (lf 1135009369000722460) (lf 12013756563) (lf 12013756563)) (node (lf 13624713411) (lf 1135020364117164086) (lf 13624713411) (lf 13624713411)) (node (lf 1144037465621446862) (lf 1022431475763118118) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3375437) (lf 846761396502233114) (lf 3375437) (lf 3375437))) (node (node (lf 6375612431) (lf 1144008871808237612) (lf 6375612431) (lf 6375612431)) (node (lf 51132458639373) (lf 8486430127586663841868) (lf 51132458639373) (lf 51132458639373)) (node (lf 614443) (lf 675616914080448524) (lf 614443) (lf 614443)) (node (lf 3391869) (lf 990883183661137958) (lf 3391869) (lf 3391869))) (node (node (lf 11745452195) (lf 1144009971319865390) (lf 11745452195) (lf 11745452195)) (node (lf 123709085556881) (lf 1008926170815397978) (lf 123709085556881) (lf 123709085556881)) (node (lf 811059) (lf 8191048001141289992206) (lf 811059) (lf 811059)) (lf 139646903238708)))) (node (node (node (node (lf 1204363) (lf 1144016568860000314) (lf 1204363) (lf 1204363)) (node (lf 103915460059277) (lf 7896125293534955274286) (lf 103915460059277) (lf 103915460059277)) (node (lf 14832672917) (lf 1035953266137808996) (lf 14832672917) (lf 14832672917)) (node (lf 1007707) (lf 7674692289463813898254) (lf 1007707) (lf 1007707))) (node (node (lf 5301739535) (lf 981879282806915100) (lf 5301739535) (lf 5301739535)) (node (lf 94905178115550791936065562) (lf 1144027563506122804) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 139103322218715) (lf 1022405086678351898) (lf 139103322218715) (lf 139103322218715)) (node (lf 3244321) (lf 720658409657204758) (lf 3244321) (lf 3244321))) (node (node (lf 1269787) (lf 117655261069340) (lf 1269787) (lf 1269787)) (node (lf 98531217821732469624815622) (lf 139646433361974) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025212113) (lf 103360737509436) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211609) (lf 8117306070738196004896) (lf 3211609) (lf 3211609))) (node (node (lf 15033704592) (lf 9371783753541599313964) (lf 15033704592) (lf 15033704592)) (node (lf 8707854109071898132620) (lf 1035940071998275660) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194637) (lf 6936723446222775697420) (lf 7584194637) (lf 7584194637)) (node (lf 113258757996572) (lf 8191246184813662093372) (lf 113258757996572) (lf 113258757996572)))) (node (node (node (lf 188423) (lf 1144027563976278094) (lf 188423) (lf 188423)) (node (lf 25841409253391) (lf 9371909855430677545006) (lf 25841409253391) (lf 25841409253391)) (node (lf 122609976631495) (lf 1022407284762116108) (lf 122609976631495) (lf 122609976631495)) (node (lf 2089087) (lf 7674521155976508391444) (lf 2089087) (lf 2089087))) (node (node (lf 2214731789) (lf 1035923578652311580) (lf 2214731789) (lf 2214731789)) (node (lf 33538661785629) (lf 1144039658134208564) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510338135) (lf 1022413883174158368) (lf 6510338135) (lf 6510338135)) (node (lf 3309873) (lf 7674692293861860409366) (lf 3309873) (lf 3309873))) (node (node (lf 51129505521691) (lf 1144039658134208540) (lf 51129505521691) (lf 51129505521691)) (node (lf 5973286981) (lf 8265105217603160948794) (lf 5973286981) (lf 5973286981)) (node (lf 1876069) (lf 1022431477910601798) (lf 1876069) (lf 1876069)) (node (lf 3457381) (lf 990879885126254624) (lf 3457381) (lf 3457381))) (node (node (lf 125905692565667) (lf 9371909854331165917228) (lf 125905692565667) (lf 125905692565667)) (node (lf 131405666967751) (lf 8486511193479468286030) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211047) (lf 8191291194421656813580) (lf 7584211047) (lf 7584211047)) (node (lf 927836090298646572) (lf 990900775847395398) (lf 927836090298646572) (lf 927836090298646572)))) (node (node (node (lf 1187973) (lf 1135026961925505114) (lf 1187973) (lf 1187973)) (node (lf 11215841098488869093392) (lf 1144009971320356910) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 51133398212635) (lf 1022405085873045518) (lf 51133398212635) (lf 51133398212635)) (node (lf 3416479) (lf 8191075026037589147668) (lf 3416479) (lf 3416479))) (node (node (lf 7674638256168252850316) (lf 117653515976732) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228309039) (lf 1144016568389681206) (lf 4228309039) (lf 4228309039)) (node (lf 140202833862875) (lf 124805576114212) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309885) (lf 720660606935629850) (lf 3309885) (lf 3309885))) (node (node (lf 51131384569869) (lf 9371729710346070769708) (lf 51131384569869) (lf 51131384569869)) (node (lf 13758980235) (lf 8486529196882861523002) (lf 13758980235) (lf 13758980235)) (node (lf 1892553) (lf 5682263784414951669772) (lf 1892553) (lf 1892553)) (node (lf 3482023) (lf 846766894060372004) (lf 3482023) (lf 3482023))) (node (node (lf 1035923583015338118) (lf 9371981911925203976236) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62127843434573) (lf 8486511197877514797142) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211025) (lf 7674521152677973508110) (lf 7584211025) (lf 7584211025)) (lf 95666572230702))) (node (node (node (lf 13624369291) (lf 1144039658738401380) (lf 13624369291) (lf 13624369291)) (node (lf 29140480991253) (lf 1008908577555300404) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224362949183415074970) (lf 1022431474555158548) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195157) (lf 8191345242015231868948) (lf 3195157) (lf 3195157))) (node (node (lf 83417800140907063963435012) (lf 981896874993221660) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1613893) (lf 1008926169741606966) (lf 1613893) (lf 1613893)) (node (lf 6510338141) (lf 1130506872374657072) (lf 6510338141) (lf 6510338141)) (node (lf 3490125) (lf 936833390257618970) (lf 3490125) (lf 3490125))) (node (node (lf 6375563287) (lf 963864884029079596) (lf 6375563287) (lf 6375563287)) (node (lf 100344827939107644646129676) (lf 8265105227498765598796) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056429) (lf 6493947545257412608012) (lf 2056429) (lf 2056429)) (node (lf 3506557) (lf 7674692308155511570480) (lf 3506557) (lf 3506557))) (node (node (lf 12550758539) (lf 981880382318624814) (lf 12550758539) (lf 12550758539)) (node (lf 1008921229322158224) (lf 1026940569324912730) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056403) (lf 7674566188674247294990) (lf 2056403) (lf 2056403)) (lf 119855693643830))))) (node (node (node (node (node (lf 548869) (lf 7516635143) (lf 548869) (lf 548869)) (node (lf 26941055082509) (lf 7527109347266800336942) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107586627) (lf 1144034160576168026) (lf 6107586627) (lf 6107586627)) (node (lf 8389566565) (lf 8191093037137563779086) (lf 8389566565) (lf 8389566565))) (node (node (lf 42334217805837) (lf 139646433361927) (lf 42334217805837) (lf 42334217805837)) (node (lf 34638307680295) (lf 981896874993221684) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332555816989) (lf 846759199962005526) (lf 53332555816989) (lf 53332555816989)) (node (lf 3277079) (lf 7231817313704694988822) (lf 3277079) (lf 3277079))) (node (node (lf 84023517546404981246148614) (lf 1144026463994478620) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 13758931139) (lf 1026943867054456886) (lf 13758931139) (lf 13758931139)) (node (lf 53332689952801) (lf 1130524464560963632) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457359) (lf 8191237158922709663770) (lf 3457359) (lf 3457359))) (node (node (lf 6375530511) (lf 94565516623916) (lf 6375530511) (lf 6375530511)) (node (lf 121510062301381) (lf 8265123241897275113548) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958091) (lf 8191048000041778364428) (lf 1958091) (lf 1958091)) (node (lf 3441023) (lf 891809487940730928) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1597603) (lf 1008918475777507404) (lf 1597603) (lf 1597603)) (node (lf 130304812884109) (lf 918829989012013102) (lf 130304812884109) (lf 130304812884109)) (node (lf 14765555860) (lf 1135033558256975974) (lf 14765555860) (lf 14765555860)) (node (lf 2056379) (lf 78071231660046) (lf 2056379) (lf 2056379))) (node (node (lf 113811198713999) (lf 1135001672419213340) (lf 113811198713999) (lf 113811198713999)) (node (lf 1126003273486450842) (lf 1144031961552699444) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16980386013) (lf 137999044558874) (lf 16980386013) (lf 16980386013)) (node (lf 3211559) (lf 8117306065240637866006) (lf 3211559) (lf 3211559))) (node (node (lf 85232590957988797898440714) (lf 1035947767908483100) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 127008023109831) (lf 8265060181606887161914) (lf 127008023109831) (lf 127008023109831)) (node (lf 123709958095008) (lf 124807723647038) (lf 123709958095008) (lf 123709958095008)) (node (lf 3391835) (lf 8117360113933724549152) (lf 3391835) (lf 3391835))) (node (node (lf 12013838499) (lf 9371864818334892130348) (lf 12013838499) (lf 12013838499)) (node (lf 44535523106831) (lf 9372081008709192351820) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389501005) (lf 8191147079233580695564) (lf 8389501005) (lf 8389501005)) (node (lf 126452897726492) (lf 8191345264005464424508) (lf 126452897726492) (lf 126452897726492)))) (node (node (node (lf 1368199) (lf 1008923973335646294) (lf 1368199) (lf 1368199)) (node (lf 97318524477583) (lf 8412724199592309817390) (lf 97318524477583) (lf 97318524477583)) (node (lf 122060220809366) (lf 124803965501452) (lf 122060220809366) (lf 122060220809366)) (node (lf 17114808558) (lf 6936669407425293664276) (lf 17114808558) (lf 17114808558))) (node (node (lf 5436219409) (lf 102258474123292) (lf 5436219409) (lf 5436219409)) (node (lf 12685107373) (lf 139646433361972) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451415) (lf 137999447212064) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408183) (lf 936831191234363414) (lf 3408183) (lf 3408183))) (node (node (lf 51129237069837) (lf 139646433361948) (lf 51129237069837) (lf 51129237069837)) (node (lf 14027399365) (lf 9371909862027747311674) (lf 14027399365) (lf 14027399365)) (node (lf 15906676901) (lf 1022439175163199568) (lf 15906676901) (lf 15906676901)) (node (lf 3457383) (lf 936836689329520672) (lf 3457383) (lf 3457383))) (node (node (lf 1368103) (lf 9371927868729675431980) (lf 1368103) (lf 1368103)) (node (lf 131406606491847) (lf 1035941171509903438) (lf 131406606491847) (lf 131406606491847)) (node (lf 7449927759) (lf 6124985643284297842702) (lf 7449927759) (lf 7449927759)) (node (lf 1026915281966759980) (lf 8191345275000580702288) (lf 1026915281966759980) (lf 1026915281966759980)))) (node (node (node (lf 1006739467) (lf 1035951068658057312) (lf 1006739467) (lf 1006739467)) (node (lf 11879702673) (lf 117653515976756) (lf 11879702673) (lf 11879702673)) (node (lf 104576584825607806998102042) (lf 137998239252494) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211529) (lf 8117360107336654782484) (lf 3211529) (lf 3211529))) (node (node (lf 10134659219) (lf 927843783054671900) (lf 10134659219) (lf 10134659219)) (node (lf 1548449) (lf 1026932871938015286) (lf 1548449) (lf 1548449)) (node (lf 140202699612375) (lf 124805576327204) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195205) (lf 6936714446720102334490) (lf 3195205) (lf 3195205))) (node (node (lf 2214813711) (lf 963864884029063212) (lf 2214813711) (lf 2214813711)) (node (lf 14698504331) (lf 9371981919621785370682) (lf 14698504331) (lf 14698504331)) (node (lf 893003) (lf 7231790286609372577804) (lf 893003) (lf 893003)) (node (lf 3473779) (lf 8191291207615796346916) (lf 3473779) (lf 3473779))) (node (node (lf 3154485291) (lf 837765192095268910) (lf 3154485291) (lf 3154485291)) (node (lf 101553901350691461164236816) (lf 9371972927815693402198) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 958563) (lf 6125012664882062114830) (lf 958563) (lf 958563)) (lf 112159112134708)))) (node (node (node (node (lf 1204357) (lf 963872583899070522) (lf 1204357) (lf 1204357)) (node (lf 59926403915789) (lf 8264979110216524578862) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728659) (lf 9371972933313251541088) (lf 1728659) (lf 1728659)) (node (lf 8523800663) (lf 8117315068041846112270) (lf 8523800663) (lf 8523800663))) (node (node (lf 112711552835723) (lf 783720896249823260) (lf 112711552835723) (lf 112711552835723)) (node (lf 11437512780695877238806) (lf 112157702848564) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 68725987057741) (lf 1022424877619511318) (lf 68725987057741) (lf 68725987057741)) (node (lf 3522845) (lf 8191048005539336503318) (lf 3522845) (lf 3522845))) (node (node (lf 117657878806662) (lf 1035941170838618140) (lf 117657878806662) (lf 117657878806662)) (node (lf 15369576645) (lf 1144037459110920246) (lf 15369576645) (lf 15369576645)) (node (lf 53332555800609) (lf 882808887701962812) (lf 53332555800609) (lf 53332555800609)) (node (lf 3260753) (lf 8117504225823265783834) (lf 3260753) (lf 3260753))) (node (node (lf 10551960982613844508686) (lf 7896044227642150830124) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 130306155323533) (lf 8412724216084984234060) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056395) (lf 7674566187574735667212) (lf 2056395) (lf 2056395)) (node (lf 3244417) (lf 882808885621538876) (lf 3244417) (lf 3244417)))) (node (node (node (lf 303109) (lf 1144026464464650316) (lf 303109) (lf 303109)) (node (lf 8707709976289488486540) (lf 8486430111093989425198) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232775720983) (lf 138001326563388) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389369917) (lf 8191246159524894654478) (lf 8389369917) (lf 8389369917))) (node (node (lf 927837190414786694) (lf 837765192095219740) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1548349) (lf 1135026961187029044) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 1130517866014703642) (lf 1826911) (lf 1826911)) (node (lf 3522861) (lf 8191102048734865047574) (lf 3522861) (lf 3522861))) (node (node (lf 119857170497674) (lf 1026943867054456860) (lf 119857170497674) (lf 119857170497674)) (node (lf 8486466157489772093574) (lf 9371864826031473524794) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 843875) (lf 138003473989694) (lf 843875) (lf 843875)) (node (lf 3539291) (lf 846764696781946912) (lf 3539291) (lf 3539291))) (node (node (lf 8338730055520019054755) (lf 9298086849239174463532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 100949364644900102929465414) (lf 9298122896727891165262) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676941) (lf 8191201122429109239820) (lf 15906676941) (lf 15906676941)) (node (lf 138547525812252) (lf 990900775847247934) (lf 138547525812252) (lf 138547525812252)))) (node (node (node (lf 598033) (lf 1135024762902249558) (lf 598033) (lf 598033)) (node (lf 1071953480082866342) (lf 9371954891426951331886) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1549291054346977352) (lf 124803965714444) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 8523849841) (lf 8191048004439824875540) (lf 8523849841) (lf 8523849841))) (node (node (lf 14026940559) (lf 123151745187868) (lf 14026940559) (lf 14026940559)) (node (lf 138551150198956) (lf 963872580610506806) (lf 138551150198956) (lf 138551150198956)) (node (lf 8523604059) (lf 124805307891744) (lf 8523604059) (lf 8523604059)) (node (lf 3522871) (lf 8191246163922941165590) (lf 3522871) (lf 3522871))) (node (node (lf 51129505521685) (lf 6862972516317008347180) (lf 51129505521685) (lf 51129505521685)) (node (lf 5302231115) (lf 9298140900131284402234) (lf 5302231115) (lf 5302231115)) (node (lf 13208400242012121219142) (lf 5460875833932270125068) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391851) (lf 999887084515426336) (lf 3391851) (lf 3391851))) (node (node (lf 88858040197222780681601030) (lf 9298167914032467279916) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8191291231262545068174) (lf 9372081009808703979598) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449731119) (lf 8117234003248553295886) (lf 7449731119) (lf 7449731119)) (lf 1144008872412823596))) (node (node (node (lf 10403029131) (lf 1135030260460388448) (lf 10403029131) (lf 10403029131)) (node (lf 3691421747) (lf 7516635188) (lf 3691421747) (lf 3691421747)) (node (lf 121510733439131) (lf 1130525561790906382) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326217) (lf 8117414150532183326740) (lf 3326217) (lf 3326217))) (node (node (lf 10403111059) (lf 1026922976333217820) (lf 10403111059) (lf 10403111059)) (node (lf 4765294659) (lf 981897974504865846) (lf 4765294659) (lf 4765294659)) (node (lf 1008928926708973774) (lf 124805710331942) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3162439) (lf 792718200973688858) (lf 3162439) (lf 3162439))) (node (node (lf 4228128791) (lf 1035922479140732972) (lf 4228128791) (lf 4228128791)) (node (lf 51132727140421) (lf 7896134317226884448332) (lf 51132727140421) (lf 51132727140421)) (node (lf 909355) (lf 5682272791614206427148) (lf 909355) (lf 909355)) (node (lf 3187075) (lf 8117414160427787976742) (lf 3187075) (lf 3187075))) (node (node (lf 11611234467) (lf 1035923578652360750) (lf 11611234467) (lf 11611234467)) (node (lf 123709085573321) (lf 1144031961552912470) (lf 123709085573321) (lf 123709085573321)) (node (lf 974931) (lf 7674539167076483022862) (lf 974931) (lf 974931)) (lf 8926396468)))) (node (node (node (node (lf 1204359) (lf 1035930177937129530) (lf 1204359) (lf 1204359)) (node (lf 90673421238057828838834188) (lf 9297996778346138517550) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698569923) (lf 1135030259722092640) (lf 14698569923) (lf 14698569923)) (node (lf 7986667575) (lf 792711605648752654) (lf 7986667575) (lf 7986667575))) (node (node (lf 918828891447050372) (lf 918828887084204060) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 94905178124558541550665770) (lf 1035941170838618164) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12839492374438441746460) (lf 1130524462816133142) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 3490079) (lf 720658407912374294) (lf 3490079) (lf 3490079))) (node (node (lf 2214797333) (lf 981902372551442460) (lf 2214797333) (lf 2214797333)) (node (lf 56630687948871) (lf 1135033558256894006) (lf 56630687948871) (lf 56630687948871)) (node (lf 53332287299617) (lf 936852083230507068) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473751) (lf 8191345245313766752282) (lf 3473751) (lf 3473751))) (node (node (lf 6509830173) (lf 8486340038001930223660) (lf 6509830173) (lf 6509830173)) (node (lf 8707854109071898132676) (lf 9371954907919625748556) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 6493992581253686394892) (lf 1941613) (lf 1941613)) (node (lf 9060122652) (lf 990895278289043516) (lf 9060122652) (lf 9060122652)))) (node (node (node (lf 1351813) (lf 1008919575289135182) (lf 1351813) (lf 1351813)) (node (lf 34637904994343) (lf 8265105211006091182126) (lf 34637904994343) (lf 34637904994343)) (node (lf 103367511432038939215151126) (lf 1130488178260787212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139105000063164) (lf 5903633724897170210836) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 2214731791) (lf 981880382318559260) (lf 2214731791) (lf 2214731791)) (node (lf 33539064438813) (lf 123152819290164) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510338139) (lf 1130525562596212762) (lf 6510338139) (lf 6510338139)) (node (lf 3522863) (lf 8191147084731138834454) (lf 3522863) (lf 3522863))) (node (node (lf 18143888236565) (lf 1144037459110920220) (lf 18143888236565) (lf 18143888236565)) (node (lf 5436416071) (lf 9298086856935755857978) (lf 5436416071) (lf 5436416071)) (node (lf 1892579) (lf 124807723810884) (lf 1892579) (lf 1892579)) (node (lf 3375461) (lf 891800691847708704) (lf 3375461) (lf 3375461))) (node (node (lf 55528894341157) (lf 8486466138791496826924) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912858300615) (lf 981897975981359182) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906480301) (lf 999876089398935564) (lf 15906480301) (lf 15906480301)) (node (lf 94566925910060) (lf 999913472794427454) (lf 94566925910060) (lf 94566925910060)))) (node (node (node (lf 79791760605869320014184452) (lf 119855693824090) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1071952929991475342) (lf 9298194936729743179822) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12691792317210438467608) (lf 1022399588314824718) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 211114689265760) (lf 7674566191972782178324) (lf 211114689265760) (lf 211114689265760))) (node (node (lf 11879587985) (lf 139646432870428) (lf 11879587985) (lf 11879587985)) (node (lf 4228341807) (lf 1035930175722176566) (lf 4228341807) (lf 4228341807)) (node (lf 8523604047) (lf 1022408385884373028) (lf 8523604047) (lf 8523604047)) (node (lf 3473723) (lf 6051252716781923729434) (lf 3473723) (lf 3473723))) (node (node (lf 33537050976269) (lf 8264925065921484406828) (lf 33537050976269) (lf 33537050976269)) (node (lf 13893214411) (lf 1008908578629353530) (lf 13893214411) (lf 13893214411)) (node (lf 15503777959) (lf 7674485122781442850828) (lf 15503777959) (lf 15503777959)) (node (lf 3285391) (lf 7231916400593078714404) (lf 3285391) (lf 3285391))) (node (node (lf 1035923583015338118) (lf 9298185928430976794668) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8781650092016033906830) (lf 9298140915524447191126) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718415) (lf 6493929531958414721038) (lf 17114718415) (lf 17114718415)) (lf 1008901982968873006))) (node (node (node (lf 11476787339) (lf 125351842578439) (lf 11476787339) (lf 11476787339)) (node (lf 12550824083) (lf 927843783054671924) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029675210) (lf 846758100450377748) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293453) (lf 999880487445446676) (lf 3293453) (lf 3293453))) (node (node (lf 14161240211) (lf 1144016568389681180) (lf 14161240211) (lf 14161240211)) (node (lf 13624729795) (lf 1008923970718318646) (lf 13624729795) (lf 13624729795)) (node (lf 1144036915530088654) (lf 124805710544934) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3391821) (lf 7674692296060883664922) (lf 3391821) (lf 3391821))) (node (node (lf 6375858209) (lf 837764092583657516) (lf 6375858209) (lf 6375858209)) (node (lf 100344827939109294114947140) (lf 927853680941187148) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 109412288176133264657432618) (lf 8117243009348296425484) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3416479) (lf 846773491130138672) (lf 3416479) (lf 3416479))) (node (node (lf 12550791339) (lf 837765192095285294) (lf 12550791339) (lf 12550791339)) (node (lf 1008921229322191048) (lf 9298167939321234718810) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 679987) (lf 6493974567954688507918) (lf 679987) (lf 679987)) (lf 102263507337270)))) (node (node (node (node (lf 1335435) (lf 927853682484691020) (lf 1335435) (lf 1335435)) (node (lf 97318390243469) (lf 8043699246124900122670) (lf 97318390243469) (lf 97318390243469)) (node (lf 14765670596) (lf 9371981942711529554020) (lf 14765670596) (lf 14765670596)) (node (lf 1007675) (lf 846754801177296910) (lf 1007675) (lf 1007675))) (node (node (lf 5301723147) (lf 1008900880973791260) (lf 5301723147) (lf 5301723147)) (node (lf 94905178124557991190806554) (lf 981902372551442484) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14832853197) (lf 1130491477735243802) (lf 14832853197) (lf 14832853197)) (node (lf 3178789) (lf 8117288050842128351254) (lf 3178789) (lf 3178789))) (node (node (lf 3959660571) (lf 1135024762163740700) (lf 3959660571) (lf 3959660571)) (node (lf 98531217821735768226848774) (lf 1144052852273938486) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025212065) (lf 124807186939964) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227993) (lf 8191093047033168429088) (lf 3227993) (lf 3227993))) (node (node (lf 1335331) (lf 7600977387255553949740) (lf 1335331) (lf 1335331)) (node (lf 8707854107422429315212) (lf 9298194953222417596492) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194605) (lf 747674508118507532) (lf 7584194605) (lf 7584194605)) (node (lf 117656804573212) (lf 936852082492309564) (lf 117656804573212) (lf 117656804573212)))) (node (node (node (lf 319495) (lf 1144027564110495822) (lf 319495) (lf 319495)) (node (lf 34637770711055) (lf 8265123225404600696878) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609976631447) (lf 792710506875322380) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523800639) (lf 675621313871790100) (lf 8523800639) (lf 8523800639))) (node (node (lf 3288473613) (lf 95665028186140) (lf 3288473613) (lf 3288473613)) (node (lf 68723570810925) (lf 126451354222644) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825498701903) (lf 846764697520144416) (lf 69825498701903) (lf 69825498701903)) (node (lf 3424565) (lf 846759199223808022) (lf 3424565) (lf 3424565))) (node (node (lf 15944730714125) (lf 126451354222620) (lf 15944730714125) (lf 15944730714125)) (node (lf 5973352521) (lf 8412679170193105797178) (lf 5973352521) (lf 5973352521)) (node (lf 13134604257418382426180) (lf 124807858028614) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3506533) (lf 999887084515213344) (lf 3506533) (lf 3506533))) (node (node (lf 94569074278532) (lf 8265123224305089069100) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912858267791) (lf 1008919573745631310) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523751535) (lf 8191345237617185357836) (lf 8523751535) (lf 8523751535)) (node (lf 963864887183458348) (lf 999907975236354118) (lf 963864887183458348) (lf 963864887183458348)))) (node (node (node (lf 1646725) (lf 1144034161046044762) (lf 1646725) (lf 1646725)) (node (lf 11216124826914795126800) (lf 9372080992216517935150) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 104576584825608357357961290) (lf 1130491476929937422) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3514795) (lf 6936714443421567451156) (lf 3514795) (lf 3514795))) (node (node (lf 1204243) (lf 123151745204252) (lf 1204243) (lf 1204243)) (node (lf 69823216672815) (lf 927853678659469366) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025162959) (lf 137999715647524) (lf 123710025162959) (lf 123710025162959)) (node (lf 3350935) (lf 7674566195271317061658) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736280084) (lf 94561624293420) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13893198019) (lf 1026922977138868282) (lf 13893198019) (lf 13893198019)) (node (lf 1876169) (lf 5903624713299868942348) (lf 1876169) (lf 1876169)) (node (lf 3539313) (lf 8191201135623248773156) (lf 3539313) (lf 3539313))) (node (node (lf 2751782949) (lf 1135001672419770412) (lf 2751782949) (lf 2751782949)) (node (lf 62128917192783) (lf 1008923971792142422) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856716849) (lf 675618015336906766) (lf 62129856716849) (lf 62129856716849)) (lf 1135002772535476270))) (node (node (node (lf 7453250302387237781643) (lf 126452763590758) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538661720085) (lf 1035930175722176564) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956382669815962) (lf 1130488178931875862) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227925) (lf 5903651740395191353366) (lf 3227925) (lf 3227925))) (node (node (lf 10182728842672787832836) (lf 1008918473160097820) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11953832472922519257092) (lf 1035947767908483126) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 53332690018385) (lf 138000520953904) (lf 53332690018385) (lf 53332690018385)) (node (lf 3539277) (lf 84668301426714) (lf 3539277) (lf 3539277))) (node (node (lf 4228079631) (lf 981879282806997036) (lf 4228079631) (lf 4228079631)) (node (lf 100344827939109294114897932) (lf 8486466156383682871372) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941707) (lf 6936669403027247153164) (lf 1941707) (lf 1941707)) (node (lf 3539325) (lf 846773492874969136) (lf 3539325) (lf 3539325))) (node (node (lf 6862972516324592599178) (lf 1008901980485500974) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1008921229187940496) (lf 9371972930014716657754) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1859795) (lf 720654011610693646) (lf 1859795) (lf 1859795)) (lf 123154228576310))))) (node (node (node (node (node (lf 548883) (lf 9060614198) (lf 548883) (lf 548883)) (node (lf 59926672416805) (lf 7600896323561772761134) (lf 59926672416805) (lf 59926672416805)) (node (lf 1761491) (lf 9372081016405773746266) (lf 1761491) (lf 1761491)) (node (lf 8389566517) (lf 6936723447322287325198) (lf 8389566517) (lf 8389566517))) (node (node (lf 80999653353768227677749252) (lf 139647037456496) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638307581975) (lf 1008918473160097844) (lf 34638307581975) (lf 34638307581975)) (node (lf 68725718605901) (lf 1022420479572934678) (lf 68725718605901) (lf 68725718605901)) (node (lf 3162395) (lf 7674539171474529533974) (lf 3162395) (lf 3162395))) (node (node (lf 10134634630) (lf 963883575726948380) (lf 10134634630) (lf 10134634630)) (node (lf 125907840311491) (lf 1035951066443415606) (lf 125907840311491) (lf 125907840311491)) (node (lf 6510338081) (lf 103360737296444) (lf 6510338081) (lf 6510338081)) (node (lf 3490127) (lf 8117459189826991996954) (lf 3490127) (lf 3490127))) (node (node (lf 6375858199) (lf 1135001672419295276) (lf 6375858199) (lf 6375858199)) (node (lf 130306155323589) (lf 981896876469731404) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958059) (lf 6493974566855176880140) (lf 1958059) (lf 1958059)) (node (lf 3473791) (lf 936845484885524528) (lf 3473791) (lf 3473791)))) (node (node (node (lf 7158066364012550996100) (lf 112159112429644) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6936768500368374268044) (lf 9298077843139431333934) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1761367) (lf 1144040757645934694) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 990869989521604622) (lf 2072701) (lf 2072701))) (node (node (lf 783705509597364358) (lf 1144008871808172060) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1126003273486385306) (lf 1008926169741606964) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 139103322218701) (lf 1022424877887946778) (lf 139103322218701) (lf 139103322218701)) (node (lf 3375405) (lf 8191093041535610290198) (lf 3375405) (lf 3375405))) (node (node (lf 120409073868947) (lf 119854284357660) (lf 120409073868947) (lf 120409073868947)) (node (lf 7896134315035445444742) (lf 8412634134196832010298) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123709957996704) (lf 138001997414462) (lf 123709957996704) (lf 123709957996704)) (node (lf 3440987) (lf 846764695037116448) (lf 3440987) (lf 3440987))) (node (node (lf 11476983971) (lf 8265069181109560524844) (lf 11476983971) (lf 11476983971)) (node (lf 61029271347279) (lf 8043744299713359953998) (lf 61029271347279) (lf 61029271347279)) (node (lf 8389500973) (lf 846753699920838668) (lf 8389500973) (lf 8389500973)) (node (lf 8926396444) (lf 936856480001851454) (lf 8926396444) (lf 8926396444)))) (node (node (node (lf 1630343) (lf 117656670568534) (lf 1630343) (lf 1630343)) (node (lf 96218744414351) (lf 8486511175887282241582) (lf 96218744414351) (lf 96218744414351)) (node (lf 118211594469526) (lf 1022424876948422668) (lf 118211594469526) (lf 118211594469526)) (node (lf 17114808542) (lf 693635710636474388) (lf 17114808542) (lf 17114808542))) (node (node (lf 9731956877) (lf 112155286732828) (lf 9731956877) (lf 9731956877)) (node (lf 16980091067) (lf 1144052852273938484) (lf 16980091067) (lf 16980091067)) (node (lf 6376087639) (lf 1022424878290599968) (lf 6376087639) (lf 6376087639)) (node (lf 3424567) (lf 82469278171158) (lf 3424567) (lf 3424567))) (node (node (lf 51131384569883) (lf 1144052852273938460) (lf 51131384569883) (lf 51131384569883)) (node (lf 1646789) (lf 8265123232001670463546) (lf 1646789) (lf 1646789)) (node (lf 15369543845) (lf 1130525566220091472) (lf 15369543845) (lf 15369543845)) (node (lf 3506535) (lf 8117504229121800667168) (lf 3506535) (lf 3506535))) (node (node (lf 56628003282983) (lf 8412724198492798189612) (lf 56628003282983) (lf 56628003282983)) (node (lf 122609439662223) (lf 9298194954321929224270) (lf 122609439662223) (lf 122609439662223)) (node (lf 7449927727) (lf 6936642382528994508814) (lf 7449927727) (lf 7449927727)) (node (lf 94566926385196) (lf 999920069864292440) (lf 94566926385196) (lf 94566926385196)))) (node (node (node (lf 1812045835) (lf 123154228707424) (lf 1812045835) (lf 1812045835)) (node (lf 11879686289) (lf 119852807667764) (lf 11879686289) (lf 11879686289)) (node (lf 122610379350227) (lf 1022424877082640398) (lf 122610379350227) (lf 122610379350227)) (node (lf 3227913) (lf 8191147083631627206676) (lf 3227913) (lf 3227913))) (node (node (lf 10403094675) (lf 963872580610506780) (lf 10403094675) (lf 10403094675)) (node (lf 12685025441) (lf 112157702848566) (lf 12685025441) (lf 12685025441)) (node (lf 140202699612367) (lf 1130524463755657252) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227973) (lf 747682204699901978) (lf 3227973) (lf 3227973))) (node (node (lf 4228128795) (lf 981879282806980652) (lf 4228128795) (lf 4228128795)) (node (lf 1679437) (lf 1135009369001164858) (lf 1679437) (lf 1679437)) (node (lf 892971) (lf 7674512144379207122956) (lf 892971) (lf 892971)) (node (lf 3506547) (lf 8191345250811324891172) (lf 3506547) (lf 3506547))) (node (node (lf 3959791659) (lf 918829986595897390) (lf 3959791659) (lf 3959791659)) (node (lf 114912858317001) (lf 1035945569556414550) (lf 114912858317001) (lf 114912858317001)) (node (lf 958547) (lf 6493947546356924235790) (lf 958547) (lf 958547)) (lf 113258623778868)))) (node (node (node (node (lf 1335429) (lf 981886982274367546) (lf 1335429) (lf 1335429)) (node (lf 90671650296583557193433100) (lf 8412553062806469427246) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14698602707) (lf 1035951067114553440) (lf 14698602707) (lf 14698602707)) (node (lf 8523800631) (lf 6936768483318561112078) (lf 8523800631) (lf 8523800631))) (node (node (lf 112711552868493) (lf 94561490010140) (lf 112711552868493) (lf 112711552868493)) (node (lf 93696104730988573316399126) (lf 1135019264605519924) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332555702301) (lf 1022425977131155478) (lf 53332555702301) (lf 53332555702301)) (node (lf 3408159) (lf 6051252714582900473878) (lf 3408159) (lf 3408159))) (node (node (lf 1677910037) (lf 113257214492700) (lf 1677910037) (lf 1677910037)) (node (lf 15369609413) (lf 125351842578486) (lf 15369609413) (lf 15369609413)) (node (lf 6510321745) (lf 1022424880169648188) (lf 6510321745) (lf 6510321745)) (node (lf 3293521) (lf 8191291202118238208026) (lf 3293521) (lf 3293521))) (node (node (lf 10551960982613844475918) (lf 8043618180232095678508) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 130306960629957) (lf 8486511192379956658252) (lf 130306960629957) (lf 130306960629957)) (node (lf 2056363) (lf 720652912099065868) (lf 2056363) (lf 2056363)) (node (lf 95666437472284) (lf 891816085010497596) (lf 95666437472284) (lf 95666437472284)))) (node (node (node (lf 565253) (lf 1144026464598868044) (lf 565253) (lf 565253)) (node (lf 8707709974640019669132) (lf 927837188266770478) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 65426915254343) (lf 1022395190134030348) (lf 65426915254343) (lf 65426915254343)) (node (lf 114852565098911132447113276) (lf 8191291195521168441358) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 927837190347636870) (lf 918829986595848220) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 33539064504365) (lf 1144034160575987764) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690034775) (lf 137999044771866) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408175) (lf 6936768487716607623190) (lf 3408175) (lf 3408175))) (node (node (lf 119859250946194) (lf 1035951066443415580) (lf 119859250946194) (lf 119859250946194)) (node (lf 8486466157489704943750) (lf 8265069188806141919290) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811075) (lf 138003608223806) (lf 811075) (lf 811075)) (node (lf 3277149) (lf 8117414157129253093408) (lf 3277149) (lf 3277149))) (node (node (lf 1351717) (lf 9371873825534146887724) (lf 1351717) (lf 1351717)) (node (lf 100949364644900102929465358) (lf 9371909873022863589454) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676909) (lf 936825693676224524) (lf 15906676909) (lf 15906676909)) (node (lf 139646903238684) (lf 999907975236206654) (lf 139646903238684) (lf 139646903238684)))) (node (node (node (lf 335897) (lf 1144031962022789206) (lf 335897) (lf 335897)) (node (lf 8781442908838841073806) (lf 1026916380069101614) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12691792317210438467608) (lf 1022438071088152588) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8523849825) (lf 6493974571253223391252) (lf 8523849825) (lf 8523849825))) (node (node (lf 10805715085) (lf 126450682724380) (lf 10805715085) (lf 10805715085)) (node (lf 34638576148527) (lf 981886979388424246) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364418639) (lf 1130524463487221792) (lf 69825364418639) (lf 69825364418639)) (node (lf 3359035) (lf 8117504223624242528278) (lf 3359035) (lf 3359035))) (node (node (lf 33537319477261) (lf 7527055302971760164908) (lf 33537319477261) (lf 33537319477261)) (node (lf 5167996995) (lf 9371927876426256826426) (lf 5167996995) (lf 5167996995)) (node (lf 13208400242012121219110) (lf 5903597691702104670220) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3441003) (lf 8191345248612301635616) (lf 3441003) (lf 3441003))) (node (node (lf 88859811084653856798556166) (lf 9371954890327439704108) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781587041621250719886) (lf 8265123247394833252438) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114718439) (lf 8191020979543525720078) (lf 17114718439) (lf 17114718439)) (lf 95666437521454))) (node (node (node (lf 11476770955) (lf 1144037459580928096) (lf 11476770955) (lf 11476770955)) (node (lf 3959857203) (lf 138546787041332) (lf 3959857203) (lf 3959857203)) (node (lf 121510733373595) (lf 1022401787740766228) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195149) (lf 8191201126827155750932) (lf 3195149) (lf 3195149))) (node (node (lf 12013723795) (lf 1035930175722176540) (lf 12013723795) (lf 12013723795)) (node (lf 97322144410151951708749891) (lf 1008919572671742006) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1144037465621479638) (lf 1022424878693253158) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3260743) (lf 8117360110635189665818) (lf 3260743) (lf 3260743))) (node (node (lf 6375612439) (lf 94565516607532) (lf 6375612439) (lf 6375612439)) (node (lf 44535388872717) (lf 8265069198701746569292) (lf 44535388872717) (lf 44535388872717)) (node (lf 811083) (lf 5903633720499123699724) (lf 811083) (lf 811083)) (node (lf 3219847) (lf 936839987327385638) (lf 3219847) (lf 3219847))) (node (node (lf 12550774955) (lf 95665028235310) (lf 12550774955) (lf 12550774955)) (node (lf 123709085573265) (lf 9372081014206750490710) (lf 123709085573265) (lf 123709085573265)) (node (lf 974899) (lf 693632413846421518) (lf 974899) (lf 974899)) (lf 9060614196)))) (node (node (node (node (lf 1335431) (lf 102263641997370) (lf 1335431) (lf 1335431)) (node (lf 90673421238059478307602444) (lf 9371783754641110941742) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14698569875) (lf 1144037459111051360) (lf 14698569875) (lf 14698569875)) (node (lf 1024123) (lf 8117360104038119899150) (lf 1024123) (lf 1024123))) (node (node (lf 918828891648401540) (lf 927836086473162780) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 94905178124558541550665754) (lf 113257214492724) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101305051) (lf 999881587292880918) (lf 15101305051) (lf 15101305051)) (node (lf 3522847) (lf 7305631311597431685142) (lf 3522847) (lf 3522847))) (node (node (lf 5972893717) (lf 1008923970718318620) (lf 5972893717) (lf 5972893717)) (node (lf 98530627489893313900199942) (lf 1144040757645852726) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6510288929) (lf 1022431477239513148) (lf 6510288929) (lf 6510288929)) (node (lf 3490135) (lf 6936714450018637217824) (lf 3490135) (lf 3490135))) (node (node (lf 10625756950164750401552) (lf 837764096207568940) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8117504253868195217548) (lf 1026932872743518284) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194661) (lf 6936714439023520940044) (lf 7584194661) (lf 7584194661)) (node (lf 9060139036) (lf 999902477678002236) (lf 9060139036) (lf 9060139036)))) (node (node (node (lf 1613957) (lf 113258624057422) (lf 1613957) (lf 1613957)) (node (lf 26941189316623) (lf 963865985285799982) (lf 26941189316623) (lf 26941189316623)) (node (lf 103367511432038939215052822) (lf 1022405085738827788) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104999932092) (lf 6936651393026784149524) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 3288473615) (lf 1008901980485435420) (lf 3288473615) (lf 3288473615)) (node (lf 68723570860077) (lf 1135030259721961524) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690001999) (lf 1022407286104293408) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211569) (lf 846759197478977558) (lf 3211569) (lf 3211569))) (node (node (lf 18143888236557) (lf 125351842578460) (lf 18143888236557) (lf 18143888236557)) (node (lf 5973286983) (lf 9371873833230728282170) (lf 5973286983) (lf 5973286983)) (node (lf 1859779) (lf 1022438074846249028) (lf 1859779) (lf 1859779)) (node (lf 3391845) (lf 936836688792502304) (lf 3391845) (lf 3391845))) (node (node (lf 88253503491431971867082756) (lf 963864885774172204) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114912858300559) (lf 9298140911126400680014) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135037413527748780) (lf 936825694213242892) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 837764097616855084) (lf 122052099637310) (lf 837764097616855084) (lf 837764097616855084)))) (node (node (node (lf 1187975) (lf 119855828041818) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 9371981913024715604014) (lf 1450033) (lf 1450033)) (node (lf 1549291054346862616) (lf 1130485979371716622) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 3162371) (lf 720657310145576980) (lf 3162371) (lf 3162371))) (node (node (lf 14027071633) (lf 102258474139676) (lf 14027071633) (lf 14027071633)) (node (lf 69823216705583) (lf 102262098051126) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025195735) (lf 1022413883442593828) (lf 123710025195735) (lf 123710025195735)) (node (lf 3506491) (lf 6493974574551758274586) (lf 3506491) (lf 3506491))) (node (node (lf 51129237020685) (lf 8412499018511429255212) (lf 51129237020685) (lf 51129237020685)) (node (lf 13758980291) (lf 9298167921729048674362) (lf 13758980291) (lf 13758980291)) (node (lf 1071983720075411622) (lf 8117206980551277395980) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3375473) (lf 7674638258362913259556) (lf 3375473) (lf 3375473))) (node (node (lf 126455045701766) (lf 9371972904725949218860) (lf 126455045701766) (lf 126455045701766)) (node (lf 1712209) (lf 9371927891819419615318) (lf 1712209) (lf 1712209)) (node (lf 17114718383) (lf 6936651389728249266190) (lf 17114718383) (lf 17114718383)) (lf 1008901983103090734))) (node (node (node (lf 13624270987) (lf 1135032459349426276) (lf 13624270987) (lf 13624270987)) (node (lf 102266595197074) (lf 963872580610506804) (lf 102266595197074) (lf 102266595197074)) (node (lf 9224371956933029675162) (lf 1022420479438716948) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162383) (lf 8117504222524730900500) (lf 3162383) (lf 3162383))) (node (node (lf 7748434236364146507923) (lf 927853678659469340) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14161600707) (lf 117655261069366) (lf 14161600707) (lf 14161600707)) (node (lf 1843297) (lf 846773493613166640) (lf 1843297) (lf 1843297)) (node (lf 3440973) (lf 8117414153830718210074) (lf 3440973) (lf 3440973))) (node (node (lf 1812127759) (lf 918828887084285996) (lf 1812127759) (lf 1812127759)) (node (lf 100344237589254090412032012) (lf 9298086866831360507980) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958125) (lf 8191029985643268849676) (lf 1958125) (lf 1958125)) (node (lf 3441021) (lf 7231970450385677025328) (lf 3441021) (lf 3441021))) (node (node (lf 11745452171) (lf 918829986595913774) (lf 11745452171) (lf 11745452171)) (node (lf 941365585509941392) (lf 9371954915616207143002) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 111830139851395718072385586) (lf 6936696425724523053070) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 112159112134710)))) (node (node (node (node (lf 1597579) (lf 963882479503720524) (lf 1597579) (lf 1597579)) (node (lf 103915728511117) (lf 8265060175009817395246) (lf 103915728511117) (lf 103915728511117)) (node (lf 14765670548) (lf 1135032458745348196) (lf 14765670548) (lf 14765670548)) (node (lf 2072827) (lf 8117414147233648443406) (lf 2072827) (lf 2072827))) (node (node (lf 5301985295) (lf 1026915279751708700) (lf 5301985295) (lf 5301985295)) (node (lf 103916399648923) (lf 1008923970718318644) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980353243) (lf 846761398985261082) (lf 16980353243) (lf 16980353243)) (node (lf 3195173) (lf 8191075027137100775446) (lf 3195173) (lf 3195173))) (node (node (lf 6107144219) (lf 1144031961552699420) (lf 6107144219) (lf 6107144219)) (node (lf 98531217821735768159698950) (lf 7600977394952135344186) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025113761) (lf 990895278759051324) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277145) (lf 747685503234785312) (lf 3277145) (lf 3277145))) (node (node (lf 2617548835) (lf 8265060173910305767468) (lf 2617548835) (lf 2617548835)) (node (lf 8707854109071898083468) (lf 9371981929517390020684) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389501029) (lf 6936768482219049484300) (lf 8389501029) (lf 8389501029)) (node (lf 123154228576284) (lf 8191291220809935880252) (lf 123154228576284) (lf 123154228576284)))) (node (node (node (lf 581639) (lf 981902375437156438) (lf 581639) (lf 581639)) (node (lf 91277957943850287122169894) (lf 981880383795314734) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 118211661586583) (lf 1022413881831981068) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523735103) (lf 8117243013746342936596) (lf 8523735103) (lf 8523735103))) (node (node (lf 5435957261) (lf 1135002771930857500) (lf 5435957261) (lf 5435957261)) (node (lf 68723570810909) (lf 1135033558256894004) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510338127) (lf 1022420480244023328) (lf 6510338127) (lf 6510338127)) (node (lf 3473717) (lf 8117414151631694954518) (lf 3473717) (lf 3473717))) (node (node (lf 33537051025429) (lf 1135033558256893980) (lf 33537051025429) (lf 33537051025429)) (node (lf 13490512069) (lf 8486466146488078221370) (lf 13490512069) (lf 13490512069)) (node (lf 13134604257418382426148) (lf 1022439174492110918) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3539301) (lf 8191237162221244547104) (lf 3539301) (lf 3539301))) (node (node (lf 125355399856260) (lf 8412697176895033917484) (lf 125355399856260) (lf 125355399856260)) (node (lf 131406606508239) (lf 9298167932724164952142) (lf 131406606508239) (lf 131406606508239)) (node (lf 7584211023) (lf 5534689832924518449166) (lf 7584211023) (lf 7584211023)) (node (lf 981879285692973100) (lf 8191345269503022563398) (lf 981879285692973100) (lf 981879285692973100)))) (node (node (node (lf 1646737) (lf 1144034161180262490) (lf 1646737) (lf 1646737)) (node (lf 11216124826914795094032) (lf 102258474139700) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 104576584825608357357961242) (lf 1022413881966198798) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3547567) (lf 747678906165018644) (lf 3547567) (lf 3547567))) (node (node (lf 1543675923) (lf 7516635164) (lf 1543675923) (lf 1543675923)) (node (lf 8523341879) (lf 963882476215304246) (lf 8523341879) (lf 8523341879)) (node (lf 140202833862871) (lf 1022424878559035428) (lf 140202833862871) (lf 140202833862871)) (node (lf 3547567) (lf 720660608680460314) (lf 3547567) (lf 3547567))) (node (node (lf 85837127663781805736280076) (lf 837764092583641132) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14698537163) (lf 9371972912422530613306) (lf 14698537163) (lf 14698537163)) (node (lf 15436906696) (lf 6493920523659648335884) (lf 15436906696) (lf 15436906696)) (node (lf 3359091) (lf 936838887815757860) (lf 3359091) (lf 3359091))) (node (node (lf 3288670247) (lf 1144008871808729132) (lf 3288670247) (lf 3288670247)) (node (lf 62128917192781) (lf 9298167937122211463254) (lf 62128917192781) (lf 62128917192781)) (node (lf 7583965233) (lf 8117243010447808053262) (lf 7583965233) (lf 7583965233)) (lf 1135002772669693998))) (node (node (node (lf 1155085) (lf 138547391594608) (lf 1155085) (lf 1155085)) (node (lf 11363716799950764785700) (lf 102262098051124) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1810525) (lf 1022405086409916438) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 6493947550754970746902) (lf 3277077) (lf 3277077))) (node (node (lf 10000416900) (lf 1035940071326973980) (lf 10000416900) (lf 10000416900)) (node (lf 11953940559313576148996) (lf 119854284357686) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6510338137) (lf 1022424879364341808) (lf 6510338137) (lf 6510338137)) (node (lf 3359055) (lf 990876586591371290) (lf 3359055) (lf 3359055))) (node (node (lf 6375563279) (lf 1008900880973873196) (lf 6375563279) (lf 6375563279)) (node (lf 114912724082885) (lf 963882477960216652) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941675) (lf 693631312589963276) (lf 1941675) (lf 1941675)) (node (lf 3359103) (lf 8117414165925346115632) (lf 3359103) (lf 3359103))) (node (node (lf 1417261) (lf 95665028251694) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 1035947768579670106) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 8117288046444081840142) (lf 1859763) (lf 1859763)) (lf 123154362794038))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 138547391594550) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538393350157) (lf 7896044228741662457902) (lf 33538393350157) (lf 33538393350157)) (node (lf 1794259) (lf 8486529217773582450784) (lf 1794259) (lf 1794259)) (node (lf 7852564533) (lf 747675607630135310) (lf 7852564533) (lf 7852564533))) (node (node (lf 81000833945388945089052676) (lf 1144052852743716988) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11437512784544503578662) (lf 1026932871938015284) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 51133398229021) (lf 82470016368662) (lf 51133398229021) (lf 51133398229021)) (node (lf 3375389) (lf 693636811892932630) (lf 3375389) (lf 3375389))) (node (node (lf 117657878806662) (lf 981897974504865820) (lf 117657878806662) (lf 117657878806662)) (node (lf 15369543875) (lf 123152819290166) (lf 15369543875) (lf 15369543875)) (node (lf 53332555800657) (lf 124807186726972) (lf 53332555800657) (lf 53332555800657)) (node (lf 3211601) (lf 8191246166121964421146) (lf 3211601) (lf 3211601))) (node (node (lf 6375858191) (lf 1144008871808253996) (lf 6375858191) (lf 6375858191)) (node (lf 114912724033677) (lf 9298140910026889052236) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859787) (lf 6936696424625011425292) (lf 1859787) (lf 1859787)) (node (lf 3506559) (lf 990888681219276848) (lf 3506559) (lf 3506559)))) (node (node (node (lf 106501) (lf 1135019265209892940) (lf 106501) (lf 106501)) (node (lf 8707709976289488486564) (lf 9371864819434403758126) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48934106587207) (lf 9372081023002843512934) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389566557) (lf 999877188910563342) (lf 8389566557) (lf 8389566557))) (node (node (lf 927820697673220230) (lf 95661001654300) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9224218816401005428890) (lf 1035947767908483124) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16980353229) (lf 1022425977399590938) (lf 16980353229) (lf 16980353229)) (node (lf 3440941) (lf 747680005676646422) (lf 3440941) (lf 3440941))) (node (node (lf 120409073868939) (lf 1135026961187029020) (lf 120409073868939) (lf 120409073868939)) (node (lf 8486430125394151096454) (lf 8486421110491804434490) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123709823778976) (lf 124808529051710) (lf 123709823778976) (lf 123709823778976)) (node (lf 3473755) (lf 7231970441589584003104) (lf 3473755) (lf 3473755))) (node (node (lf 12013854883) (lf 8412643133699505373228) (lf 12013854883) (lf 12013854883)) (node (lf 52232238784527) (lf 8265105228598277226574) (lf 52232238784527) (lf 52232238784527)) (node (lf 7315497005) (lf 7674692288364302270476) (lf 7315497005) (lf 7315497005)) (node (lf 9060614172) (lf 990899676335603774) (lf 9060614172) (lf 9060614172)))) (node (node (node (lf 204817) (lf 117656804786262) (lf 204817) (lf 204817)) (node (lf 131403384938639) (lf 1008901981559586862) (lf 131403384938639) (lf 131403384938639)) (node (lf 122060220711062) (lf 1022425976460066828) (lf 122060220711062) (lf 122060220711062)) (node (lf 140204511707358) (lf 7674539170375017906196) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 10805715087) (lf 113254932578332) (lf 10805715087) (lf 10805715087)) (node (lf 139100906021037) (lf 918836583665713206) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825364451407) (lf 1022425977802244128) (lf 69825364451407) (lf 69825364451407)) (node (lf 3473719) (lf 990874387568115734) (lf 3473719) (lf 3473719))) (node (node (lf 18143888187405) (lf 783720896652492844) (lf 18143888187405) (lf 18143888187405)) (node (lf 1712329) (lf 8486484160886587736122) (lf 1712329) (lf 1712329)) (node (lf 1062975421309026468) (lf 124809468690520) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3539303) (lf 8191291205416773091360) (lf 3539303) (lf 3539303))) (node (node (lf 56628540153895) (lf 8486511174787770613804) (lf 56628540153895) (lf 56628540153895)) (node (lf 131406606491791) (lf 1135020364117442638) (lf 131406606491791) (lf 131406606491791)) (node (lf 8523735119) (lf 666610814337318926) (lf 8523735119) (lf 8523735119)) (lf 1135001673023848492))) (node (node (node (lf 1812062219) (lf 123154362925152) (lf 1812062219) (lf 1812062219)) (node (lf 97318457409680) (lf 123151745204276) (lf 97318457409680) (lf 97318457409680)) (node (lf 122610379350219) (lf 1022431474152505358) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260681) (lf 846758097967349780) (lf 3260681) (lf 3260681))) (node (node (lf 12013707411) (lf 981886979388424220) (lf 12013707411) (lf 12013707411)) (node (lf 1450145) (lf 1135019264605519926) (lf 1450145) (lf 1450145)) (node (lf 140202699579599) (lf 1022439172210409508) (lf 140202699579599) (lf 140202699579599)) (node (lf 3260741) (lf 8117315074638915878938) (lf 3260741) (lf 3260741))) (node (node (lf 6375612443) (lf 1008900880973856812) (lf 6375612443) (lf 6375612443)) (node (lf 44535388921925) (lf 1144016568390123578) (lf 44535388921925) (lf 44535388921925)) (node (lf 909411) (lf 8117234002149041668108) (lf 909411) (lf 909411)) (node (lf 3252619) (lf 6936768496512700645414) (lf 3252619) (lf 3252619))) (node (node (lf 3959808043) (lf 981880382318608430) (lf 3959808043) (lf 3959808043)) (node (lf 123709085573325) (lf 9298194958719975735382) (lf 123709085573325) (lf 123709085573325)) (node (lf 958515) (lf 6936669404126758780942) (lf 958515) (lf 958515)) (lf 123154228576308)))) (node (node (node (node (lf 1597573) (lf 981886982408585274) (lf 1597573) (lf 1597573)) (node (lf 90673421238059478307651620) (lf 8486340039101441851438) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430134467) (lf 9298194964217533874272) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 792711603903922190) (lf 7986798679) (lf 7986798679))) (node (node (lf 774698310208405636) (lf 94561624227868) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1531963) (lf 1144026463994478644) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 1022431474689376278) (lf 68725987057693) (lf 68725987057693)) (node (lf 3440927) (lf 6493974572352735019030) (lf 3440927) (lf 3440927))) (node (node (lf 2214797335) (lf 1135020364117164060) (lf 2214797335) (lf 2214797335)) (node (lf 8412634141899923931268) (lf 1144039658134208566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510321697) (lf 891816086956720188) (lf 6510321697) (lf 6510321697)) (node (lf 3342673) (lf 990876586591584282) (lf 3342673) (lf 3342673))) (node (node (lf 10551960982613441822734) (lf 8264979109117012951084) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 121509793800333) (lf 1008918474234003532) (lf 121509793800333) (lf 121509793800333)) (node (lf 1663147) (lf 8117288045344570212364) (lf 1663147) (lf 1663147)) (node (lf 95666571690012) (lf 936852081955291196) (lf 95666571690012) (lf 95666571690012)))) (node (node (node (lf 1155205) (lf 963883579015348302) (lf 1155205) (lf 1155205)) (node (lf 8707709976289488437388) (lf 9298086850338686091310) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48934106488855) (lf 1022399588180606988) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104127525053) (lf 999877188910776334) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1187857) (lf 927837185984806940) (lf 1187857) (lf 1187857)) (node (lf 33539064504349) (lf 1026943867054456884) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690034767) (lf 1130524463084568602) (lf 53332690034767) (lf 53332690034767)) (node (lf 3457327) (lf 792716001950433302) (lf 3457327) (lf 3457327))) (node (node (lf 119859250946186) (lf 123152819290140) (lf 119859250946186) (lf 119859250946186)) (node (lf 1646665) (lf 8486430117691059191866) (lf 1646665) (lf 1646665)) (node (lf 811043) (lf 1022425980218163268) (lf 811043) (lf 811043)) (node (lf 3318163) (lf 8191201133424225517600) (lf 3318163) (lf 3318163))) (node (node (lf 29140078370853) (lf 8265105209906579554348) (lf 29140078370853) (lf 29140078370853)) (node (lf 100949364644900102929432590) (lf 8265123242996786741326) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980484301) (lf 76971720032268) (lf 16980484301) (lf 16980484301)) (node (lf 139647037456412) (lf 114355115524158) (lf 139647037456412) (lf 139647037456412)))) (node (node (node (lf 598041) (lf 1144031962157006934) (lf 598041) (lf 598041)) (node (lf 1071953480082866318) (lf 9371972905825460846638) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1549291054346977304) (lf 1022439170599796748) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 8523751521) (lf 6936696429023057936404) (lf 8523751521) (lf 8523751521))) (node (node (lf 11879456909) (lf 7516618780) (lf 11879456909) (lf 11879456909)) (node (lf 4228341815) (lf 1008908577555300406) (lf 4228341815) (lf 4228341815)) (node (lf 6376054863) (lf 1022439171941974048) (lf 6376054863) (lf 6376054863)) (node (lf 3391803) (lf 8191291199919214952470) (lf 3391803) (lf 3391803))) (node (node (lf 51129505521677) (lf 7895990184446622285868) (lf 51129505521677) (lf 51129505521677)) (node (lf 6107537483) (lf 8412724206189379584058) (lf 6107537483) (lf 6107537483)) (node (lf 108203214782563297027211302) (lf 6124958620587021942796) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457387) (lf 6936723459416915230756) (lf 3457387) (lf 3457387))) (node (node (lf 127005338427555) (lf 8486529189186280128556) (lf 127005338427555) (lf 127005338427555)) (node (lf 8781650092566125297806) (lf 8412697199984778100822) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040911055) (lf 5682272792713718054926) (lf 16040911055) (lf 16040911055)) (lf 927837189810274350))) (node (node (node (lf 13624254603) (lf 1144037459715145824) (lf 13624254603) (lf 13624254603)) (node (lf 3959873587) (lf 139646432886836) (lf 3959873587) (lf 3959873587)) (node (lf 122610245066907) (lf 1130488178797658132) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 936830091722735636) (lf 3244301) (lf 3244301))) (node (node (lf 14161207443) (lf 102262098051100) (lf 14161207443) (lf 14161207443)) (node (lf 13356277955) (lf 113257214492726) (lf 13356277955) (lf 13356277955)) (node (lf 1144037465621479630) (lf 1022425978204897318) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3342663) (lf 8191147086930162090010) (lf 3342663) (lf 3342663))) (node (node (lf 4228128783) (lf 1135001672419278892) (lf 4228128783) (lf 4228128783)) (node (lf 51132727140365) (lf 8412643151291691417676) (lf 51132727140365) (lf 51132727140365)) (node (lf 811051) (lf 6936651388628737638412) (lf 811051) (lf 811051)) (node (lf 3375485) (lf 91265371193382) (lf 3375485) (lf 3375485))) (node (node (lf 11611234443) (lf 1135002771930906670) (lf 11611234443) (lf 11611234443)) (node (lf 123709085556937) (lf 8412724223781565628506) (lf 123709085556937) (lf 123709085556937)) (node (lf 811091) (lf 8117261024846317568014) (lf 811091) (lf 811091)) (lf 138547391594548)))) (node (node (node (node (lf 1597575) (lf 1135009369605242938) (lf 1597575) (lf 1597575)) (node (lf 95119232770189) (lf 7600977388355065577518) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832787653) (lf 9372081019704308629600) (lf 14832787653) (lf 14832787653)) (node (lf 1040507) (lf 846754799432466446) (lf 1040507) (lf 1040507))) (node (node (lf 1171471) (lf 963864884028997660) (lf 1171471) (lf 1171471)) (node (lf 94905178124558541550600218) (lf 1135020364117164084) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709890977997) (lf 1022439171270885398) (lf 123709890977997) (lf 123709890977997)) (node (lf 3211553) (lf 7674566193072293806102) (lf 3211553) (lf 3211553))) (node (node (lf 5972959257) (lf 1026938369496236060) (lf 5972959257) (lf 5972959257)) (node (lf 98531217785703672605851654) (lf 138546787516470) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510223393) (lf 1130517868296405052) (lf 6510223393) (lf 6510223393)) (node (lf 3178841) (lf 738678303980027936) (lf 3178841) (lf 3178841))) (node (node (lf 15100813457) (lf 9297996777246626889772) (lf 15100813457) (lf 15100813457)) (node (lf 8707800064226900869260) (lf 9371972922318135263308) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389533805) (lf 8191093036038052151308) (lf 8389533805) (lf 8389533805)) (node (lf 102263641554972) (lf 891816086218522684) (lf 102263641554972) (lf 102263641554972)))) (node (node (node (lf 122887) (lf 1135020364721520718) (lf 122887) (lf 122887)) (node (lf 34637904994319) (lf 9298122879135705120814) (lf 34637904994319) (lf 34637904994319)) (node (lf 103367511432038389123694614) (lf 1130491476795719692) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1139548160517701820) (lf 675621312126959636) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 5435957263) (lf 1026916379263352860) (lf 5435957263) (lf 5435957263)) (node (lf 68723570860061) (lf 1144037459110920244) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701911) (lf 1022408385615937568) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244337) (lf 7305757412386998288406) (lf 3244337) (lf 3244337))) (node (node (lf 33537319477275) (lf 1135032458745249820) (lf 33537319477275) (lf 33537319477275)) (node (lf 5436416069) (lf 8043744288718243676218) (lf 5436416069) (lf 5436416069)) (node (lf 1859747) (lf 1022439174357893188) (lf 1859747) (lf 1859747)) (node (lf 3424613) (lf 87966836310048) (lf 3424613) (lf 3424613))) (node (node (lf 88255274378863047984037892) (lf 9298122878036193493036) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 122609573945543) (lf 9371927887421373104206) (lf 122609573945543) (lf 122609573945543)) (node (lf 1957999) (lf 8117504218126684389388) (lf 1957999) (lf 1957999)) (node (lf 918828890909671468) (lf 999920069864292414) (lf 918828890909671468) (lf 918828890909671468)))) (node (node (node (lf 1646727) (lf 1135026961791287386) (lf 1646727) (lf 1646727)) (node (lf 62125695688749) (lf 1135002771931398190) (lf 62125695688749) (lf 62125695688749)) (node (lf 1794139) (lf 1130488178395004942) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 8117288049742616723476) (lf 3260675) (lf 3260675))) (node (node (lf 14027202705) (lf 113254932594716) (lf 14027202705) (lf 14027202705)) (node (lf 8523341883) (lf 1135009369000722486) (lf 8523341883) (lf 8523341883)) (node (lf 123710025195727) (lf 1022420480512458788) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522875) (lf 6936696432321592819738) (lf 3522875) (lf 3522875))) (node (node (lf 51131384569877) (lf 783720900679024684) (lf 51131384569877) (lf 51131384569877)) (node (lf 14698520779) (lf 9371954898024021098554) (lf 14698520779) (lf 14698520779)) (node (lf 1892581) (lf 8190993956846249820172) (lf 1892581) (lf 1892581)) (node (lf 3457393) (lf 8191147092427720228900) (lf 3457393) (lf 3457393))) (node (node (lf 126455515504774) (lf 1035922479812231212) (lf 126455515504774) (lf 126455515504774)) (node (lf 53331750412365) (lf 8412724221582542372950) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040714415) (lf 675618013592076302) (lf 16040714415) (lf 16040714415)) (lf 95666438012974))) (node (node (node (lf 11476885643) (lf 1144039658604183652) (lf 11476885643) (lf 11476885643)) (node (lf 33538661834789) (lf 981886979388424244) (lf 33538661834789) (lf 33538661834789)) (node (lf 9224371956933029609626) (lf 1022424877485293588) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178773) (lf 8191291198819703324692) (lf 3178773) (lf 3178773))) (node (node (lf 1220629) (lf 963882476215304220) (lf 1220629) (lf 1220629)) (node (lf 8338874188302428700867) (lf 1135024762163740726) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690051161) (lf 1022420481317765168) (lf 53332690051161) (lf 53332690051161)) (node (lf 3457357) (lf 8191201130125690634266) (lf 3457357) (lf 3457357))) (node (node (lf 4228079639) (lf 927836086473244716) (lf 4228079639) (lf 4228079639)) (node (lf 100344827939109294114947084) (lf 9371873843126332932172) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941731) (lf 5903651734897633214476) (lf 1941731) (lf 1941731)) (node (lf 3473789) (lf 7305757426680649449520) (lf 3473789) (lf 3473789))) (node (node (lf 12550758563) (lf 963865983540707374) (lf 12550758563) (lf 12550758563)) (node (lf 1008921229322190992) (lf 8486529214475047567450) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056419) (lf 720654009865863182) (lf 2056419) (lf 2056419)) (lf 117656670355510)))) (node (node (node (node (lf 1335443) (lf 981896877879017548) (lf 1335443) (lf 1335443)) (node (lf 103915460010125) (lf 8412634127599762243630) (lf 103915460010125) (lf 103915460010125)) (node (lf 14094467220) (lf 1144039658134306916) (lf 14094467220) (lf 14094467220)) (node (lf 2089211) (lf 8191201123528620867598) (lf 2089211) (lf 2089211))) (node (node (lf 81605370723237347941498886) (lf 1035922479140667420) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 102816351084699) (lf 117655261069364) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053766861) (lf 1022420479841370138) (lf 139103053766861) (lf 139103053766861)) (node (lf 3260709) (lf 6936714444521079078934) (lf 3260709) (lf 3260709))) (node (node (lf 50031738724379) (lf 1008926169741606940) (lf 50031738724379) (lf 50031738724379)) (node (lf 118211393167559) (lf 7896125300132025040954) (lf 118211393167559) (lf 118211393167559)) (node (lf 123709890896033) (lf 1130524465366270012) (lf 123709890896033) (lf 123709890896033)) (node (lf 3342681) (lf 6936768493214165762080) (lf 3342681) (lf 3342681))) (node (node (lf 11208532131) (lf 918828889500385324) (lf 11208532131) (lf 11208532131)) (node (lf 1695823) (lf 1135019264605814860) (lf 1695823) (lf 1695823)) (node (lf 7315693645) (lf 792710504392294412) (lf 7315693645) (lf 7315693645)) (node (lf 123151744991239) (lf 990895278289256508) (lf 123151744991239) (lf 123151744991239)))) (node (node (node (lf 1171591) (lf 981902375571374166) (lf 1171591) (lf 1171591)) (node (lf 91277957943850287122169870) (lf 9298140893534214635566) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609976533143) (lf 846753702403866636) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523604031) (lf 5903651739295679725588) (lf 8523604031) (lf 8523604031))) (node (node (lf 3288604689) (lf 1144009971319816220) (lf 3288604689) (lf 3288604689)) (node (lf 68723570745373) (lf 1144040757645852724) (lf 68723570745373) (lf 68723570745373)) (node (lf 8523620447) (lf 1130506871300915232) (lf 8523620447) (lf 8523620447)) (node (lf 3506485) (lf 8191201127926667378710) (lf 3506485) (lf 3506485))) (node (node (lf 51129237069845) (lf 1144040757645852700) (lf 51129237069845) (lf 51129237069845)) (node (lf 14027399367) (lf 963872582355566650) (lf 14027399367) (lf 14027399367)) (node (lf 107598678076771388835266596) (lf 124808529117264) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408231) (lf 891800693055733792) (lf 3408231) (lf 3408231))) (node (node (lf 1026915284114751620) (lf 8486484153190006341676) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 122609573945487) (lf 9371954909019137376334) (lf 122609573945487) (lf 122609573945487)) (node (lf 7584210991) (lf 5682263785514463297550) (lf 7584210991) (lf 7584210991)) (node (lf 1008900883457245228) (lf 990906273405534288) (lf 1008900883457245228) (lf 1008900883457245228)))) (node (node (node (lf 109960827551876) (lf 1026943869269082208) (lf 109960827551876) (lf 109960827551876)) (node (lf 11879702701) (lf 112155286749236) (lf 11879702701) (lf 11879702701)) (node (lf 104576584825608357357895706) (lf 846754801915494414) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3383707) (lf 6936768486617095995412) (lf 3383707) (lf 3383707))) (node (node (lf 1812111379) (lf 138546787041308) (lf 1812111379) (lf 1812111379)) (node (lf 8523341871) (lf 981896874993221686) (lf 8523341871) (lf 8523341871)) (node (lf 140202833862863) (lf 1022425978070679588) (lf 140202833862863) (lf 140202833862863)) (node (lf 3424579) (lf 8117288053041151606810) (lf 3424579) (lf 3424579))) (node (node (lf 85837127663780156267462668) (lf 918828887084269612) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13893197963) (lf 1035930176393625658) (lf 13893197963) (lf 13893197963)) (node (lf 909421) (lf 6936642381429482881036) (lf 909421) (lf 909421)) (node (lf 3391859) (lf 999889283538468900) (lf 3391859) (lf 3391859))) (node (node (lf 3288670245) (lf 9372080991117006307372) (lf 3288670245) (lf 3288670245)) (node (lf 101553310987325458780586000) (lf 9371954913417183887446) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13577312605488510795824) (lf 8191029986742780477454) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 1144009971790233646))) (node (node (node (lf 15944059559947) (lf 138547525812336) (lf 15944059559947) (lf 15944059559947)) (node (lf 11363716799950764785684) (lf 1135009369000722484) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 53332555817037) (lf 1130491477466808342) (lf 53332555817037) (lf 53332555817037)) (node (lf 3326229) (lf 6936669408524805292054) (lf 3326229) (lf 3326229))) (node (node (lf 1237015) (lf 112157702848540) (lf 1237015) (lf 1237015)) (node (lf 11953940561512800755716) (lf 1135026961187029046) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 53332690018337) (lf 1022431476434206768) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408207) (lf 999883785980330010) (lf 3408207) (lf 3408207))) (node (node (lf 6375858203) (lf 1026915279751790636) (lf 6375858203) (lf 6375858203)) (node (lf 114912724082829) (lf 9298122895628379537484) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958115) (lf 7674539165976971395084) (lf 1958115) (lf 1958115)) (node (lf 3383707) (lf 8191201142220318539824) (lf 3383707) (lf 3383707))) (node (node (lf 24741897609229) (lf 1135002771930923054) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 9298194960918998990938) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 8191075022739054264334) (lf 1728691) (lf 1728691)) (lf 7516635141))))))
set_option maxRecDepth 524288 in
private def p29682 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dac340475f8ee61d7c2fa50f38e3219e63b68678a1e325c41588998a1df0ce422a50ed8d320652875d0eb095a12bc2588baca1d743ac5df84c117bd43ae26184c7174d43a65d784cd1799439e5ea84b5176d413e25b84bb174919b6827866ca1cb0a243c190e38ed21b12870c6070ec31da43b085f48e371d9c38d46758ed619d2866d0e1219a2f4a870c4c3099a2ed283bc6090b82111422184ab0622190483b854aa1bf1d0c36950dd8eda19b286dc2b505621ec286cc0d500bd435e2588bce90c3217c430805ea1ab1a7433150d39fce1b0a868c4550ccf014c333871c90f321e433250cf8e3621e63b387088e5321dc43c805e825f182c26183ff08ba1ca439886d50f0e0a5c2b58640825b04bc00c812ca19b131c5d550af9a9218fc69546498c42174c3244415a15e11e42c88415082607bc0f58024a1970bd4177841aa19309cc13883548e23186413781211ff21174347c6d70dba1caa21ad0c9075e144428b8435031a1c443b4868ea1931c0438187690eb21c4434884350a2a0632863c61f0b9a190a856c6132159418e3109062a0c3187483050c58ed21c427e4c4071f91430e2de83d90ae61d2c1d550c18e621c1280cc61b023e121c80c50bf8dba1b5a85ec6c70e871d643a150678c360b4483350bb8c3609bc1678292a173402c3b750b787fe12b422d50b58c360484259845ea1671dbc37ec77f0df941a62959068a163032405350af8b0e17ec23c50ad82020a32855c3130a9542a6138841b06060092803c48d0b4e020c80350a78272052c72250a5861a0e6a851ce7102923ce2850c3530725427e1a2805ea0f70d5c203849b08f13f463118fcd054e3f44138827320f51a163b58684a13b199c0294fcd8c46163c0fb81f91f991d2e3a587730dfd426e1ff84328cbf197c352509989460b1484c474f8e9e15ca84cc6230c691dc624c863486b3188c2ff827104e60d6423d42a98c4611d42ff82a88cb319643b842a58c4607cc152509783e6164284ac30d07250d7e1af8710a127101422150918bfe1072390c77f0e41423e02e8198a11b0274713508b81d6042a844c40908160092843c62305514216139860086bf1da43c1435b86be0d6c012454f8a56153a0e9c5330a6e074a841c37720be1bc42f787498cbe1d242b950818c460a9283fc7291fa6405232dc65b0e5141f63b98722a0f70d8c1acc36100490d561ac835500490fde1fb8722a0f3008409542c7858e16c41135077a0da1e0a83ac5350a6e0092839c7770def1d6437b50718b360f641a5808306ed416e82d8378a08716cc821506f83e6093a359c5310b5a410a32ec65d0d6541b63b48740a0d7078c12b823c9fb73f6c2b950698626153a801d0030c81419e1378292a0cb079c137829aa0c712743185061894618c282fc45b20bb0ddc82dc7210efe1bc282cc7210efe1dba357c7590d5d041e0568019020d415e0e885d103a9415602181d10ba2409a333c7530ccd414e1778326a0a300cc0cf81bc811f00bc10e808ea09f1db434b504d81d2039c300504b8a2217741f050498062017a823c04505e60d4c1925045834a07ea821c62303da1642820c04300bd40fe310902b012207a42d983570b2140f602e805503aa008c194503b8872180281cc33f076e0fe281bc0450682017a81ac0f3080e04aa819c5330c3e1802818c21f205540be07280fca05b40ac04885b3044d40ae017808e8d3b1db434e502985ce0b8c7b950278086067c0ea41d78086075a375c76b0dd5407630f901ca04b0fbc02f50238536063c367c6cf0ee61a32810c615203e117c14a87210bce197c3b7862ca03f185436686d50cbe196c3b7872908ba117c2f285630c5940762ea8642a0370b4c04e818a9fff186c1a7811f1ffe197c366872120330a642f984609fff1a1c3788fff02b9405e30e85a90c65405630b860d05ba1902809c34700bd40463b087690da1403e24a85229fe3101c24a862109ae3fc27fec61705ae3ff47f58640a01b3fa42b88378a0171dfc36650098c42101c23943f78cb21e021f9c3f300ba0fda803c3d706960dda7e5cfcb08f5401631181ed05860a927f4c5a71fd1400e7f582969fc714a430385a11fc5400631182c50c6615f41504fff8a2e0dda7fdc61d0b620b243194fe18c420d5c23c4fdd8c423f727efcc25097e3f843268c230c3a18d431985af17323fec32f872108fa185c49d849d17fa04747ef4ffd8c2e0b5c08d82b303ca0a5a7fdc61d0c6616c44eb85af173218d423e86871276064c0418ffb023a12745fe4ffb82ba0ae455d4ff982420a6a7fbc1191feb04040c44ff38c4210342708ff186ba11ca7f7c621081a13841ae847a9fdb14c418685469fc330947f082d71fdd3f866128fe10c3a3fb27f0cc251fc23fbe5af864d058a308a7f0cfe11fdb19346114feb8f023f9e3b986ce9fc30aac30b8fe10d9a197c34386a50592275c55d893b03ca046c0c98fe70c62164c2d485af18322e640d98fe98106084a7f3c47d02ba020c2538b989fc33f8408d893a9fcb09b41494fe3836614fa7f0c2ab052a09b455d4fdf869e117a7eec35d081a11ea7edc7730e95191e30f86469fb309bc14c4fd784e207527eac61902420a5a3bec77f0ef93f4e32d87869fa311e42ff82a69f9f020c0ae4fcd88f23f2e209841500493f2624e84729f8f12d41a583130755) (ReplayFast.packedGroup 6 0x457e1ae849908e5457606580aaa2b71c0c39351598b5e18ca8abc5af0c6d45562d88982a2a716bc2538630a2a30ffc242914f869e116a1dac2df0eca1e1438186090b8a02741da83af06920d441a5831315fa2b9457a84d5081a125c239514d8ba6137c323514b892a11ca8a4c601228611128a3c35108b54516393872b0e061a548948ae5093e2bf446e8193023a062a132c26500bd450e0768104a283110c89fc0eb020944ee08e912d869e117a895c44708821044082511f89aa1034239511b8b3a18b2885c1e70535441626884cf22032c6457790c38ba6191a85bc57b0aea183c295854b0ee60c441e48aeea157032405550a983c61cda841c47d0ea241de08e88dc8797160c1e5506b85de0ca2832c5d32271417e31982c505922374825cad51ffa260a81fc607221510d625e8434a05b185c83b502384e642a280cc61921053ffe2438ffe882b188420a4ff98696430a7f2c61920bd3f6630d90229fab07947ea4075807e01d262dc5312255315662a8c5a9f970d3c80c4711859e1c42097c61b025d3f1e3108fca90f300bc81f477f805e40b23b9c60f21551dc631087708edb0cec825476b8c363fe23b4c5c31f8d1d9e30b913a8ecb185c89647638c42446a3aec14b223d1d660a491008eaf186c7f247538a5621e23a8c61722091d3e30c90b68e9b16fc83541078082041a39ac2cd20c90a5e30d82968a7714a429d40f9805203e22a5c52b0a9506de01581b6836b00ac0da42fb805a0bea17ec02d05f902260138088810b009c0424087804e021a081c0390205027e01b809e839b00ec0e641cb8076072a17fc02d05fd03ee01480fa8e63186c7ec4317807a0c5a18cc03d06310c5601e8314863b00f418e431b807a0c6a379c7730de51c2e3b987348cd71dfc33540078ea6001a373c7530dcd1a7e3a9869e8ce31d4c33846ed8ea61c2a372c7530dd91b763b386e48cf71d9c33d46cb8dba1b2a360c6dd0d811aae36e86aa8d2b1b7434a468b8dba1a2a38ac7310e291be639886f88d271cc434946898e621a2239bc7590e9d1cbe3ac875685db1da417646bb8ed21aea374c7690e6d1b6e36d86e88e3f1b6c38f470f8db61c3a377c6db0ddd1b6639786d88d731cbc35c46e38eda1b8a32ac76b0ca91a863b586a08beb1d942fa46df8ec617d2335c75d0be915ce3a885728cd31d342b942ed8dbe0bb2029c66b00a5198e33480528cc3198c02946578cc2014a003c657000d400e16a85c90c2e047c0f390028daf1b5c36e87890c8144f626582d702420a542f98617052e15c42f6856b0c821c8e3c087730e46118a149c61b05250a6e30d829a852b186c14a42998c360a62316c6150c59190630b864088bf186422f44638c32118a22dc61908b5117630c845c88c31864230453d8a5214f229fc5290a7d0bce02282f2a26b00fc89a50b1807e42c2324c4e50c91415e0219056811f033c0475053808a414a163c1ed058d422e020908aa05f00c4817503180d640c20e8c04303a1075602181d483b3010c0ec4329808a0ca2196c04506590c9e0228326864b0114192432b808a0caa322c61f0c893f5e0218fd688ef188423b44758c4211d223dc62108f511ce310847288f3188423c4fc98c423f2231ac61d0c69024e0178092812300bc04841ab8a6e06aa17bc53505ed03f601880fc815300fc05440ad807e02b22aac5330aa9042e020810a8213010408440ab807e02aa052c03f0149029e01f80a6812b00bc04a4105808204120ddc0330375070601981c0837b00cc0de41bf806606fa187c035061d0a8631182a08547188c15142a78c460a9a2a3c5310a8d18de30e86368c67187431946318c3a18c21d9c03f076544be30a912ea0f7188483d41d38086074a7eac2b50c851d2e1d8874b0ae5190e090901f1fa915e62bc85750c8544ee16f84d1225944e630f86428cab19540035137a1ee090203ac0a500e601d42c84fd388d204b217ac3290a6a0bd43004f9b9ada38cc09d8e7a881f103c20880248e0b1c1479485111e551c1628b85151f3501ee2c4858700f641d21dac6170b8e0eb43208fd30e090ece06583b522690bce1d982f3064d44d603a80a6a26700fc021824ca26316840d9820ea25f186430b8c04a24f449c0228446a25b17143048640a25714dc2c481bd045144a61a583d70759449e223844305ea0c9a892c405083d448e187841ea24336c473881471e71447e09981471b01447620b8600a237101c3005119a232052c0a78d68a23339e40a38dbaa22f362472881551e7144567138fb307463eb2889cf331bee0e8c79a51119be2373409d8d56a21f3b7c74d81751bf9443600880130255153629585c50c2207242a646cd806200d4211465f8cbe1b32885c5290e6614f2884d1031c85441e36886c58ed21b1414446bd8d7a1aa63ac86a89b0b3b54726813b1b093f960f38fe4a20b0ffc261845c8e071d643815103a202361c09d8ed6a20304cc0a38d7aa1ff070c12550fd84ea180287dc61b03ce0b3414950f984fa1ce639c87590d791a9e39b87690d4d43de35786d2a02340442fa50f589b614923a0c7410ed21c0286ac7590e7121e62e0854a8ccb1d9c332805287c30f8443c805298ff014c86a81b498f71cdc3b4877498ab31ec6358c57087e058462a4c7b82d2058c63d843f1965316e6688c9b18b610fc0ba8c7e8d03)) (q (ReplayFast.packedGroup 6 0xd1c24a85208ecf2bf470491b70ece132c8618b188ecf0ed47fe8afd236e0fac7048b112186469458c8af50b8218243b391890e4e417c3a190b68ecf0fac290847d21862c642928afd162e0b8c3b351b795de2c448e38af52327170c29584c9237945ee15e862c9ffb2c44704917b21862c6430485c11ffa2c1c88083b500ba193458b916520be2b942d8898311ba066404a8193010636427fecafd0c3245ec58391011c120ed4588852b21862c642e086090c9a2c5c82f85930b5216bc2d88b0d15ca260c1a78ffd234a2bd41ff91930e4e1c9439b81e503c62b544fe91a904d2438453551a5863e44aa8bdd1a515fa2c4457785c3160e440470491c715ea183c8db8b190c9a45ec58b51b796222bbc18991011c120ed402e916d13fa02ac04e83411c5546968d28b06a36b0bec36d8052a34b2c4457785c32202471c8df8af4a2d316a43185105880e0c2424d841a9c132c447048b190c12170425583b5234a45a48db84db15ea135c57e83eb0c1217042558a6b0c0a469c3b391b305c60d3c8828526a34f122446e47678a56170430483ff14d618148d38ad50c2e47243b0826923961d9c8da51cb8f0241f43a881190545472639287830ea21d9c8e45169a34a2c447048b190c12170425583b50a562c1c3268b17239645a427651cd893a18d28e5c64d162e29ac30b84ab09c22bf42ad905f161a164c2d785b10c0e2b944c1847f069e3ff40d9853d0e661c843a490b508be078c56a91c982320a944fe51a59622471c70484f3076a2c642e08609234a125420383450835469e30b82d704da19043af8780a28b01748a251a5963212ac02e8801160e13c4277864d0c42103458b905f0aee40dc8a44e099622382426e91a515e945be32d85f49c13471c8328e089c5301c40524e0996222bd4583852b15de13ac2e191a716222bbc18983b500ba20048b789fd0156075c04e8e09068e40dc71451c7876a01744009145a06e0d14202841f22831114709c0e30209382628b85111bf638241738e130466388a882c4a115c90ed68a283b52282441457a5141876a449c8618b1909962bf47eec40d22823f728a2d145076a471c40288012389471e58891c715ea45141da8aef06560c4c4028801238204247a08ecb02d63eb28e3d145076a20144009127238b017c8e091c387da1492893d127020a44ac0108326a28b2c1c88083b50c8a2c643269145162d45ee8bd905ea28b2c443049144a383065c02f51bf8a5646f630791bb86261dcc8dcc35107fe1cfc3a2907d21821c5423183b102ea10da8dbcb17094646dc8305083849e09440f881d4a0ef11f422d4e1ba18a1c921dacb111c3641dc57a84ab100a200402f8197234a2c641da84d707da2bf48dc878120fa420c29351b98b82183c40288010c821d9c16b89fd15aa175c8bb80a320dd0ed65888e1b20ee2bd48d28b190b82183c2558aef09e60ed458b849920be46de31a904b91ba16c4162904a876b2c4483b8af506262004402805f234a2c642e08617032e183c255852b076a27f48bb84950a4e0f5406583f115ca168c1a583ab0e021bfc8368fdb0a9e07840e182488cc71ae433143b5862617041da809d0ece0f543c285270e06125c1d8834b15c94696255852b09b2137c80e8afd15de27f41a885c3062602748d283b0a0ef12ac26d84dd09aa2bbc58c907715f946d64fe91a983e60a8283bcb110c12170c402880100be29ac0cb91a906a218242e18605236646d44fe83b505be1d941ea87810a4e41f423e907708bd46d6402880122ee0ba28d9c2ab235a2b5416188dd1306122408e85a52363416422f51ad85ae1b5c89e51ab84da0a5270dce1b160e12ac58891ab15ea183c8d68b1720ca2c648a2c5c1228946be13a801b025146b63269065163146ae2558b1109ce2c642e086090c9a46a658b9145a0be16a42ae4e1b895645142758b1115de2bd42e18b070a56386c8d3cb1722ca2b941eb91a50ed13cfe0d9903e9c372c445778af506260cac2e18b070a562014400916f13fa017c04e8a6b1c363cfc1d791a58e0241b43b94f3f8a2e144479f51a180e202b28a2cb1115de170c58384ab23422c5c2ae90170b5218c48a28afd09c62c64304905ea28b2bbc58384ab08ae13bc1a8847d203a0b144fe8ad5013a0b4c8a290b4a3432c4457785c3095619348b78b1913fa138c57e8a6b23422b943268b190c3e15748d1c405233d4686302848106a202742d191290dfe44e483e86590b0a42d422f862d15aa04641559080a33f14c4186919d883e466e82680fc9c370b8c06a80c711ba0af470c85111c35466633186b904b9464615582c52321465e1f384a10a4d416682c862ca32b101c24d830d0835464e3268b17220245d482f85af15c9464689e8ad4a31f1284186918d880a106a84ac3e706a616ac2509094a31716ac84a5189a0ee0ffc2318751069e11f457291878b5e18c28c2c0712161460e03880a6a30315ec318517f81d604a28bec4990c6245ee2bd8fc8a2f30f9c1a983c8a2ef098c02f517588fe0d3c3a75173893640228b8c47f229d45be326901d163145b62ea8646a2d709b414d4fcf83263f3a8b4d05f0b62260c24e86351ffb0b1446e8ffd15a9459e8a98ae508fe18cc46e82ab0592064c08e815d0106260a8b2c5af093e18c28b1c3d70ed1440625584bf097a44028b0c5a920c1) (ReplayFast.packedGroup 6 0x24928ffc25f05d147f623e91fd0b4612845c251fd955245ee302917a8acf45f426d828b08fa07842b38c29178e1d141a8878120fa117c8fdc11d1281159e8be84db051611f40f0856707fa17942f585f308fa47ec860865b23fa243408e84a123b6117a8fec35108be04744a182dd0e8a171c3c190e3051203fc0ba844506220ec28fdc47d0ef21e1c8f990150e8a157c486917b152947ce23e894315860af4250862d0b462e822b3d12f03c247cc392865b0ef21e1c2b34715880a11122b3c71523ea40543a28567152a09ac3028760a3eb250c561826b0c0a0af48fa8760a3f340543a285c9145947ae135860523d91d162e390148e2b1784306861112862b0c61282bd0c5a16742ab8c1e851745f423e81e109ba137c1458c0117d22f1c080861307fe0d4422d8725218a10dc18990c718450a2e0f091eb17a2184c0808bb3218e2ff42e1831323f2153c3a287470e2a1b2c21b85f3051547e68638bfd0392407451e51eba3d607828e2c26f238947ae23e91eb0bca0ffc48c8a9f0942047415e8b7d23ba47de2d19058a3d747cc86391eaa3eb158431651f388b611741a8811d121947ae5f286150e4a196c862877923d609ac302876123da15848bd893aa3d72f9454a8a9f15760404189843697cb18443098be4a2fb45f427784ed23d632b28cfc72b0cb642fc3c3876b0ad6405283fc1210e2211742b5907e995b304c600887f10fa12a44a0811d228a467c02f862307d204b46558511195947ae8be91eb180619345f851eba2fa13b48f584eea3e31834392865b0ec21e1c2b39014a17b18440e4854d217a0a1a8f7c2bb0c5947b629586110ec147ae25491e783c2479c60a892f05ba04748cf8623025a328a8f3c1e123ce467a8f4c2bd1585479e311812d23c6328c32691e5859e2d9a8f1c121023a23ba8cfc4051622467c2ae91e180b64512854c5cb2151477e0fc9080a3bb117c22e834f07fe2df28edc351069e2dca8ecc2cf23af09bc15b91a6a3ab02742e5823ea37f048413791bea3a705840b28ec4a3a3042c84580ed0545473e335876ea3971c8422f51c984de42b28e3c09d0b9644a28e2c26b14f946fe388845d0ade45ba8dec58f045546de0808613213546ce1a8809d0b960eb28ced19d03122cc408084e7167d46be1378294a34f407c14a517da2fa12a28d2c2d9059e28428cec351013a117c0c591998d2a1caa8c8d18915820abc5b25189857a0adc53e518787fe079c388517da18e187c89c857f0ba613ac2029149233e459e1a0855ca2ab455415e82b913b5455656082bf12d94406202841ca197046c14a50b78b5a151a83bc1e5052d403e2eb85909a53101c83d849b024e408a57ac1ed05412bbe2988600900b07dc31dc1f921110ed6036902a83c30ed40f08433163218ec26584d309a22bf45778d2915e918ee31d83b503c210cc58c8805162e403c21c8ae5069e128c31a82c523222b5436a88dd0242196c82fc48708bd403e8be8afc900b18ec1da81e1100a20042ac905f15fa4704807505f876a18ec2ac81e1100a200482f91c515dd417e2ac880510020d442ab91c1161a29ac291859d0c0611f446e811d057a46c2825c77919f71a240ae463b960e0ed40f084331632193458b863b19f62bf4704c35d1f9134a62068d258646110267dc3b503c210cc58c864d162e18748a98b1115ca2bd48ba872b0d16459c2d8898311ba27f415c8a6a8c772c1c2198b190c9a2c5c31d8afd1f9215ec831463b95de2c1c2198b190c9a2c5c880835122a62b9423f88dd023a117c393872b0dee1a2c803915522cd10ce2e6864686bf0d7c21941e1876a0784255863b162e33ec26f84d709b62c6457e8af523121cac85f84a3232218d267dc3b503c218ec58b861d0a66431c58884ed06ba101c24e876308f218d4078829d235d336e00d8274962314cc191905e93fb11fc08e8fce9007196c22e463b89562014400863b09ae136c57e8af50ab2155c8e0805f161a29ac1f6859d0c06469c29384a111ba2b9415e905922a118ee583864d218e2c620f0caef0c762c642e381e10956200c58b89fd09aa126457a86350c62182c82549fd90062c5c0f083b50c761884299880109e210342ab91451621200e31d8b190c9a2c1c1da81e115de14cc40288010ab21254203876308361074134855700be470417c80f7161a29ac293859d0c0614ec1ea83f10e761cf457286f90d820d2c1b9862b04fd1ffe2da85908e970c442aa463ba18e0ed2252c2ef064907861da81e1218e13ca21cc4a5230d07861da85591c122bbc26e8b19076a2bf425585330aae27f421c83b50ba2155c58685290b8e0d4430c88050ffe200c400859d0c06017c8e09177015e0ba48d9863b0142336c1888553049609440f080970e95336e2e882310a6615540e79051081e45246618d291a4a33ec66d8335022e077c8cc40a183ea02841274439962e187483b832108721d9a83bc61d076a14cc82fc405229127f61da8e090aae2c3457e853313fa2c5c30e84050946454c8a490cb18c70c3c20d49fd95de27f404e84dd16320b7c2e3835109561674301840518c60c441d887010dfe1c0c374907d0f0a14ec32082f90bd641dc20d4c63a29211146318105003202b27fec4a30c6938261da90c709dd2c468a483210ecd069e0d381d08ecf454c187919c876b3ff41da87671c12))) (q (q (ReplayFast.packedGroup 6 0x182c1528a47243e1e0432c847d20751d4e7e78567051611f42708753058647746098ab3139247bc3b7877d244607828eec2c3093619344a08bc7173e276c80386f10efa1d140f047539f9e159c23481e109c20a948fc87810cb211f43a98c13125e40ee24d8b8f0b4645ec55947539f9e159c23481e109c20a948fc878321c61e143a187030c1a0b74232828b0c46126c8ee826b051203fc222831106821d4c7ef85330aae0c8481d830f04e6488607e841ea3bb47744f651458c9a25027e7c56708d20a2c23e8c2912864514278922105862b0c4ee91ef0eea1de487186890586277456182ab17d6250c60a819308fa0784080861309362e840418fcf245a29640f9908704e60b8c0858e9302f637446b680a3012948c67498d71245f033404a522d84d648ae16c8288a4430a940f08a5905b22fac309810108fa2b0c135849b1742168c8bd86c50ee945161458c151852159c234847d09c245141618ac313ba47bc3bb86f7093648828a2cbc9054a296404e8c29179230544a1888511022b0c15e849b228a2e841f9805f07ae1c140638e18a453031c05552278b9e1642912c06b02552c46038812a8acf159c251856705162c4290fc2df224f1724320507382ea37da3b4c6bb04fd0a2e909876909b20a2a3f6c26b23d91da63f684e309ca11a423e81e10ed2304c4978bbb17b6401430990c7139230342d283130b862acc8bd87770e86153c0e4901d148d1da63f6846909c613948398bc717d2250480290c713b6308c24d8b9f07ae401c3b490b38dfa1bc2839c7ed08d2138c272847d093641cc0f0810107e6431c23e901d2272161484382730216449c16c88bb145a288c4f68a510b460f5c8bd90b30ed1449e76185111d8941ce48c8b7d200a168c90f8a9f20e645ea3f6c7ed224d488e60a8745177548864a18ba11792401c4ee521f923226d45d4900716f9449e8938c00a43b42042c29138a43707cc8435219869e0de28fec7210d0d478e5598c09036627228cec1e323a9459e0808288a2932cc41eb8b28a27706b417c85468fdb46743f684a3229211f425391e31ff6459c89d91fd08be17ac2b4834f165223fc4cf82b32359459e7fd872b0d16459c395868b1ff6486457781e0a4332d4c4778b29132a27f490bc2b914f9459e5b38c151742250c4ee82b313f945262519148a2772e8489d8942a293115c588c4ef09da0b1430e90170c6615dc2028b1122ce452229ec1b30c0e14f290ac5710535483e3268b52a3f70ac43ab47ed88ae1fb28ebc2c315e946760f0845708fa159c909919d241e139c8fd8121094e475a8fdc47d167e0ffc8fd520f8c4a478c907519d88ae159c30c872b217e4674167826f02421cd414a876b0556079480e89570b6218ca8cec4570ace128c22b856724261cac34a847d16a6407450882d923c623bc0c9919ca4270b14908c5790c65483e23e91d708be129c1a88bc6a41b0b4c0f3876aa4170adc15888cea40f07a4127520183d216428fac121053147ce0d9827ca3cf101430051dd9516471c54a51d7a3ba117c27391daa11b101484685fd2291472e1a885cb0761467e2e68554a27b0a74300508d880a451430090330a621572577c26f059e467a3f6c7ed15de07842b38c0116ca0b3c9034cada3424232577c7ed03c2159c3228c29195a30044a0811d05ba183423e84a115de2fa48ee8ac102021c9413586c4995b1fb40f0847d1802250408e91cb178e304c6568193227a2fa28e5c3510e8a46661fb845ea27b0b740808751233206223f6c5670fda449c89e51bf839242b289ec1e116920b3c492812d02363bfa893c7ed0ace24940f08645180619345f88aef237e2f42891c2b7023e469a3f6d1270ace1fb40f082dd0c2a11f48f1812d196632c432691cb228644f48915143880a110c8a18600a39724bc8eb8b52a10b1ae438647eda24e18542b381e1210a2bbc3f651238c2a4802577c4a10c461014220844306820414010800b04e6038c5779122a10b078489386390ace11f42549085239618143268ab2a39718543268ab3125e2f6c135811d07fe47c422e517d8f0219648bd512788fa07848be912716ce0b3c1378121234e0adc4a15127a2fa2b0c302847d224e12844a191f3174204743b7834f2395449e8be86150ace11f40f08943095204748428beb0c260ffc8fa50858c46479c2029127088614cc8428104a41315b422d51ef8c0a16948f75207a3c604b477f5127a3c2449a902c0690049480e08082d91d9147f623e91fba3c611728bec6450acf0784145856722fa30046148be905ba183408083ff23f61c9432d90e3218a1e1c21b9015062216dc2e08c23158209ac85681c30aa947ee23e91fb0ea145f62b3828b03c245f46018bd1124a46fe080860d05ba11f4554826b0d8a1dd43c1917b0abe40528bec28b0ace44bc8be81e10fda47f28c4c5c914a11fb623e87ed23c646fc89ed189238a407c89e8b3f14fa0ffc3a8860523e146fe30682dd23c6246447783ff025e18a48df47eda402047416e847d09424774395865b0d2a1de43c390150abe16dc2e485c122f62aec54f87ed0fd627b408081f30ab2063c04b9177049d480648c88cf07fe09ac30291f122a2128447f51fd97d60ffc309847d128604748fac45d0e4a196c3bc91f48acf0a2c8be81e109b6159c6018c0117661d143c0865923fa) (ReplayFast.packedGroup 6 0x31b663a8149026e31b263acc750266327a953c0b9018231226a3c01100aa024227fc4ff1996333c27d8cc889ff351c69f84ff1a85351e28985031a8d4a9639b86d305314a8e14a815b25431a2436a529f80320242949c5fb0a6614d42228443076e0c9a3c9c79325254a762b88460a53714c429b81bca52b4a546625299877e427a94bc4ad07fe117294ac5171a614a4e664851119951e4e28a85171a7d1e463c8879300bd4a060189280a5230d0c068838707f54a3e3c08fe705294a36298853300ae1572945c1d504954a263318258a50f4144125528589a62e9a874c63921d643a2941cd3d1a8e10bc64b528181ca01ac83a527f8e5642fc14a527d86a2117a93dc34724f3035c1fc5277898612c459c4b37966e12dc5a246678cce113293ac5750afa093a939c6e50e3949c6373871ca4df067c0dd526d819e40aa935c23b1ecd36666cc82851add49a6138926783ee0a82932c1d10aa9498e7718d950276396a7a7c5b304593a7e7ac8f4f050a3a7a694c12723bd003e0078d28a4c3035406b82e89eb736ac7ad82031efd49760638e2886b317fc1ac4fc78b1e07dc0fc8fc6a4b70ffc231525782023b42458c8b11175494e00f81bca3ef107c1c7841ca377454424291f68ee714ac3b948b9830237d2458c8b124ae22ca232c5ff08ca11bc7e690869163496c457d253117e49742db85cd1172191426e88b10c1e14ac25584df237622ba92fc26b0c2619aa92ed253227222fa92dc8b50ca222f49299213117d49660808e9ca4af494c45f9213117a194445a925589b219121acc47b06c60d62929c64f116a1b06360864b117949462068440a1db1994876524f80d64202926c2f90a75492e0808eb4a49302ec12c808521ba1ad2923c7490d49222e26f84328d8310e430e84a320c218d42bb85930b6216a4155888b116e229c0d986c1248b106c211840b01f91b0645b878d05f2490c29f841d0e7a03dc360828104d218023c6c78d116e181c4535243881248fe1a2830e8f1b48fc45e85a90f1a418445a52418956191291fc605114d48f617c83728f1b1e3491cc8bd0ca222ea846c4e507e51e3691c88bf0af2229c91c88bf20c622cc3c69065115d1e368a988ad069e48e445f8607116e155c45c861f0bca1e341eb84af0b8645c43938703247a0eac4588311211948f630388b722a6155c456916311711b162f385e10d8944ee37b86a906e644ec107523b83ca0a4a91cc64f117548de0f2888aa46b067c0e8463b8bfe1a8431d82a6a4630f9c8504ff585ba3fd2916c6930311489e2a2841ea4030d748045173861a1082365cfdf18190a362a681c90e8e1b2c14650d7834e1552823c329064a411c9134fcf821603be07780ed0c010e2e03480c52056024484f80a506a6175c1c5439d8aaa15721cac39d0af60e521c8c39107021642350c27103ee0a9a1bfc33105d603ec1bf82fa83971a840e5823101493cce01380bd0cad3cc606386ee8d47051c07d455181be04cc07d43d185d60bea1e5c3cb07a1152606883f889ef0d04195443d86ae45ca1dcc5750b060e621c5c5b324010dfe36d867e86fb15ec2c7822685e70dfc1c585908097012c79b41cd877602a20dbc7430dbd066e07886008113037407d404b86760cd479a8f33036e3a4c0e680cb1bee012c04483b703063cea025c33b1e6a07340688d89019637dc06b8f21036e3a4c19c8f31006a0cd479982ef008a0cbc6608cc306ca0df41c283e9064a0c9c2a485510aa6164478e82f30096066c0ce8f170a8a06fc0f78175080a009430080f11db10bce0fe82031e2e15140d081be839b0ce479883351e66011437741b786723cc419a8f3306763cd419781b71e720e0c0e68df70776032c1fa408986723cc419a8f3305de0cbc18785451e2e14e419d8f3500a20c9c1fa85490aa6034406b8f1d1b123c840ce82350111073619c8f31066a3ccc177832f06763cd49168f3b02fa44fc76c41b7866a3ccc02283391e620cec79a832f036e414c0e683e90ddd073619d8f35066a3ccc19c8f31065e06dc82983bb1bee0ee47e7843d05e60bbc9168f3b08fa00d40228cc119860c3c2a0841d0c02164407181a9004a01dc0be8ed8836f11f4197833b1e6a0cd479983391e620bbc916852309ed022610181cd21ae06da025c04b00a208d403181cd0112437435144f7866a3ccc197833b1e6a0ce479882ef245a3cec27b804524621bbc19d8f35066a3ccc19c8f3105de0cbc1f492338aae0c3a918c3351e661544197833b1e6a0ce479882ef245a191c2a98f1d1e760fe406580d71bee094479082351452134c525522d876e10fc192522380d602428fcc1831d25477603b812aa1af1a8434d409f80c6027a84fc069018a029a835c485091223ea377c035213d001684e80530d061bbc0818005062940ee20684429fab12cc7ea440f881e110a7e7c33d20d506d60ce81b48437086c0df456797c6435c5eb428b8ace1274145475383da4202145c567092a159c2348fcf0ea60a2c6098be920760b0c24d894113b62e7c0418be903c2040416e8193021248c281dc60b054a078452b82dd243e1e0c8718101158209ac144428b85161d4c2788fcf0ace11a423e864d17b624bc305903b05862acc4e491ef0eea1dbc871877d243e291c0f985d7210e09a40f082dd202a42b42e081c3181a094c1e28554a077)) (q (ReplayFast.packedGroup 6 0x2eb42648bd484a3133c2628bb6849309442c28248847f16fc11f4c7f95e2137c584471f88ee11e420684f08deb38bc2178e2a8d0b3fd434a878920290bfe17f83928d030ad44744671a0ea0bbc3008271004915462a8818a8caf031c8c14553881a138c23945518d261e1a2a1c01d0042104c094847888a30abc14a4403819a1006035902a86ff192c497434d9c5e3f041d18fba85ff16cc815839485e706cc7a84089821a0222105c5ab1fd901461798090809b0ba4028804d25ba039477480e31d5a031c0ba8e0c809b3dec02e805101c63ab40728ee9003201341058f76842b13d422a420b82f205d417f404d80a20d347bc804d068a3dd2026c0e31d5a10bc197805d00320bac02686eb042a0c52026c02d01c63ab40888039009a33dc67c86571e66082a1a6c01300160c9606a901285db0cfc1dd8324845f0f1484f421785fa1b8c38c8450841702dc82341cd81a231fa091c3bf0196029a043c06525dd014672f85511ef6014406d8e5f01f619fc38f8087004207347ba8345024611542278335067610947bb8f7926020e1c9194123839a3dd4043854300a2397c02680db09ea048c96792911ef1048e0918086839b397c02880db01f619f40438543009a4b0c091c0af0032004c005801f012242248fb40879cbe15446ce80130016021c05780bd213902661dd80a6810f367402880db1cbe03ec33e86710cee1a14340854301323d44014804d0032004c005801f004233d467b8cf925720cbc04383651ef64b3c19c83351eea3ddc1879089083a150423e80ef0c023ab40788ee90aa601947b38085033a082c0ff8007069a0dcc89d86f50da60bb42008403020642ec091408781b603ec33e867119ee33e4043806503363ba2028ce5f00a2085c75681cd1e3e051c9748d9c839b397c02882171d5a0734774837f1b3a05547be92dd1ef603547bc80af021a00e4014804d00420cec2888667084a10ac2178f7f1eee146c2348329218e13b2112c2250afa08ba1bfc01309cd0736009813b0399085e00980eb1dd204cc09d8f1f039b139c6ce405180ba0cbc1a08347068a3ddc7bc8f7b1eea045402881cd1d5901467bd83451eea0d047bb82eb068e3de4197805d003210bc02886eb25da08561cf83a325e90736014804d003233dc67c80eb1dd204ec6ce838b012238341b2837e8133397c014804d0032004c67b8cf901323ab40758ee9039a085c78f8551042a04ec09f8d9d1efa139c066838b01220e2497e83411c1a0d947bc8f751eee0dfe05b91b4842b397c2a88543039a013406d80190026002c10a92b91eea02bc02f9037068e3ddc7bc837f017a0d949794551822a3dea2a1c01f0aa1085e009800b042e150c84ed0131ef1411e9738d9c8aa300f401d8f770aa63d9a2a1c217039a026475680eb1dd2397c06081330226013406d8019257200f401b81671eee0bfe70692ff1efd085e72f80991d5a03ac77481330226073402680db0042017405792b9007a00dc0b38f771c1a3dfc21f909c839b08540e68f74813308547ba8099039b0ce47bd419b81e6066a04cc0991eee08547ba83411cbe007c7bd92530a7206ec2a885430a720d0408680390052013400c802119ee33e491382ff0dc61c6433081cd042e0244823842508a107366ce822b017a02c40f48f79039a3832913c3410072013400c8365012236741b68f7907ea0edc1dd8f7f1c1a13f421580b10ccd154608680390052013406d8013015e014c95c871f0db60bfc2a88f1f028e36740688f790a2611522a8c4e701aa36741b68f78842b007c2a240999cbe007c10a8f7b01323dd42a2c54503790266217810d007200a40268019003e0bac0de853905fa1b8437186eb0cc20c54057839f01324bd210ac3351ef501460868039009a00641a383451ef23dd479982151b390136009800b003e00648448cf719f2413472f804d1eee154c7b381db1ea2489c0de404d8026002c00f801921124be475680f71ef610bc20f8f7b01ee004c005801f00324224028804d01b633dc67c8451083a180438c80f10cf23ba407d855125fa3c7a938d2710899154e2a981d4a6030d0419452ff878a029a97ec13b1b3a03341c78090a5f7033404852f999ee33e407752f7819a40aa97ac0a71c194bce0488d9ca5e31754863928aa5df02f41b68086a5db0ccc18a52eb880e11e2974ccf719f205a4973c38b1c194b961b582faa5c701a40628090a5c3101c23a52df80d61dfa96ec00b0026017a96dc1a304e94b66004801100bd4b5e1b8808685e30bc418751b5807a0bac8da45518226154296ac0f3080e04c2969c06d00de1642968c545061d4ae601492b8a59f00a408a833b25714b36062902a89cf00bc066805e87a3139c8614215865e017437083d106ca0242106c20d0aca0852965c51b03314b2608a80fb21e6113284ec3c506491b961e2918280071b9484e800306294b1e19e83c509494b1606b9012a58700b419c909c8eb31d646ac81371abd4ace959814d026e30c2960c227045a033c04852bf80e241d295ec5892579319e0598c66a57b4a6c11652bb8bf60be420f41b584f606d295cd09d256f19f407d52b5818a01a405252b3993e04d462052b1806600bc11652af81724ab60328084994f344409b8ca6a557030c05a8c66a553129c1874c7f87120242015c02d0056337263ac19d18fd) (ReplayFast.packedGroup 6 0x25b415788a0a74b0ab415988cea74713445e953a1a17e1e2436a865b07fe130c320856908c54e7e829841e9a4b1014692539d9382047c450539b823e4b0624392c0a733171c54a53978b8e131c32053958b8e1334320539383d2093267dccfb0da927be15789ee836f14ac0db854ca72339440a88e66a33b095c8ce538f813a134c713538584d64e129aec2b903c6095c10851cb813a472a9a6d35d26994e360f382b30106095c149865f23714e2e0f39386a653192c5f8509b84de186409093752652426a9c4c0ed02154e1e14990b9a17218b29c2c1c3050d4e0e35d827ca70300d4017839a8ed31da43ba51b5856646d2984c25f26114dfe0e486d121c60a1a9bec01f025148263ba876f0ec21c8490452fda5fa1c4a36bc6d705354dee39a90dfa1be15329bcd02704954a762719250a1374a7414d4e1b8202131408e909b1c3611729bbc5710ada40443b55375859e09bc0909324a6330acc0f2859b26314dce2ca82570a7a1a9c898537180d64bea9b7c33f07f51ce60d9853d0e720a02947c5c702360b5c269928f0c81396e0d982b91cb54a86950815ea6db3ddc094536ba0161cca985c1210c36483499286d12616118a9b4c1711c2d4cee1a8933aa6cf44e432285d309d54d962c2822aa5db104c9768472a6c70b4c04e8e22a5bb14ac96e5361818e029a9afcb91177a0f64609535ba6b62a129aec58326ad4d6e55983d915214d6604992f500de11e29abc40d09c611ea2a9c5530b064d32932c3230b9e49929aacf211d5e05a47075353814609228abc4d11799127e24f9156a50b134494243f787ee451a9a8c341088d4cc629583512661425e30f85d5212d4d3e2718644a69b138c323534b9c4a3b1c0b48f38a6930d4c1cb534782a635da190c32124c94d1619185549e5300d401985469e4f361c794836d1e4d4d0e1ab83988e1314ac2e183510e6d19ee33d8708a683161c3005319a6320a6223bc35d08ed4cfe090811b12514c1e0f99087210209c413993070b060d8c1b090b10086009299ec13b1b1d459e3099166a677172c39b5339808601142aa474d83921d32993c52b264d4cde1ae84d708ed43f6010802321f94cd61ec8e2ea6671d0c3b953318b861d22182c023060a4bfa997c571052d4cb62eb835d0b214cae09a875888c31c8423053298da21184985c56d0ec14c260f4930b2612415411353278c1e1d827e3c5d31f8d4c9630d87250e561d8485f856f05354c8e2bd858f04593f1e1a98fc6a64300cc0178224a63f046c0908926a63b00740108128a6370d4c1cc53198be21cda108c0830b4e084298bce611dd604ec6cf53159cd636a40a38f2ca627054c0aa8f2ca62337f474d81831e993f1e1f383ce86b33f1c1ac82a6a61f027470852c1869e1182890d2d30121445e960806b045941e606780949cc715d42c183929c9b398c726814b222d1c3e00e907880a7014c38783dea22f393409f8ed49e47448488b814b029e3582726ce4102723932731cf231cc604cc7764321808a0c84012530d81a210020e7c24b0492175c8c141ab839e07040d5530b84564b8c124530984564b8c90342a98552163c23b53078bfe0a7423c50b1849642c4129530584e24b3484351b98b3608422a7c5c3062646e42a753039f8e0d6484352ff8376151a97ec7430a9d15ce1a785730e6e42fc3938fcaa5f3196c22f52f580d6024a979c6af0d8d4bbe071810aa5db0d8c012441388260d8423952e98b660e6a812c025008a4aba1f8c3f120494b9e96686a0a5bb079c2e292a58c364a92968c59f0a5206cc0f182b90e921a947f445518b92134c04e85510c814b3e0de8f4ea59b006c00f812aa3630d3c24291b0a587185c2e481e705aa1cdc3698727053617cc230524784ae078c92382109b2b020c15c8d94a49f024c036924ea57b44c495cc6ab0ef51d2e38186af0b7e02748ea82410bba070c3a583aea4ef09b415790caa47709b4156923aa05b14ac81650238bfe408a80cc34f2031000619a800085f70ce417d51b9899246e28f8c61723e10bd602282f49ff316647fc4fe5869e3f9210bc335042d1a162688684966f49dc59b4ff589a23fd2146c6110519448e2449122a0ff132c83f51ad899646b262dc57718b546d613791b4a55f173493250d9808243622a1c3610a8506d60ed81b48d47044c351428b89560a2a835c48120d52bbe2658aeea3ff0b0c8ff51c7897a471a3b6c0c30ed949ce1df915ca4e30d1496852338aee4af2913c135255d1dce2e18772813f02c404f515f89ae457a3a2c4d30e891cd630d8734915722c44554315818a0c528e7c0692599129619e84a4a0ab067c82a5053867a414a8dac1e505a20a4a8d9c4c9236544ee08f845e9e671a3c14c468388be113e1fb8640842f0444175842f042d112e2838f32809f112c027844e876f034404a43a1867e0edc195431580d2427c081c5d70149000e21484fb00060016939844c800710a41d08314800300f42178005000600043418102a17741ec25084eea13b032c1df9182a08f175c1e64fed819e10027ddc0c91c5119b633681949ef703441c492229ef315d42c282269eef01e403b85909ea303541fd43738b460d3c24283729e670cdc1b582fba4e20bea78fc56b0e86152a03ac0c900e938be1a5837299f345ec13591ce975b14d429985fb08820cfc193425184a2)))) (q (q (q (ReplayFast.packedGroup 6 0x1fba3b4c7690c59458e8b192ed8e821dca7dec12d0252101c00d92ec9c633f0c71883a31f794e861f383ca88931034224525186ba4e82920c5d306a60f4a8c0c5cd2671447e5a4864f16993f662d28fd89c13382425b84c317e138265ed84b117a1056e920918102b63824928911f09a22fa288fd11f280949467049250a23f0b143b84e09a7d230a488f84ab182a12f47048bc8a7d34fa4255940106ba3f2425f8c12a80312fc2698bbaa7d312ac338c495241e10349f4415ba3024904a01940102b5112602080450891056e0ad84ab097e134c5dd8fef024e0494432840d0ce2384c2215403a48246040ad9403280b134425f8bdaa80749048c0815b1fe24ff626884d31751056e0ad9251a7fa2faa0adc94323d2500460a84bd17923fbc0928127095604647f9847d158610f45d08943110230540c993db0ef21a240ad80f70ce3103431091250ce24942a00c4ab27ff101c907849527d14ff625c84cf182a3fc45e453fb81062e82907c49525c146069208b6723022d94907924116ce3fc42698b30a30349045b3918109a22cfa8c0d3fb223f12648c0911ea7f749045b384bf16a5154616f8550a703163c2be9380a5e73e4c6d881531ce133ee159808319f641da120d0ad25e60902593c26f164d4cbe1368450a0ef0acc83b5021a65e408282fc34f20bd08f62e2823ca7f3169415f862ca7ef137432251c9859e47228adc351228e456c1d853f5828e36928efc0a51c52477a9f9c1631c4d4e862e983d2a42b130c1ff93a1242a0a6c3c093f18ad61902960c76f0e424b02950d2a105310ca619f8328a7df101c23d53ed8c16134432050698c1e41a29a0c621268211ea9f5c6090c814dfe308937ea7cf3fac9ca4f7d8992117a1bdc1e71ef90dd61bd856306e94f9608c907aa1ef03540cc423d859a43ec0e490f704794eb613691fb056218149d641f784e207dc843504ba09647ba9f0ce171e4a05a475a53d5837e4f529efc7210efa117c22e85690bd61902834c5c320d14f6e24885a322f54ec60358024a6770b2431a53258b8614ac334906d0ee5439e87590e69bf737ec0c08e989b6f186c6db52fd824247d42f9845c88c70ffc09084629b6f132409083511b6e1b4c393924da41a17cc231510b82420d4480d868d20fa3f9c23185f3221545fe1ab8497072542e686a924ca11b163c1c95019a43e27fa808c5b307253df616982969ed73df470e82351ed507fe2b881fe9fb7033c9114fd983c63f6a6dbc1e726752d8e992846296c3122415b902096bf1c0c8d94b518c1a19025a3c2b705a242e259ed2fd086d2cbe30b826f2022419a593c1011fb12b4e2629150932716fc04e919d07b64ec2476c35d08f520467e8851b06b1113e261844f0ea107fe0ff837888e701c48bf4325864a2d442398810902701c4094447390262d1c24e88ed080e0c945a8915320c62c9c2bd85b1091a11e42398b5f13264bd41ee864f01062d8c8468db694f70ef42c84a0f85f2106a409c81316c60c949ef8b5090270c945a88813164e2d7c1ee8599203a283c2df8a7b064a2d444098b2708fe12cc7fd88ed1326020c0f1901894f719445b04813864a2d448a98811a7ca2d82192cad316c220445698b6114f618144768813064a137426c84df167a2d1c5978489228e196c3bc862d0b2e2d7a409cad316c20af453d4811a7c22d8a192c81110264f6c29183250a414f6e9ed8b63092a2d1c9f384c509922cf41e88b2ea7cf12545a384a1164e0d3c5698b610b4623b408e847d08be196c3bc917b14f54f6e56993da96b3121c9f34ad3a0c216c44c984a322d22d647fe82ab15a629ea9f4d02f08394f9e2d380831fc94f963288b5ea7c712248a3514b880e452a9f0c64b16bd4f7e3278b5e95a7181c569826b21f14f761a3855ca7b72d7c3258b60a6af0d5c9ab515f881a457a9ecc703076131d60ed8c7481df03bc08253d7843a3fb29eac1b31ebd48661a785a701060ddc19b9218a7a709cc84353d1803203f28b7c61922ea0ffc8b753cf857243e2001c33500054e0e8f782bb03664e0c3ba500f83e6403a8a3c3ff0982451a343c33906760dca0aec34f023e123434386f10df61c84345845f0a0a0572343c34f023e1234343845f0e561a2c85f815d0e62145c2b293c28d0f047c24685050a0205749e186870aca402c39853cd8da61b5437b865b0d124f2e246811f069e4f0c22f850302b94f2608f927d890612bc93e5219890e48629e3c2f901ee10829e2c34f0e6d4cc630c9330a627051c98943058b560c12982c1f726094cb6310932c801f005c0074d2589b634929cac60b272914f62d0853c9e6300fc79841a3834606f267cc60519f119c60228670a7870d3c23f8376a1f3168429e81b321f142e685c91ae94a728dc5298313145d4f0615782b312e1446688c8f4d1cb205546c8537f84de4dfc87d53bf8bba084291bc1e7246d4ef60c9811b097a1cd4367901aa77712f480d53b98b523ca24d6c08313594ede32f8fe8a76b0f5c71750cb84de0b3c86553b3859a27c29d8c3af21821ac232ec65d0481426e167909aa1f709bc87d53af83ce0a4a187c2ef061d48567f3907d242926862cc89a08e5b0f6c5cf46e78dce1cb2228c11f08a1485690a8462a75b4e0c36853ab8c3607942cd8736a7530f6c1ee8b6e87ef4e5c26383f6a74f04045e953a5a74a) (ReplayFast.packedGroup 6 0x11f434b48c9913214c44908537119206fc0d98cdc845b08b434bc5fb083508b61168d3709fa34ca116cd370d2e34cc5eb80df18ee17ec2fe822d268234345d68c649a1b00fc66f4bd7884a10a41948d2e975b34dc299853517ae2eb45d3832d075234ba5ebc0971a6e037c63b80310afe161c1e9833f06524a4c86c8171198908b634b8d370bf608b45d68441063e500a116cd3308fa0ca46978429122a34345ee84a9071244cc4d7929b0a622f5c2ce86030b1215dc11682ab1a2218b2899c53117ae167430193f91a231ddc86a853a9a1b24547fd84a7076e343462243298a6614d41944d0d935e020c5bc46979a6e037c63b857f0b0e17ec29985350d2e33148478199018e31941e7817d03060c9c6528c8b01ca1104085407b80620104071807b0f1f031c0cc46b7819a066234ec1171a651a5e69b866502ce329233cc6990e361152332c0df18ee00c40b681711916319402092be848714dc29a802f2761074e12181d281bf1a5c86e8665276633f433c8cc501be02fc34e857f0b1214cc1a38d1100be071c89987a30f2a33b40e4878e8d3b03440658c4518ca502c03180848cf3199406a8d23033215fc28e929e81bf037c3328147029631147bd8d3481bf037c662869721ba329433c8c4502761a741738cfc8d3b02eca0592ac81bf329433c8c450d2e4374089922701be502c35b8d0c8cf3329434e94052826037e06f86970cf204f407c827b2536337235bc2e119f91a766628ca50d3a058c632469d998a3294332929902ce34da332c6970d3a00a46989295038e33b49c193b319fa506c66281131a46077401d86650d6e08cc12e541ba76633f40e38ced1a4608cc2bf8589049634c42fe857705c6343415086330bba295c50882b71175504e1718d0ca81714c429b81fd040606fc66e53b3a8164ecaa07c51b234d502ea058c6502de348aa05c6970cf200fc94d8cdd05ce3314089940b005e01a483a80db011e343413d814901f1502e0e38ced0d2e1a7494d8cdd188a502c1708d0ca81708240da53839a6214c429b80c3016e02f467e8c65188a023c10d93831a1a33740fe81b48d2f071c34b5295a52a34c234bc6971a454a5619d8d328d2f1a5c35a82df00551ad62bf91388d2f33b435a869719fa07749ee8d3104bb030c2ee825c8d2f1a5c17382e1198a3434089814927ba34c40609294a34f34dc691857f234d501608a8d32a7670b9c662529583224a540ca421f843e473a9c1c06924d9023e034808ea53f34dc8d3c6470c7e00aa878c0b3017e3172688c05b280533ae675816102c6314a67bc03f0086094a677c651161533ae63e817518b1337e01885370a6a01c4072802499ab165c2ce8c1e99a704842598481234d31d60f29386984f402c81f4c2598362b1454082b711a5306e60d82bd055e2da260dc945056223ca52ac57f0b120b8412548838a2a34ca0e3c5330a6e075201ec42f0ccd00ae0158533038e14c42ae8347283a0b8c293805b251a502437785fb007a316c20f828381fa128494f403d838e4a34a0486ef0bf616242fe8283059600f48434283a83a15dc83041c780564a6c29885330aba0d1c94694090dde16242bb8633044e071c1418cf71a2a335c2ee8c1f280a2b0a141c531281e43c46708cd50bba30a20e3c5fb0b1217f4153803da05e107a015d28d28121bbc94d802b0a6214cc2ae8341068e0cbca0e84f50a6e07542c485fd0aee0b9c17082a10c66220c0e38cf319e233bc6698ceb196e33a401e81170182503c12f8283162a295452d82cd16d12c569d98a8094ab0ac415e8b5d036243b2141cb1b14de0ac456c41c78aee18cc2fe8589054214c4299803b038e2c3c58a8b1b14de2b642ca860304da0ac466b8d1103b6502a0e3c5770c6614c42998a551836308455c81c70b2e18141414a558aee18cc52a86070c062b1252ac5950a4e11f42bb863314aa071c1414a558bfa16241508533184e2afc192826b27060ac44ec8d0704be0b3452a42838076149c23e85770c6617f42c482a109ea16e40e48611184a0a0c2a58d391a76337c6638d110e7e045c060941b0cb243b48bd8c74984b14c452d8ac516d2097ca094283839217f42c482a1050643c412f8a15056227c2141c03b1a0e0a0ca0548838aee18cc2988533184a220c60f8b19158647146148b670c0e0ac42ce8ce91a22071ca05541d8afe507c2c485330a6e0754125941d161614c460585fd0aee0b8412f8ab70c660a844e6826b0c0e305c87890f8a7bb14c429993dca83b14cc298941ca83f14cc29b81d50a624a6ca0f941da7ba5072a0fc5fd0a6214cc6088c0b14962c2c55b81c919d6334c16681b316ae475c4e6541da53616242fe85310aee1e4c17182e70c660a84113941d281e33842888ce2a83b346c2888d14a6d714f49b5923aa5b34b648154c3999c230e41b68cdca81f43c4a078ac4a1e343c4a0dc2bb056a2a02a0ccc411a1a0db468a5417846a06327bec3511ef95056307916ea827503c4ef82ad19ad5046071806920e9503e61081b313bd503623e8a0ea817345468d861509ea149c65e847d0182045c31686670eea109c99354098a6214cca03c05d0ab950160d989dc8d7b09b430381e5036644c435e827ca57f03ac95f54038a6214cc2ae537383c64dca7dfd4030a2e14547df54039e9214447a25401869e4b429f4c7a90572)) (q (ReplayFast.packedGroup 6 0x1084617851b03a63e5475f81771ded30be018802f185e440c7278031005e4caa3dac2bf0f691e762108c6d0f3a31743d4864b0f4931b6210864f0f4921a643288690c9e21f2432c64d0c962192633d3b910e11ed6155825921b61ed262ec4a30d9920f6019803510e2151c2d687c483a718e40e984d110792cbe3068b2e98b3101c24a847898a7020c0f28ffe9893101c01880351891312e29490e0901306cc6ca4421a03a00d40189125109a1084366847d092a128425187ad10b620ac44385a315a6196c3bc917b0fe1108601a8031224a407421084ed10da01643d681990326312a210d01d10da002c01a8031224a042c4268059005e101c21087ad0332064c62584691f3604044044c4d840e3d5a625d01d006a00c4892884d10da002c085867d1011312624e8420988f164c2ce85971e5221c2618ce551b1a04ec76e4c2f806200bc8844c2da16a15c497e4baf8b4646c25d6c17d02ea3a72507cdff02f2374234fc1f30016002409590868d373b648398e928cfb12e492c444ba4fe11721dbce57267a3b7a19ecd5f1c9e04d4721432d8b4a31d2194c407083d0c3e2d58f288523020c3d6425984be4c82116d1251099086e24a86cc83a7132c262884c83970b240f485b1256106de021803f0b1e160c12941b589a2134c41740e38996134c41840bf867a0c3a057c23504b1023e32788ee809318440db4047817e011c63e80af033202fc0238c7d01c601ec17c857f0b0e15dc0da8c8f016e314c97183930a36325c323802b0c7e3222023c0470b1215dc02482e305ce4a6c11340498092038c03d82f90bf60edc1c4841a8093011c071804903960b9c9558c5d016e33fa024d29b008e038c057858900320b8c173877e808f038c05f80af0bf616242fe80471932012466480b70186316465c803f03a6072c0478cb701ea32f41538ccb20920d046608cc7088a0a44142842f15950126023804901c600640e68696809302fc11680e2808f02fc02393dd1991011e07180bf008e01242988537016e030c62c8cb90396343410d8bac845b072c11642fb941e01ea116cceb1931072e01785370a6a08b2071d3dd01c602ec05e80bf19920b9c67f41b580f60be42fd851f0835038e0718c470396312405b8c2d036a0bec03d82f9189e30bc2fd81791862343420f42fb817e30d410ac07b05f217ec28d841a83970ca419f9292836b038c62385330a6a06d462782150652072c196421581c6311c0da8c4f017e30d42998535211e0c9c94981cb878a312405b8c2c836b038c62380bf186a17ec25584430bfa17dc299908f05e9038e07180f8833b10bc17d40f9a57601ea071cc2f01c601ec1758c2f27ba312405b8c2d1a1a30c407c8179189d03e605f8c35008e02bc03d92cb189a112c62540e3885e312a05fc0bf27ba4a9a05fc0bf01824f745d7808f007e074c68a8cf101c603e465481651a4d03e629b8531043633849408c79036a07f47f640e381824f7429b80bf0a62086c6708baf03a633c40ce803f005e01a483a80db011e011c34d869f0cfa038c64781cb1a4d038e68a802f042a038c6368c7904f603e20e5c049015e0a140e54c3d8c1a09bc90a40bf817e03048788c3d19fe01a463381cd1a01319e23e869780f60be434b40e38082038a39cc6070e71319619d83df219e113261ec0bf017230f2622c117021e32425d7c0c118cd2eb66608cb503a632dc0ce80db00d2031463885fb0b1217f463e80f5050a4f5c0e58cbd054219dc34d827b036a03e41598a5c91070b0c8d4469d8c962c2233ac1dd040e08d492446678a3a43da332c4dd03310e9e15a862c80f70e9c03d43a987522ebc2448bbc8753123c2418bb4874f14c429983450ab90c6e82790e8813f027c6a183a31a79090e9418243085210ac64642439a7610c46484215808203ac12141c58a36107206fc0d507f1027e1d383a91a7101ee34b807b013e503c662409f8a6214cc04f832f0ab9027e10a8ca500f6027c69885190cca34da04fc215194a1a741ea80df18ee343463280b31a66064403d8525013e220c645409f81be31dc6868c65006e01ec27a85330a6e01048459281084a10fc6228bad1a5e009c38b83a30cce1bac33a831b013e08c40e281d919d9085634e807b234e14646988d330676030466f821500f5337e03d84f501be31dc018871b0d32065409a8c451106058c6458c65008250425d6c07b09ea013a35ac041008a1112116c03f240901ee06f8c77175a331411686b50d2e11a46528199019a031c03d8c6502ea322a5d6c22d0d6a1a5c2348ca502ca348a441c0df18ee05840b48ca51a1a319235ac6b51105038e0719074919341ac4648483090e2e42464d06b126211fc48048839106037c63b85fb0a6214cc6998e130aba322c1a383411a6234bc2228511085e2452441cd33251a220c11680df18ee14c4299855d068e0d0469885111192319466f8ca5023e384c69785fb0b1217f46458445085e421c59c48c98afe161c2fd8097079a45042744883910615fc89c88c900564ca45f948c98afe44e4015864d0c9e3002441c8831ff62322441cbad1a6a33f44418cc51a6644cc06a85111a6144ce965822c9a230e241db4cfd9ff62eb469a89bb19fa311404184a7170533f67fd8bad1a6a129c1db90791a6233f42ee8bf099bb249c24588f897af12342478b86975b) (ReplayFast.packedGroup 6 0x15e402a801500ae152c419869f10d64cec8b4866d0f8206fc3f4886103663d8a34fc64b10cd19b602a8045002a00fc02b933b22d21f040df87e910c206cc7b083a31c05152e01f80410a963f0c28b93108af321bc42e883b095e12342a5c50f0a1a3d1a246c045007e38c21e3c07b18860db46934075a1560f1c03a43b1813a16fc1d883af0ae217748ea43718012404a1b4c62f0e090d9e035846902550c3e2a587410755017e004805e85933eac71283a31f610a4611b82351ee1096670a8e0b04663892116c22d182e12344a2422d89161244499420f84be481c12490551ef1072e2cd81e304ae083a02dc1350cda489a02cc3dd07b22cb201ac0090082017a019cfb11b620db47d34031a45e41e4174402f83c60acc108865f21f5002e302800a801b437c8fd400b85624e2a004c009218e002c0048259001a00d42bc92fe8017016c2ae40098592002c443888106ce002c017883900121dbc390800b006200d4366847d092a216c8a3822c8013002c440800900b20b2400588870b2e45ec3d6402f80120b240059065110e00bc3e4803323de016623e86cc8067002c83280091102072c3ef802f0f92095c02c881903ce0b2444382b100661ddc3549131237221dc1058290805f002c83282c9110e22041b3906500161eb40e587df00b220640f382c9110e0024158802f10560c3c3b7872120163f2c7f8885a861f0b24005888727b61eb2017c02f006a0f9c1a987b480b3002c83288810592221c187805906cf1944436430f8016072c3ef825504ae0c3c3e440598592002c832888703961f7c0048059005e00d402d836710560f9c1a987b3072a0e5c3e4847d0b560aec0f191ef257a1ca21b3c00b20ca220400483670592002c44381cb0fbe0b0c3e487ad0f3a4f6a1b3c00b20ca0b2444388810b2e18540e587df0b7e0024017803506ce0c3c3e482bb03c633d47ba8d9d06d20dc43a4876f23dd0d9e0e5805906ce099a187c02f00661a7a054c16f03023a3a004c00b0fe2431c0e587cd00161fc416487ef0fd619443f3914d0fca027400480590152016c2ae8259061e099c3d887e307ea0f647084737a47606cc6134291852220aa352c147026635e2335c1e70479165630391f285930b249dc805b0ae7431c2ae42c980161fc40058c4910b6454c4158c5d10da00d40189125109a45d439386a9277221dc0e587df1ff61eb43e481e303660ae47f4421b8c3215ca005c2c90436002c43e42c980160b247fd87c485e70acc0d993b724750b269dc82f3059221c2179d15310490b263d282c90fd6454c62481e30b92185c0d992d105723fa41a786a50cd6402c16a87568593072c3eb400b8436072c327800b0fb631743e9400b8592086c00580590396099c179881706cf00c401a841f0bfe475a179c21b00b2072c005826704b221d4294859505e6209c3f787b710d216ec3d481e70a52086c30b82af0eb50bce02c81cb04ce1edc434821b005e00cc01a87b30b66205c179932307360e5c23e849707ce1ea442b8837023e0d4496142f3806200bc17287a909423c8a005c21b10d216ec30b802f006600d41b38827061e21d4294859505e60aac00587c70f6e1ecc2d987ef102e08a43ab81e70b1e4e043698397092e1cdc1f3885706a220da005c21b10d20d9c413825700150bce0178033044a1f1c12b87ef27d20bca005c00b092e1b32005c21b0f52215c00582df023a3baa005c00b001204aa3ddce611b3e051c790436784361fbc2cc88690b76185c3d483670f8e09643db932110ea0aac1618529102e079c3adc7570ae61b4c42b873706963fc441b436784361ea43f785990b76185c017803504ae4fa49ae80830d5630ec6d092470eb60d9c2ef42c98592072c02c8ffb04cd0b2632787bb0592193c62e87be8f774ee402c802f006600d402d825718ba217c3f381b31b263d4c8a983fb10420db47aa47b18fd6095c3d842c985924c823dbc21b05b6201a3dac5b3072d086e325821a8f6700bc01981ed05863d3a3ced2b926b91a7e16182248437189401880350f3a1fac30288691002107c366826b04361e941fe847d10a61a7c9ed479d8c4a209443484a10d991a7e30686170eea48248f684c70986072c0068835108a499443d445184d6312a210c1290e3d09660198035216d074e8f78c7b1fc5072e21081d310ca074c21081cb0fce193c3f541cb83a610840e58c4910d1072e0e581d3084221a42108035006244940e9879d005e00cc8a982590a52181c0d984510fee1fd43fd87f90c1636548b782c504da1fca228c1d3084200d4018912508a21a7c1ff88530c9e214234fc8450c9e2102335c02f0066207c40682c51b29114613584210c1a074c12c85a10366181c29486170cd640fa12cd3b90842217c3278c668397074c0e580350062449421087c70f7e1ecc3dd93b922a6312430687c30f6e1ef43d885290c0e09ac8b741cb8842072c43441d38f3a00d4018912508421b3420f8c5d0436128423e83fd0bfe074c40388490fde215c413826b069e130c22d872b217e1a7c3e382590586205c16884508d3f10848da869f102d074e01a8031083e17fc10d869f0f3a1b3423e80350062107c1fe883d04363174005800902621ed416581d2907b1084325861703fa20f440087eb188e14a43068cf883a700d4018821b0d9a1e7400591250216))) (q (q (ReplayFast.packedGroup 6 0x312a430c5c10b76462241bcb1505a20b6c4f14051a5a601421f1c5dd01860f8a401d09301fe0a223adc48322751b2629583131ff11ab62bd858307024b4c97d4631853612c4401437b8b6e17542e98abb13d62a4c3188aa706f62ac432884bd013a2af48b28ffb151225ac4669007216644a2318c5d315260d4455d85b706f62ac43288abd1ff625ac46693c9023e1c9c39590bf0eb50dee55d914d152617544f582d30c621b248ce896b1ff62af4466837b0da61c0c35646c9a29a2a4c2ea89eb0c621ac486086ada3664954553463185a6079c2ee83d923aa2a2435684391fce2af41bd88cc8b63183441b429b896213d431c86d50d921e1c432864f0c9a1b2c43086410ad616dc2e485b114ae0a6c5b281f315822c5c135828703861554129824b01921f9a14dcb17053625022d8c5950c9e18d431885b122d21cec16288810f0e12c443085950c9e18d415586310b6219042b586d508ae21dc14b848310e12186306864f03c10a6e137811f05351afe08f88608b5f047c83b459590da454c43a84f509621e1c432864f0c7221b43658ffb0e76165416285571101165643a864f10da3fec39d90170b2a400444045958bfe09a443684f509621e1c432864f0c721b2c29984570c6615d499c857d202e15642d78ffb0d921afc443886b0b2a29ac30686410b9221f44f6486b961a21ac3068287100243fa443c4f509621e1c432864f0c721b2c36489d112da267c4c185290c0e1834143939722de070c4d49345136921ae526886b1619220653e89950a7a2d6a2d7c86d09621e1c22b88750b5d21f680b861d0c021d9c010802304ea1c3c152487b9b6608247af45af855618cc2d7864f202e3fec43d888110fa22ac15c89ec9103255c43ec5c9202a078243dc2ab10f626544b6828b25ce06fc7af91a904e603f413d8e7290f70aac43d8a7d1516233c1458083249e36ca43dc2ab057223bc49a828b25ce4f5243ac64f10da21d47fd93a490eb12c4327847d10da3fec36a845710e921de36a8457055621d6430811f10e34e7491d88ce90c31e1c36a82950be62182436c86d0c9e193458b486d90da11f425887870c9e1b2430b860d0c824e5c32685690b6e21c41ff874f0e4a155c60e8451158121c6326860d178e2fa419185570ab20e749c28ac090db12c43c3864f10ca13d431c86ca90d717245a84869858a29f2432c5c127d5218622582970bda4fc242fd175023e3cca42dcffb137207948a9906120c62e045ef8bd50b4e020c08f93cd0531215e2d386a90dee020c80648538c324f12428c0fd003e06ea426c7ef05ed21260138029254121160dc848d083521061a1883d81a20fd241cc06b02510d6e139835a86bf1344080835f105520de14480ff080a40b241ac55b225601143f387fb238520ae2689014904f1fec412c3f10a4d0dee15b837a904717cc14c4821a3ce042a40fc8c90f622fca004c009260520660048fbc90230024408432180120c821acc00906b1205e004930687e300241f8481580124092406c00921b1201e00492c488cb002423248058012201231dc0090c75103e004840e900300248bb47fb801247023fcc00918b5099600482648fef002486447f580123f3220ac00908291fce00490228fe300247e8435b80120d6a1aac00906a91fbe00490888fd7002483a47e9801241023f3c009206d009600480248fcb188c310812c807b044401e47e38b92113a3f0c895113e464c44c47df845607bc0f681288fb7180c88d475f8a52181c135875e8faf11a438747d3857a412a3e6c2cf164d1f2608f8b608f8f12f44c947498b7e1d223e2c2d9237d016e05c805a85e70794179400b84da002a3e1c4c122b51f0630a8fd88f7f182c90a467189aa19c23dec2d322151ede27a90e683ff15940ff444f8c16113a3dac607279d07c630981f08e73168439c47b38c46403a35ec2ad0d790e9e2d283a68f63120c5eb47ad898a46da3d4c48724311e96166937e8133032c04c479d89ca4942224c4e308911d96169930a8eb7186c98c47498b36491a3a0c61519f107c61ff8e1a835707c40d547298c0e43e238fc2df271d000608880008d9b166499a469f857e0aec4694637856e432a246c009061a102c844835501160e6a071c03f008a038c1e584ab058e123424f84ed06ba0f3482385cf0d3e219c3ec86cb05be1d943c08fe70c9a21fc31b82ab0f4e0dec162881486f7046c1bd469f81c6123424f8045007e0f2c27682c70d3e418c35ac64b10d51a7e327848c8a97058c6ee449f880a1ad2246c88510de108401f804501c60b1c31844218ca22222163c5750af60f32071c05500860044210886f1076038c41683d7058e222444286310aea15f42d8848d2162099a246c043007e15d42be85b1049a1f2c3f08257261d0b1e210886f0ca22212071c421107621bc25e80e306ae1c7c16388890a961234278846f0d690b1e02a8013002216bc24f82c72685152e437848f0f5d10862a5864d0c9e038c43f8013002218c431a857b058a1082331c16f03023a5a057c1dd0cc602ba163d3d7206204a4163902a8a97038c419854b09e2103435a454b89a60154246869f0332152a34fc4d3007e1a7c716843d10460dbc6a38d568d3f011402081690cdb3b2c1d18ece8af305bc0b58dde8a97011401f8f471bfe0e8c7a040e380aa0664277857901c6) (ReplayFast.packedGroup 6 0xb7416f89e090fb252c16d897290db21f4440482d905a2d5c58582cd149520b64168a0b05b62b3a416c2d505a227ea401c2d305be2b623e3ca1505ba27ca3bec77d059e0b7450a477d93c2252415689f28e9b0b4c16c86b183c22b643278ace897712ec1a4c23d05a20d2225dc23d09760b6c1a4c34915c912ee25d8a230c9e287225dc2530efa2ca2143cffb050e262425d82dd06010a1e7fd897505a20b344a6423d847a1e041438ffb1fce48ec93b889289773fec4ba42879ff60a1c4ce89d1133d0a1e11e86b109760a1c5c689cf06490a1e11e84bb0f0a435429e828706020b1480b864f17150a1e11e878509761abc5918ac70e9a193c143477d8c9e2c8a25dcb29058a405c25d8b948d6308f43c290d50aae1ac429e8b948d631ac45c589cf16491ac611e84bb8efa1f1a1a4c64f15c10a1e1808b2b203a280a11ec99b06920c0411e8287218e2caa143c5572476402c3e390c7172d08f61a4823d097609b414344bb860241945954287869208f4143906517390a1e1a4823d050e41945d0428793360d2411e90650b362ba491d86d121c6402c1568f3f172e405c2ad882d0c220b8402f87a5050e289c0e193528693266c25d923b0da61b4480590e30d622e3c2cd85bb10da2e34295886527560d24255826d1f9212ac3048b8309862de44018ae090db3cfc2ab8b8a8d6348ec80586390d62193c5c284b110ca3f7c2ab8b950f8f168479f46b18c9e48ec80590630b2616a479f8b94897712ec358886d11591ac625d86b10c1a1f1a456c64f16511f1e3278ae48d6312ec3278b2904a6193c5c28a230962449a25dc99b1ff62c8c1629017171606cc800827111f606fc15c8f58847b266c11e8b6d09761d1457044bb971e0c045c98b23203a079491d8a1d0da6095c35791d4847b266c35882ad03ca48ec80584bb16e6166c3e38b77203a285c79f825716de155c5b8823d15b51f1e3278b728977266c35884bb0f8e2e8480e8a2311fe4ef457247c7a4761b5432d900b0b3625a479f87c7172e45a448193c9093a2e223e3d23b07b616f436a865b203a1f1c456934f2792286a4b4c59b24761b4c805896917024ccc5ce8f3f0aae2e5a4b4c3db0b7a48ec3698743203a1f1c50c8773218e28823e3c59b24761b4c39782570bbd1ac64e984bb06022ca4595901d14061ac458f8969158e078c2de87c7013a0c441898241064a070c8cf46b1a03a280c59483db233a1f1c3588311218246cc94e8b208977171c25d864f0c82183457249d396e6273c58e499b9ff626744cf899b13a326244e7c64f0601266e7fd826d13360abc449494d934640744a6499b9ff6267c4e7899b13a2193c4d149d19ff640744a693af0daa1a4c449811b03264eea4e7c64f20ca268a4c9c65b0d12264a4e2c4bf25090c6e875831a937b047c31849b5936a145428b8fae936b3cdc2888f3493633dbc28a8f1c935300840118274934b12c426389a4934f26fc4a887a512f51ede74581691be10c6e18d87b717e9264e04185a7279526460f285a7043525fe1a7845b07fe262c59d8a7511ca4b445034969958e09ac538495594ee09ac566489d95b209ac540489584d625ca444c973217a252a443c2df13c522064c382cd12b121f616a82d112911a9e29e86a71fd1208e2be90808e733f9c83e811f0eb611742b888228cd30be41fe841a88db11b4095454fa7ea399a21ac97f086a27544e885bb0c9e192c4e289d305ba153c26584d309a226f44d3915f1361153e44e843513aa25fc30686410f023f9c84c899124ee25a221ac435203a255221ac73912fe0b643228611039221f44d88101086a269c27289bd0cd226440f3826f0ed6434c8e444358b8a02742a78313086921f64bf864507a2138c4d389bd013a21f40e485c505b2079c13791370ed510d621a89bd09b2271243ec66913211ce686389ce8cd318e418089d30cd2271432284d9137a18e418089d30cd2271486389cf27ee26c4307914d134e153c0e4897e8cd319444e842fb85f61802109cc0b06023fec5ab89cd03ca09b415685a1036614f439c87330e7a402c3558299042604ec499447f86022d5c156826d03ca16e4295859b08fe24cc374821b17ea12748b4853d181511fe30d86d10cd20a641a4834f02322fd4203849d08f10c0684c82c524260c0423f9159151d11fe909830110da0b1480b8ffb12e22adc56183dd155a11fc55c859f069e12cc469811d0106417422f4301858a405c18048779f3a39dc13d8f628df739440a68d6086031bec9098ffb058a0c044c381b322b22ba493481bf11c2493c6ca4301858a18cc2be8ffb10da484c13583010542420412989590bfe00ac30e870f05b242f44ec85590ecd0c0616286330afa49a4150886d04a6074413985ff0c6a0c0400e9221068a4aa2180cffb058a49a40df86fb0366484c18080410f5e0ae474f4301858a18cc2be82a104e617fc934857522b2009407e830124420e7605f839c84a70b14319857d054209cc840926904a50c06180841e84a718cc2be8575221a04ac038824f04a62004438c55903a91bee162915924262e5c60f8ffb13aa21b45fd86330b2600ac7fe8c0b12720f7404193c30de21bec39086ab22ea4d745f18a4f080a0a94817841f068a21f2436c2c523990bf619c82fc84f30b340054261814609849c9427784ee09e4736486b84da)) (q (ReplayFast.packedGroup 6 0x223443a84b10cb61d6a180cffb06d225b41808ffd0c9e259a1b4c369155218cc2ba8ffd0d062a921b4c3d3004218cc2c985750c6a11f480b8ffb1ffa17943da83690e9216bc89c88d28b5f0f741a7808306ee1bc480585af22722a023a4c34f0c322abc55b88cb14f214a480e808305661d244f443698b76193c55788cb06d229e23daca7d119e2acc9d28c528bcb0824411863287a7082401091590bca3ff411e8a8507a62a2c3da89cf14e11ed6462811f05663bc2399c2b90366396c7719263026648bc78a45e5804245642f28a828d07193c89c8aac8c63193c55645e59ffa08f22dfc64f1c1116e666d8130841318d48ac8119004211f410484ab1ffa16e42f2823d069e117c32d86310b2a16fa318c209095616e431a847d023200847fe91590bca08f41a7845f0cb61e1c80b8ffb03824bd434185bf0c6216ec3204683939224bc8f18d948c6317b430688db16061ed44be45e58b723ff410484ab0c6a40bc08c80210c66164c23e901722b216fc2f28a851566299c1a785bb0c1a1a0a2f2d3df0e660a6c318865b07fa179422f841f069e0be429d8a868b7f0c0409645b99ffa16fc2dc8aa48b7f3ff480b8ffb0382456497a8021047a16e44dd8bef1012247a2dcc2090c6a3f4c4e7828a87a700848ac8ffb047a257a129c5bf0b7a16e451542098c6615f42bd857504120f4c4f98252918326ec32789c08e9b259c318896486430324174431f86460c7c2ae4253a02e3fec0e0902f22b24bd4010825304a90c6e0a9814d1cb109567398f951b66054c4604253a2b2405c8178209142e0f5412a86330aea191c0108ffb0636274c4d183211436094c3a649a393a23824327899d098626ba18dc63522b20084319859308fa405c7fd8301093222944e689711346270c997834f095a1b4c4dc86f7247a449212ac63304120f4c2ba90171ff60704817915925ea00842be857b063627cc12a8a1714370ba49308198942f18cc2bd8575202e45641e483cf017e01c420f85ff20024b524f9c12d07d60f3c03882a113d709cc09543eb87da0fac02f43d38af615d401f804507a5274e25b89d1a24a02fc89544b793a212c425b8a9a93a32a942618a9c8d7b2adc55684ad1545095631985750c8e15ec2bb901722b2187412a89d1007e032402f80ef26a225a443d8301156e2d5c35e8c0a90f7132c8ab431b90f63e52104cffd063508067ad89d3040208246d149d3989a365a460ce731f2a3d7c43d89d2805f29046018b8913862c0412b802e8f97132c26989068df7130c26389048a9f153c6c48f2502a639422a7c54f02921bea18dc6330aea191c80b8ffb038218d481780210aee456430e87cb01de0c6a3e5c3f31f661f2c1f988c0933b26ec5f7936b168923067398f951ebe3ecc13d935a90ef145c28a8fc0900f0f741eb890c8f9714447da47318b82264232fc92f11f60f64484415d97f600c63278bf8804318d47fe849d004200c40ae864f14ce0b4416d8a7904a627a20aeca6b13d60b6c12989ec8063008431e8635093a3ff480b8ffb02ba00c4168865f0c9e2bf44c18b0d06d2237232fcaf911b62c0c4be83698a522642018c15d004218d424e8ffd133a45647fd8031202e0da412988770c9e2d3c4748809131d0da631e83690c9e1cc432f88dc8e631cc4526880912ad1cc630b82db15fa260ca008b0c86d30da43988d9503662c0c16d8a428e63236c32fc2db11550da64be82db12a505760108635093a3ff48ac84ba804318d424e8ffd0042095431985752272405c8ac8ffb060227cc0ae828716562e245748b971206047c46081e52262197c398415d9ff645643198575227200847fe8635093a0c044f98255133a00c480b815d133227344c487cb05ce201c1b44a0d8c2645ba0aec15d11e61af449c415d8572365404181b318162d745fd815d161d27ce55b8a8f11a62a04556897114de4f04041815c93d729f41688a6a90ef21dc5ad49d59b5639b40a38f2e929b0b5c4a646b185ba1ac24e9c27b111926269e088a491830ab415988d305a2230243bc8ef132a29f44048b28906f256c16d89468faf283416d8ad08ee320dc52e474d80ba099a010c63505d20084930851f033112665408b5d133222743da88f286371274849831a8043274c817802105d226743198575227215f42bb86350c3a03bc3a68301054209cc3eb84990a3604ac03892750ee222023ebc6330afa15d489c899d05d200844e9874d05420c042bb861d01de40bc0cc80c724ea22043eb87718ee2262431f88770bba3dfc13d8e648faf423c2ff86330aee405c31a861d0fae1d9a3b8c63f1c060604752474d825a1dc43a649d380420ba43198575227215f48408ffd0e99267e416864f14220b6c56a405980b245245a9405980b22c8c1ed8b1c8efb193c4c7474d8332031c93a874d0f8d00867fe8635093a0082190d26107f5008617486330aee15d480b86350c3a1df4202919b083e0d149548f310aba0074010802324ea0c823bed15905d226747fd86330aea15ec3be899f0f1e27461e783d324c24dba4cfc575227213b23bec2e9006215d489c831b09d2066414780c705a649d4436877d1eb5267680b8ffb03812646159899093372b2c5648acf22c62b1a4c4c1e105ba0b3c4bac30116cd25364a68b0a92d312fc25c84b317a925361678b56915b15f42ba8cf69103) (q (ReplayFast.packedGroup 6 0x47b439280590ace08344e04567a2de4e6c44b405991364e6c4dd4049880e0ff401083e10b52454c0d482c505563fec02c84350a520e9410486070436167c024856712fa271c4a986ab21790126192894b131a25cc30c80488acf269c1a78567111e25244c0811f25b9159e50689b30f4a253a1d2c94712d6256c3d2895c843709b444a4059880e0ff401083e10b52454c0d482c505560e9431c91390c8a16dc2e984ab0ace086c02c826d04d6266c1924059847a16e41378058847b297c1378a70843706a401082c5055608f42ca85290b42086c52f8a7115121e944f2421b8b7201640f285a713ce086c453405980b2230c5ac8a768b732984534916314c5169e3d282cd15764e3446645958b2a2a1a11ec1a900420b1415587290b2a08f45928ae3059a287a2cac5a70b2a2ec45e7916317ed169e60c8bc122c62f822cad1710e4e1cbc2d393a916b2177c12b88b68acf159c2ca82f30e5116565428aa50e922aca2b3cb03180e290c3d28b4e85e709b417943a59ff6454c010855d00ba02541a381a907c218742fd919b084611f420585ff1042101c17185a9058a12ec1d285ed0b2a20b410985670529084e1098ab68b2b3fec01082c503520f842d482e30816101c30e85fb0bfe20848cd855d068e454c02e809509760e942f684230c5e0aac2dc8733064a255424c85c1011e267c2ca47338bda0aac136826f0bca2784537900314c90e961d286890e650e9639c83a5010636d428b8d8c874b0aac1d24739905a1ce40418dae874b179439483a512691ce615585e50e5224aa399c12d09da1ccc41686a71dfd16a6251924487c3454c01082c50c3a16a492183e0897706bc39c873d144e12ec4f2473d859a0b54574473980420b145018021058a0aac7fd87710d7a1ce44ba937316b91ce63eb82db26e62b5235ec87d1331165630c847d0c8216543c0865b0e7225fa0d7c23d035e1cf22dfc8d3118e1c7c4534567896e2cdc4ce826d0986164c9b585668b7306a42df45a9835216a48b090630efa16e22dfc5bf0cd7418c0d48021058a0aac7fd86bd0f6a1ea445f88e1127e22944a182570cd51ed65a184ad16991ea68319153035200841558ffb04da00bc256885a8efb12ac32286888b7306a42d4906322c24d9c2dc4767827604d472846ab92fa0b344a945b98c3a008416282f900f616a48319169223a16e4355916103521ac623f84ed0d4e3bfc4a686b0852b20b4430829488ff454c8b0873d0aae3fec55b89cd182211fc60a4295852a24cc4e68c1117ea2d5c2958990852b19043c286a9052a23a453c8b53131e4d7450542958c821e047f382ab0ece179414a8a668ecf09b491d85928e7b00841628a8517260d24591473786761152355c021035216a483191610d560b1439b873b89da419427545b9833616e239bc2e3025a1afc399c5151dc23cec37cc1771d391afe7da8f1102ca3d2a355c2f900f606a430e8fce8d4f1a9c474811d16891a9e08d8121123d1a264b4887b17be13145fa429584de0b4430686410f023f9c8da8295023e2592341c5bb2731179646788d30c9e232a2edc5db1b7635a409f8d828bb7176c78981551c95176e09d81431cf1164e35f88c107ef0d3c08f87bf12c626bc258868287c30be491f807b21f90f4e137860d220e46ba1e0c61d0aee18bc8cd841c835300841628ffb0c3a127c20291e105c2017ca048601233603bc4d49101224a424c22287670c5e155c82983c307820f142c89083035107ee1a985cf079906a60d481fb04eb006413a41af835e2a2a1d2c64f12710dde16e83f68603136c41a42f384d62b3a143c64f15a9083632789c284130a1c11e40218c6a127401041af8c9e2a3a010c1af202e00843198575041244e45fd4209a02e06bc0108bf91ffa193c5f7402186ee0c040d981af07a6082401086330afa405c8ac8ffb074a0ae417983e1169208342b886a687c31a8415381bf04e603f439943a586ee0c047fe81af004218cc2c98925123e1cdc4e788e686ef06bc7fd83771ffa26ea1bbcffb035e270431985750c9e44e44e141af841218cc2be9081035d0da68cc9014835f18cc2ba90170bca1aac0d7913916b906be35585e506d20f4c1a783010412008431985930aea18d423e901704da0ab40f2923b0da61b5437b86a90cb61a2437c8083023e33ec7f487a9132608441bb8c9d08be2124952815f022606bc06183a50bb621cc1f046f9a27224e2355c3690602008431985930e6e179431985750d5644e447946ab87a60d3c1b483010bca18cc2ba820d227225d22f2c3690bca0c041e980210c66164c80b8ffd0d562d6c4758b4f01060a6c1ee86f927851aae1a7808f057208345a9829b0d1227f2106c083057206cc31985930c6a11f429e873b0e7a1be435583770bba0832047c08f11d1179618083d3004218cc2c9863508fa405c156923b0da61b5437b86a91ffa4dac0f2834f0b5e020c4c9821106ee177460445af926a193c49543698c6a11f4010830107a60d3c1b485af0bca1a0c7fd8ffd0d7f226c32788a08d07047c15792f90d7d179626184b109563fec80b8ffd134a26bc18f912a8b5f0da47fd89951ffa1df21b4cffb0c6615d41b4913913310da67fd8209004248444c488a5023e3bc2180c3d30c6615d47fd836912ca0c044ae85af227225c22d7c34f004218d47fd8ffd12ce) (ReplayFast.packedGroup 6 0x4d1c71f47d78d4a39023dfc14f027235ea3dac14d1b011ece6c781411dbd1ea66b981471c791e964658931056223a23c6ce9b1e7205dc76f4291852209623c4c35325d10bfe045808d05fd1df600881288ee30bfc04847598af646f23a6c57526c91d263ac87490e9a356c0ac8e568eb31d640a6814902a2359a3acd3150296053c6af474d82ae4c4c6c747499b0e4c4c727465f8cbe201c1ed88f48e7b04ec6c543998b660e6239cc1470296355239bc01b00e64a2a2eac5d521051cce58483db15e11cc642680248e5f165c2cd89a08e5300a401680271ac51afe0b581691c411af635e816502c23aba35eceeb02d639f2178c2f900f60bc43ff449d9c6639440c08dc08183030424e46b58afa423207ac0f50fd51ac60bb8ed68d5705c46e7469b9bb2198c761449d8d3612746f081811cf519ae0b0816b02da3bfa318c3ff213518be3178eeb030239f2317c17b02ea3aba308c50510ed0e761a2839c8c133a1c0b58efa896f193c35a4075a03a191489c857500e9030624e84b702de05ac6e740b3859e2802058c0b3018202c2303c6071bf1030605e80b71a9902c66c580b11bf102ce05c80c10166354a303c6631e6916a601f80c500bd16862d485a11b790c9e1a282ef017e155c19345ed9ca638e40b48dc88bcb187c2e68f77102915062a085b48b5f044c2d745e19bd605a474245b98a261cda01ec039007916be08a810d1d31043e08781171c7516a60b4816f1c6d169e1678fd48b4305ac6e3459f846608dc6e145958c3e1884276459382de058c3f28ca28acf0b7c16e89f48a730cf40a6875886b746a43d9926906b5145e6fa8ed702ea3a4225dc13d0282356a19ed103067912de7408ed902d237a224ec49d02f605940bb8dd0893b1a6c0b181611bad086e24c821b02c2059c6ef44998932086c50744999bc239ec0c18ee0835f177410181ae88ff0be49da445d802a23c2181c303004909060e484cf062609021fbc1011d4d0f8632888ee87bb072470343c7859e23821e0c2d3059e22a21d2c12118790d2606a837085eb0ffc262845c85e707a429885ad0b21090604e85cb215a0904363857127b106860d081ba858b17fc20d429585d64b92143c5810b160f3213ec5870afe0f3213ac0450682412211ec34707e906be0d789948437058c5d642138fc2225a106cde51daa05a473e420987b22d620e5d2771fd64fb20d7c95713061e944eb41ab9c8a3b640a38d7c83533c7c992415d9e7239c40998efc8143006c13a408f81fe443c0b081691bdd016608f844a80634cfc5a6811d11e500be136826f14dd00867ae8dad04063e1200ac02107c216a48a982c51ff6187417082e3002a107c20d83c110a203f48cd849d0a8e004c00c85890afe071ca0480932272092c1b88793097620b41e3401580420b8c17083e10b5206a41628ffb0c3a17fc2fd840b080e20848cd84230c5e00bc29c855b0aae151c97f82f524de005400d805f25aa00c480e8249019613b434486bf00b221dc35840599e823cf410b8e9c8063008416283e11ff600bc8a98557080e16a40d4803126ce086a018c3e10352101c2d493670061012678485171db900c601082c507c218742fd919b084618bc7fd802f25fe006c96a8547035a454c2ab847d080e0ff417185a9035200c4106804900b211fc33584ed267e1afc28a8ee080b307940d4802105560d24430805924761b4c36890bf0d521aec3c48fe904fa17843c686410396382202cc2d105aa27e42cf88a8809300841f085a922a60b1402481af1656280c16d8ac68093008416283e10b52101c30e85fb2336108c317802f22a611f42ab803100b20c947fd92ff0036024c1fe82e3035201240478a15217a2b62047c325011e2cdc304808316b20a546d785131b11016688f8b44809300841f084070b520b14416911f00420f842d482c5105a18742fd919b084618bc017855707fa267c335897511e60f745ac40318352008416282ab1ff60e941048031064a1af4444403190da164c4ac89870f4a2762017c3e1004218742fd919b084611f420383fd05c216a48a981a9058a3fec0248559218e0164050802f086a00c42f2895f12ca25744b8883707ed00c629481a900420b141558ffb0412181c018898f131a159c4b9403182ba21b4018415d939a270c4c38a0d137100c601883f7111e48dc597403192a225ec0f38b2e805f02840d48021058a0aac7fd820d0e5212641098bef124200c401740a183520084162815d050e09bc39984b714dd01662ff85d103564ce43f780a100bd01261f080210c3a17ec8cd842308fa101c1fe85a922a60b147fd8049203a016410dc23d0436256c137895c847b17c40ae85e5047a0a1c1378a6514d21cc4537428794f2165444e415d85e609b41358287113901660d48021058a0aac7fd8059041a1ca424c821302ba2fba109c1e50352008415585a104262e5c49c885f17c516860f2802105560d242d7859f823e3ccc9cd449989322d3c3278b5a841b0aac2f2820d14f22a042cac64f10d108360f2820d154a18c4554420d823e0a6436a865b2736117425b8a8e80b300841628ffb086a01642f2896512b625744b8811f05a21d3202cc529035200841628ffb0412181c1068059131e26342b3ca0d131508364bd897d130250544bc405980b227644df889f05a20fda02cc61b0c22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e9443b87a5056e0af453c49939326305a44ac9d9112927866c381431dad1a064988681113525364a68b5705ba2b3a1c2c38514f50dfe498837f126527664cd84ec9383232c15d889a9373272c49882b9156926a615e8ab6933740bc4dd47f3956a2adc3258ab28df31be4770413181ca01ac98689b902621fcc8eb45058a0a266c276499f9fda0ba2156c8f111a20ab4451499b933e266c4e892ea933718d44cd499d85ba0b5c46a499b933e266c986899c87cb0fa41f2805e933727444cd85051382410c4dc899d910a40bc3a44885913e2212444c889029239e24cdc9a9133a266a4d4c9bf0c9e19444d448ab878222aa4ebd3a511dd26569d29217132922ae45582df13ad2366305860d11b126ce4d789b293af0b64470459b8b2e166c45149d3928a1a7c45249d186ae0d741f949cf855e2cca4e3cc1b15020adc56249c1877a13c24dfd191119e250415888ee9377101c20e49b981a2488a4ccc987059e26624d9d1e503c126be16e81e08f8f05ac0b78dda816702cc3e349a998362b124d3cc1b11a50bde1a1833f05ed269616b82dd15ad257615f895c93470ad415d88c293430b5c16f8a12917b22f44f78a1290d7186c435499f93463efa282c99f134213f42828f4883d707ac0124475912a11d24d1c50d0a1e14247a1499f89f2267a4d0cfc50a2a3d32391c3510e464e5a4cfc5090a1e3d2a4cec5090a1e3caa4cdcf9f0a2a3cb24c9cbf5091224ca4c8cdff03023a723d4c7a91d350c0e04583028e631cc46fe498d891e120c600498b9726020c4e6497592ea39646c8813b1dc126266dc8e7702763c32453c989114e08cc11b8d4e914f229c6a849898b3e04ec4bfc97f046608dc6f1497f9bd208d4772459f8b3e397411a8dc692eb25d472581351ad125d60a381331b0525ce7f193c7050125b606583f892d305ec0c08e888f1b25a43c6496b92d605ac0b48e2492d73b1c0b78ddc92d325a40b581611df925a674481651d8d252e01f8045079522168a2894290ff04a4060443582422492196c32d270e167421a486780364df23dbc54d14dd1aae43388850c9a21fa317c62f0ca2193c5e5462f977e192c5de449982fa37da198c62f129502be7b68e211f4a3ea419880ae8437086c24c87b702da1aaa4b2c3532269256e4aa8cb302e2315a4aac16302ce31aa4a3c94719a2326c0bf8cc292a703ac91248e791ce193c3288ba292a3052c2d0489d913a2424264891e913b12cc25e8906801b0b34006421b8232086a1d2c2d107491c2630c87088b73045c2dc402f805e22723dec4c92395091626487bc80e701cc122486181e22182356c4df1f8d043e089810e8b87162c35640af807602ba187c5c3061d253e2598c2c8ed318143b4494b9c1e374c0bb8de4928f251c0b381731945251e696816519651a764a3864f0d39251e6778b1a81534d540548dd302d637ca49ac8c9025912de96984b691eb23b4524864b149523b6327865114b5239e5c8864b1725233600a889e9193188c89e48c19ada055471948b79a9a05546e048a99ada080c74648a7846a366a404d20f1fe2195a25bc8092055108625b842110dd227e44f86510c9e251244fc9330c9624c244ac4ed09e20d7497548899e5e3d340ab8e58848b091482246fb91121bec48384cd1225222648e89290982244241acffb239d15f62ba857d0495205640a88351dc205447894835826e05147a648159e5e3bdc09c8fa28fff22243ff88151cae04dc7244815906a051471f47ff911220540a487fe9113222472788351cd5222640a8f2d02663bd243ec87d026e0544657487d9a3e04e4650439386a60b1c1c9475d9fda1d221dbc3b70eba21f46bb81551c7d21f60a1813f1ab521ee6e58d55027637ba3f5c13f0fd5069600d81a50efd0ed680283b52101206608d811d16951df63be881890ef2d541578ab490eb1ce439ec5dd0d491ce639e8e470e723b6a39ec73d0e7204d46b2473d8e7a394a439c1a10b2121b616182e890d309c4012424185b20902430c06b053a04a242dc01509511efe3df8f34902b055c41a813f1dad175686385d4901316cc10c85908d4b1a946c2475d8eba0edc09c814f1ab103d601f838b00d203d23f5c15502ae35ea3d9c13b027e04f46d4454b8b6608aa148c2911d0a37ac0c08ef88523152c1488dd88a9705ec0ba8ec28a7339342ee85390a951ec63da87b31e591d963d888148bc318148dd44bb87fe184c3b2420d841a216c25d88090bc114e629c87eb1ca5217e10e90788a7314e42a5485b8bba0832404c16302c217746ec44bb8bba12ea106c20d1012058c0b08dd2901337cc0ba8e8e89773a5c6fc81751db50ede25d83b68a973c2c73a81331e8914e60a581391c8d023e29c808f0a96443a148c1771c410966148825910123e1a426c40711d921262d0854f029220de0b5816f1ba920d60a581510272390a416ce9b030237f2411cf351d2e05dc76d48219e4205dc76a47bf9b5a051c73747b58f6a1efc6d481351de9207e0a281591aed1ed609b81510f691f5e89a847a8d4b1f5c35281351ab91ce609981471afd1cc639c8dca86070d541818730902b232466e891e901308ec7b4480788d212a23d8c7b1103e12442448b8281eb17f42fd80f48fff04f476f47eb827e3b6a3f0d269004914e60478e8889771d7472481351acd0cf629c833d0976) (ReplayFast.packedGroup 6 0x30d40a08c9893573f4c34b496d80ae01541fd487d90fa333464d8145197d25ae6e081531a99258616c82d3159d22de8d281e090430efc4b646b38e9a08943ac86b3037915061c685408d7b1af44108e8e88e33a4c6b881351d0101e603c847102551efe4d582bd057e2582331cfbb162209cc8d445ed8f7e17b43318607028e354a398c6b11e4605bc0c088c110591ac6398896b116d0bbe5388a730d623a42024c2ef009129868a98a608e930cf42348748826704cc6fa4a759cfe05a46f34a7382d6059473f4a719e4a3ad40b08ef085ab271c16a88bc94d30e241f94a659c2e3ad40ba8ef094c705d46a848878fd6357c0a18e4285ab0b544d082bd110d29868b48c6294bf0cc42ee829087d316cc1f4931b08324d2252ec2f324dd293e00c9220941f111c022935100bd00d6849912b068200d22d7c5af141d2886892832722551c3673981471e750f4e16883d284b7177412d870c8d57399c778813f1f25108621086aa94370c3420f49f387b6207a4c6c98d182612245f849e3a2a627ca4f0c445017e106a09bc9e1029a04dc6b549e19ada050473d49cfa1463e4a4cbc1551ccd25ae0a7814b1a950146068805092bb384c849415982b205146ac45af84662882281c50309f630c2087c10f0b5d207e4b589cf1435103e2238045081d1ed66d489e31de91ec63d887b5103e27823afced9027e3942199c33b06663ee219fc0cb067d16be2d7875f022238ca159c2b3132e2572511ca231d210cfe1dd833e949b3be40a08dac948748d482a906e9457156402f4a27a56632f2511ce35028e35ba510c2371c0906967798e690276369a0cfc19f034904f609e81370292391a09ecedb027a394a50fc405273e1102099cdc50266379a50ec06b0e91114e19d8452943725ac54b4a179f4210bc75f4a0fa4d63832506cef71cda04ec6d549e3827639aa439c383083d1d7672f8d9d02763ba20e0c1c10b5621ca399c733162d01661ff80588e5b40bc3ae43d787ae1cb219fc33f07f1257615b895c92df005450648bd917a0af415b89e292c7258c4b742b3932e0acc53f499785720abc15e8996941b193c3268be89407193456049ef93de270a4dbc9b70d3e0af44b844318ca22faa214c42908623aea500c1331b9527e62478483180927d676c81431b1127ce9e8809293df020c5c449e7a5824f6a4f2c61308a106a618981a893b30db40af49d583b643424b1c2bd057e258a2fac5a5215115863bc860522f615842fa4825894220924e2cd991b4927062d18768908b1284105830d108926e60408654936f2b1415c89de93572a5c15c89aa92df2a8415c89b6849f174412742b3855e0acc4b749a984520b2a4c9cf991f2e10ac75b448d8b6612324b5c2bd056e29ca4b4c2b714ed1c2e2d5870a8e8340bc2a744618c0a0af431687410ede15b423048958c0a2eba385c30d25fd0c3e189830e8a77180c38586590a7650343164889816e014a43bc61304de1d82411c64b16a51d9e2608bba835706ac3b38d890266358218dc9d5063636440a48d6880df10f4911809100de4fba37cc5ff0df120567d985dd1f11200e7788e67027636923e3c8a7262d14fe76b81791d2109de29f82771e751f0617f8ed9030a39ea33ac0630ce91d7e08785af1ca91be640290868d73119423c42fb8bfa17ec17d42db85b6208a320c6411c4a3b1c0ba8efc8c8325a46f781771bb918ee15291de824b049476e8f3702ee3a6231ac5310335184631a86111d8a05d4711461182ee05ec6ed4303860618ea304c6090a0a05dc6ef42ef8a2a0bba179c2f303d24a1a181c611060518ee3088f4b0a023d0a12dc6b904b518d66f68efb03023a1a304c17b0a0914fe13b86f88a0b389c77f81751d9111de1a287e888b30b6440144138222045471b42ed8f8e37ea00ec099003a0bb21afc35f02ca4fca1afceff02de37c213bc2770cd63a2c0b98e808607144427e8f4685ff05e40bf8e9285df144476d42db85b605940b08ec285b73be40b58e8484ef05940b08ec88263058c0b08dd4824b474c304405b8d2e18d402d8689112a016c282920112d5016e23b88950a0a04943f882a5102a44bc49988db11620b6c7db8815122a24c43f8891f054a22c42e488db05b6182c320878120fa454447d83ff0c4618ec09892ef043604041af838b1d163a746ba8c9508b2045c3e0805a826345cc495875f1195049623b88950a0a04947d1841304ee03944b381ed087a49a41aa853f00d604c4181802505de0bfa13bcfa3111209dc46d4413a05e3e8c4b38e79111224c4465827b1eca49a47db81bd10ee16b49844277922a422c92b4125824a11dc44a8505082644bc4c989a9205e09da29fc5b3214a4b3a13bc42321221d2417c830d235224c448a891f1162232c495860b07fe18142ce921f0a521e143c190d50ec209dc29f49a9a05e01ac23b92690fc31fbc20e4413824a225421e412588ee22543b28127024a104c3f049679372259c4e0498f9c4e3b240b48f3a8347188c12f91a9044a1d643a682f3034511de44a8505131e26a4344847712d526a6282898f112a20541bf498f825a22543bec9bb01ca1df24b5c9c517be133c5df496793720af415f89668d031a044b582bf056e263a4b5c9cb05662d5243bc87712d60b6c4d4893292d722d415e89e890ef236c15e8a66905b25ac416934a8f4b)) (q (ReplayFast.packedGroup 6 0x466a13ac10f01ee11f42cb815f805e271c3b48a81155a29bc08d815e821f00ac311919a81b314942558021092a11f497780d9025a043c32585bb134a07c457f8b4b274e046c74041f1934a0474109834f089e117c57b8aef1681043e29284ab092a04b427a847d021e30145f68b1b023a04040f88e851cf6194c2dc871b0f15043e24a812d08fa043c5ea8b01169a040408d82cf1d01043e08e810f15b22ba415b889514dd043e08e810f23b22caa0afd01f0c6d043e08e8597069e117c395865b217e1de431b917b1501036624a852500420364817849508fa057c5d18c0517da2c6c08e82f502021cac345810e82bf1494255849508fa165c0af811d04ea0d3c22f872b0cb61a2c3bc917b14de043c0808aa2821f4bbc07b847d021e3a1474182ab13b109d608e8b8115d20ffc3098461151d057e9778bd516022e24080810f058609d44f78d6d1ad60594238410fa5de043a06cd02f0c9616ec25580f708fa036408e8213069e117c395865b0d161e1c80a815f15ee0a94305901882bf0aac161815f01062612109cb7f15ce0b7422740d9a5de2bfc9d38b8705ba0364087c10f026e39fc6b781351e4d043e977837a81b32bfc9d3827508e102c64a28903123a24a44d385e111a502be057891d098a24a2057c4cb09a2244a010c02b0712107c20585ff0bf2449424a852501de043c221812d23ba4b341b3807916221ca4010914d07d244e42e682a123ae0b8410982570151008605884f30542475c17081bb01b202a43f38a2b0bba411c0ea88ab004202ba221c02b224a1494255841f0bf203bc37c80c10886120c8a6901d21560b6c2ee86bc89072514481892911a623cc4d3933f1129110e32589271236237c1d288f087d3407445843898056107c20585ff0bf212541c4852501de110c1f480758056030416d838b00ea1cf2221c40b0bfe110c1f4c12d23ba0fa2221c02b0bf21be44e380c105b60bbc1c585dd05c21a921c4c3890a4910e626593a28713107c2fc8495042a192c21c812d134a0e2221cc5f9042a102c2ff88050df20fa61b38b11054217b417085dd01510bee17d831a878f09944ba438983560dee97180c086bf14fc0b3816d1cfd068e13b81a30f8219ac74042ff9d1635d409a8e9c85f705cc0c382a992d637d2153ce3302a635b2141c1730f8109f613e828302fe05cc0c38de0850709f41af8ee102f637fa13ec27d0506126476c428382ce05c46f4427d86be3cea13ac85f25c604241064227851621d49718109044d09969718109043509363868db284870f1c47942298b76171c4864227841a0a2a10ac02b01dd076e2d988448397046430441c78d720aa20d8c08d07d1068e0b382fe81f30b0c0d140cf8322212204fc7372105021e3078b3c80f7120c4de404785ae072a01ec2c3261100ee2e6837a80574a3401d83490d2e00ec173809f010e15dc319803d0afe16242fe913905424a6c113807b0056011a03dd29b00f60be42fd8a4f0871027e01d851b0b0e00eca0183410afe0f243238229010e00f42c485fd0a6215dc0e3929b0542092c0848227245222ac12185bf122e23949b58896810f0b8c01d402b8056227c8a2403ba7ba03e4817803a808f01ec17c85870aee0e5c47d8681283100ee3c9807b05f2161c2bb81db072e027c07c929b007600f42988e13119623ec495879f008e033c61c81b1010d076e07c803b0f2600f42bf827d125e44e444f403ba7ba00ea043c07b005a198487690dd199232640438c34807703e404f84f5253601ec01685330a6e384c02380cf03aa00ec0ed8ccb196a275465b41db807a01ec016819521da1a6438d90ef19c6076c67940cf988a1fe204fc07b066e0ce469f40958c96268201ec21501f240bc04f803d0bf617f49a08a7101f202542bf864712ba1a2204fc6970bf600f407c809500f60be47098a4f039a13fc2fd84430afe161c29985352602191c1e482430056427c04f8ba6807b03e4817929b0b1217f42bb803d144e00541709087135100f62fb82fb01f20a0c3c9827d2536025403d802d05f217ec2c485fd038e384c07e8a4f008e004c12682a708721e94067926d04ca32f468d8c8519ae33a413a832f194e076c01e424d850615fc52a913928120932141c38901a2351c1b8427d9ff6278a126d2b504ea024413e90ba842b50240cc8095a7ba08542908215135608a4251824d012908a62fd8567088102564d580f9253608542bf8647005602542c485fd0aee14cc29a930125de090c17381c705c608a407e8963210e092c141804d188206bc68a4a71999e32c409a8c4e8acf0d04a01424d842a15fc323802b00f60be404a85870aee0e5c2c485330a6a422c98083c90486195c17381c705c6093491989632832159c683428399ce18fc66c409f813e134c6344095812a01ac03d82f90b0e29c414180cd27ba1dc2538c0950b1217f45389371092e04b417182a094e302547bd89ab842a14923fccccb022231f201dc03b0072320204ac2150afe17ec2c485770506033404a87e708820b8c17381c702124a6c1258243044e4ad44b18c9f190a05d463042838bf6085403d82f90a4a1a5c0688389068e351c824841e842b03e48178589042a17f48434215842a1a5c07c9409050510e62c494090efd025621c8ffb0129085610a89ab144e15dc83082e10ff20b2a513d2b3144e) (ReplayFast.packedGroup 6 0x11f4128801d84ca0ff41e38f111dc2360c32d841925de05343bc8f031d16086c3ed8217003a3c1a06cc0210a3211f409780d901df257451040d981b2132c1fe864b0cb61de43c381e10e8a2dcc9ed8a9481b3115c12883d507fa196c3bc80ef07fa196c3bc87270e06165c8bd8aa315322a3c1ff820923660362097c3eb004103be5d093db158503664b891ff13e100862508020816322948f788d2815b0c4c3de40598b76170461140218162036401580b10c3e0084077911d00b214947e9914d203a02b202cc02b00421254058861f00b20be423e914d203a14941f4911d094a12ac1348271255e0a2c129812f013a089c0ff88f6825f235c16c812e844f02740ff88f9232623f20ffc34b0d9a0f6437886fd075904be46b90bd121502c60ff802100b202c429284950956136c09782a9044e09d44a04227892a089c3258924844f0afc11342a9825a240c4798911267e0e244a140b183fe125402c80b10552246c4788495124e0e9446f42a980b207fc24a82a901610afe1a7864b08e10aa632588dd123224941d288ee8163149425580b0844f192c47f41ff8a4a008420b8623054e12ac24a805908fa07c40ff8901124e246c46f88d107fe040416e826b229e1c9436291f083ff01640108495082e12ac31182a703e2192c14541f1a25e24744a2890312522384469861307fe4544302826b0e4a4c9c625893f0aae24e203ac33b08aa43cc044405980b201d406cc4dd0a4901d629281f105520164010802b082e137c25282fb1fa6106424a861f09ea11f480e911d04d2042430f858700ea036458b8c2314ae09045f441f18552008402c841903e24874170822683e300ac8458495260a105c26f84a505f6106480e9139126a15148d085750b0a445c927828b0a6607fc0f885ec8553016401082a9057d0bee2e690330aaa40740d342bf80563f4c26f861f203a447408480ad814202b406042a98056008402c84170c3e4474138854509be129480e92af04e604241a28419092a44e42ae85750b0a0c1c012802b0c3e0a2c03a8071126a0d9c0ff91170bda0afc0f8c3d90f7d04be24a8417054e13ca067c185144502fe17d854e80b3008405f8525019e125420b841908fa12ac40c812d005e0a9c64d8c6f028e30cc971859318ad00be01789a500b216ec6008b6517d24644097405983e22f4c5a58047155500be58d8b69005e30144e38bed059e0162067c0cf0a49057e21c8566819f033c14584ab0c46105c20c849505f211f415390050aee1cbc0af83790355057e5d18c0513be057c1a78374819f188c20b8495019e0a9e01584db01de0c9c22240cf8832422c22f82ab05d23f6c331854f019e0aa40c082a688bf00ac20c8417211624d40ff437985ba2bfc5738985069e14dc1bac08320b507fe1748fdb0cc6288c2a780cf03020aa207ccc03098a2faa05fc525017e03e4325849508c103e624a84ab08fa07fc3b780f9180626cc5d08b67069e168c3e440f988fa165c8bd80f883ff1c84805815f169a18dc58040f9805e2a045568a6f059e448a05fc021092a149414580bf01f2192c5c440f985f211f41bc87770eea1bdc87186cd01f2136c3258bb681f303e415e864b0d521bdc23e8bd5160209ac22f8a4123fe270c4f7885706ea07fc9df445f8c26040491543798b2e11f48bd80f98c962ab205fc28b0b2e12ac23e811d0c96057c393865b0dee1de48bd864b151e11f432582f90d9a2a6401585970c460be423e834f0c96117c393865b0dee1d0c3bc837927b601f404180f90b12155c2e7911d017e435a07cc0f912e1162655f87b713e1021e2f980868b0f2f4c5da8bff15fe28fc5a5826f0481024e97a80928aff268c44882b11119024e971809304360064085457780564b8c07780c08acf2fb42628c048a6f047429b453f89a22e9229bc45f0ea20d3c5bf453582120302299cb7f15ce2dd45128b9b151a14c6135824089ff03f407382a2857f0afc15e895e893303dc3b444838202422c74e43fd823a0bd47be845f069e2daa0afc4ab023a0bd47be845f069e2ddc26d8b8081b312ac5d58b3318fe461c51740218042057c89280d911fe246424a8925098a250429288cf051618144df91ba81b3057c06c8525083e0ff424a847d03c21184600828b20fe2d92230c1e1095611f414589af232247142308b8515522d242d1860502362d1a06cc15f0a4a107c1fe9125092a03648a6847d203a07842418b8518022aa451e85a305160b640058b48890712ac23e91db08b61cac85f848314ae0474145873516c9120e255811d051618dc8c88b29112a29f20afc4950886057c49288ff12860d3c2928471892a2494265847d051623bc090845f15de23720afc4710886125429290f50956043c0af81e1135e46448e2860d090611845b2928f178d120e5a4928f1765057e07b847d18522e842d1815e88e3149424a844301b203dc24a81e108e230045f4828b074a2d92238c1e10956125423e828b135e46448e28461170a27045544461a24629f4594811d112903666018c2917422fac08e83ff13ce2b0a010c02101b2110e30f837a81b3008424a8525095603641bd82758fca188c241864b124e23c4090844281b314942558021092a036487a837b021e04b408782750c962064221c64b134a328a13ac275174630145e5811d07130f64655437b8056))) (q (q (ReplayFast.packedGroup 6 0x11401f81810de90d36022803f00820d34233842f1c5606042bb45bf836a015c02a859107ea01140208447007e2074417884708ce0f647168181222906d60228041088e19140da4591808a0104223843d0b2216fc26284cf106116fe41784c9107d1646020803f0022004c21e812b0b22164c2dcce8b1be206042824593894a047408d880e8b230044009843d0256004c07e859100aa015c80292d8836b06d441d84cf109d1646252803f008214140e5911103023a2a2c4c16d1bed14de021803f008214da2c3c64b109515fe32588588aef01140208fad1d9210bc7da4571a0fa496a210c52b03521b7a1fdc05500ae0fec8a984208acf1f543ec8651002a1f721c4c1011d8106de0db88ad071114c6234882c894b129400a87aa894b12943d7864b0f4d12963d384a50ca21e82252c4a50f2e46043d1805500ae40743ca8265001a1e42252d14d0f3246043d1805500ae0fa432284dd0f2a1e44298879a889703c44348128878700fc022894b248225b21d6c5bd06960f641d6432b82420ffc13782cf094a18a422543238a3603ba069c6070d7e1a6a03ccc1700f20c8c5e583c3097a44fc8498b1b1796031c06980d500ba2fb42b3810114b6119c0f9824f06550f0e311837b00f20c8c5e58945019a035460b84bd13120f6c6144079818e034c311807903e641bc124824f0bae3f5c1ba84f080f3251406680c701a6188c03c81f706f6296c58d81d105b21f1a03cca5b019a40bc58d913f05b22c6c4a286230ae20dd48928405220211140cd829f100e11a403c838d09de0f0c113457197da1cec08084691d8e35c40aa8e368647031c069832317da305c25c854514b6159e5f68b1b0212480a191c0d5018e0f2c4a280cd01a6305c31183230a8a0dec2aa8a5b1fde07dc60281d9023a12cc4538eee8aab44fc84945458bae41ba29fc40513c114ce75f81611e5d084e10d8e13042505267708ef7029205347258d831c2614ca29bc97f066114ce17d821a8a4b10cc1e88a1e8a431bbc21145198f9624a4264891085e708943a6875905e5130e1a387e886df0dbc0aa83df0cf603ea25bc38726e1008e0118544892f11a40728b10866f066424b812b025a03c457a4295866e0a52233c66d1bbd047e135828c80f7047c03d829b0bd617cc32d875b0ae215a436b40218042149a159c58308ce191a11fc2b3047d129630986308947048426483512499117e26f842888b31944509442981de148a1fbc6150be9007628d801c87bb11a422f43c785b20fda1bbc1e705a6406c367916a855b0ab400a8b7e8637148c290823d832e08f217fc09d05b20f72156c2ad05fe2e048a68645203a2dac50c809d05fe2e048638b7b055a207456e81d705b207247039273245203bc29342ff8c962df2156c01516fe2de43288b7c84ef12044a74265802a099491c88b484cb22c413288b304ee0a0e26c920f092a1df213bc8bb0d8222fa132c8af117509462fc841c83df28443258a1483d707bc0f5423f8afe0ab2109c2131cb237040be8e3e8427084c6e681631c95084e0b881671b7d040e9d0810322f103e607c84cb09a22f42059c4590165068e13b8283034504de1288137099609420f8c09d0d5e1c0c8d985dd047d06566be816b1ad503be251801c80a3079c90685f110a500be4c98429142d007601085190c8a014400e802f092a249a017c021005e146425080ee805f008400e8051032a12540af8bd30a322bfc08082dd03e2128401741f18202422c764419580a2007424a8c0481b303644aa8cd0826f134c29f405189420142097c64b119d014602880210a3203ba028c4a100a2007424a8925022f192c4944051825e014400e847d092a192c5c28afd17662aa42d1917d0e89033e2a780cf0635014600e8021025e146424a825117aa2c04080802f1ef604b484584831aea27bc0a682c31d7d00be13283c725de0bfa00ec4a1003a00bc4a280210a3211f407789410b76240448d83ff0986453c32d88df0f0e4052017c4a1005e0074010851908fa0144077c0ef225602be180831e80a313d402888d907d608a432588ef241646b2028c457015e04b41ea8903123a23cc2d1812107fe2b4c7708f111fca1c9c08b80b90dee06543438678805f0074010851908fa0fac0ff84570df607c4325891911ba243446c83ff06ed0076250805104260074010851908fa0fac07783eb023a115c8668457005d014600e821316d2047c22b80210a3211f4096812f179613247be872b217e04da015c02b00a1070601581c0870b00ac1c2447180564db2230c02b096d117e015893488ab00ac464443980563f3a20bc02b22410ff601585e486b700ac1ad43918056170a1c5c02b1eed0e26015909686f300ac996419b8056066a1bac02b23cd0bee015838a857f00ac1c842a980561d8a13ac02b2099094e0158878844f00ac2c842178056180209bc0ef163609941e38bed0202432c977813684270074010851908fa085c1f581ff068e115c86683fd0e4e1bdc08e83f5107a032c084821b205e0c6c161824d0c7a0b741098af103c241c44c24217803a04745d1802107aa11f4614812f17963df439386f70e0641c48d989df23fe296a00ec4a10039082608e8f7c83ff00ac311914281b3256c64d401d88ae036409680210a3204bc07781ff08fa0474265801c83ff115c096811d08ae) (ReplayFast.packedGroup 6 0x24ac186830711f612a400b8241024e3fba17fc62308fa0bfc880846701f90bfe49782ff004223ec18d800f801e0aa218dc1a926ce24ca17fc01520ca0dfa153c10f220106a6497864b0acd069e00a837f11b60b0c80e9139200a49a413285d30b9a074448491a105fe24b2028c5bb0b7a2f2a010c1a700420d94120805103520f54191849501de14646a2819711c2085401a8ecf020224720d4c24106ca0c6c00a81a700a22514120850d06ca24a42798485080a463415386230fca00c4657405184820054028834b004206a43258373098e19c449343738b7a19c446f8927202a1e143c0870320fa0eac1888715075a0c3e709910083530054120830f0c96246c0108051034e143449383ff0c16185c1a585bd0b32237c1b9893d062606a41d587130f0a1c0421b939520da0a142bb43738ab2015427983e4861f014426684a4848323340d3c01500a20d2c010859906ca187c0d3830f0ace4074132837b06e60be4120847d1c5e1bc437e91c68483187c1f889bb0e760902187c61f24aa249c18783f11236464c49e837b07390c3e92a89270c3e0c8c1bd84330a4a24f448d860f09820c3a1d6c47d0646451c895891a873b155c219832308950dce211841f080e12a2120c36507e612a43b2889d1f85069e30f801506ca069c20283f106f6449451082a709c612a20d3c6450ca2187c028802106ca12ac12083ad0e021bfc836907d0de60dcc48a84eb203a1dcc20382a906f624b40d3841f0b9a155c1ce43738956187c1a5836509b20c8c1b989130ee6248c1bd855708950dce24283730cd2116a120c09d0b9d021e1208101099e0c4c0434587a31a414c38a43d9881a085422243d5891a0fca028c57f00a2192c2c940518c2a192c32889111212136426e8907120a231c56983ff0c0a1c9489c88d70b9a1fb448540218b320d941ea865f07b2161c3128591122216fc26c84dd120e24142428ad30e4e1cac85f80210a36170c47185d900a2173e80e82648b8724141f488d70212040416c8ec68b7f0f642c885938c8a24422c8c64b0b0f0f642bfc015121d15de48790691279159e00a89308a9f0554044450d8c4212541bd89ba8507246400a891b0a1a14dc2a78265123a453414189048a9f407448e4537894a2462141c2830a43005448d428391ca192c48e859709ce244c141850d8ca22452273c2d306a213240908db70bde178c2f485f116c5129600a849f8c96246a246c51f01dd001e00392b688c713142314467881609cc10b446583da445c97381bc88bf132c25f8bf088b3047482f444b883a490c21141ef802a284c0f78a110896495450591390aea418c22c444b9412112c505914d27ee431c5028a0723260c92225ca11002a1162224c6b1030e4462220c3670a9d10a615791aa82bb0574853875e84c3175c130441589b611021fdc0ef0a4d0fe6255874a80f3193c328807887eb097c10782fb05e5003e83d8127001e00421f8c37b22010046008844a8647004419143eb802214821f2c0110851008600880208787004422f401d802200720f5c01103d503be00880ee869300441a4437180221f821adc01114550d66008882483b700440ed41c78022071a1aac01107c9016e008805a869b00441ad42e580220faa163c011104d0916008848c847700441b84009802200220fdc011102106de0088358825300441f841038022139a071c01108c9017e00886ee80af0044400405580221fea022c0110fed010e00887f48083004420a403f80221fc201ec01106a9009600887ee802f0044012401380be004602a80450026004401f804100ae005c0cc80e3007a0fe43ce8128807b015400b81990026004401f8041020640ac060803d01fa010a081c10301c606dc8c08055002e0664022803f0082034c06091d7221a00f4134879d089220b42b3850d108620cc43182410ff9038e02a8017033200fc02081fb01c6030401ec03d08d244320fdc01707f506d61de802a8207015400b8199007e0104009801110fd005e00b8013002200fc0208103025304ac0604103825211f40814129807a005c01f80410a62005c01f8041092a023a021c4a5007e01043984017807a146c00b80570252010c26c84d5080e213c4238a610b0d010e021803d036a127c27941b580221294009812b0252010c01e851d00aa1994417883f023a06d40db823b243906d602a803d0cca06444058245203a1f42094c129036a164c2128043007a13cc00880130256147480e803f00820b9c0fd423b807e010417281fb8a6e297c3ec41b5884a010c01e812909e60044009812b05c64872094c03d0a36040e203801301fa1072021c03d0a36004c008803f0082135c0958641007a135c26f851d007e01141639061008621542bf885c808700f428e803f008a0b1c83084a500ae121c2448829212a07ec2ae403d808600f44a58055007e01040cc896d043610f48864043807a3fc400884a500aa011401e81030122010c4a58013007e0104095821b0a3e03f42ed4043807a010c8a68045007a010c02084470252213c2658ff1107d04a601e804309a213147f8885c808700f40228041088e0f0c02184d1097221ba021c843097e213a01ec59100ae01541fa81b50b7e0d3440d8011094a02440218013007e01040e5857708ce3a2c6ef8eab1aea04a411d80830f9e1ee4456803c88cf)) (q (ReplayFast.packedGroup 6 0x3a2401381111e1d009e013833b1e1d00061cf83bb00023c3a013c0bb09ea00e401392890106014c0c280671e1502ae1738098814f36047878e131d12031c0cc84c31e1613d408887e908ee0d047808f0506da0bac0ce400180023c1204dc11d02362d22040c0811b62050409a8f9305c63ce2040c081013301fc709878c810301fc044809905ce026c04080308137031c0cc914d0156029c0fa801b25e102660638199266e44d462c4089818e03f400c827324360292040c11d02360b74566407f876e01fc17187b50f6605046b3407f9c9236040a987b505c60eda033c51d1e25018628f90f6800f00b4003849b0b560c3484a820b06aa4d248e7830500c2449498084ed07950196058894480c30d4c30f85d3038100b6428820a800f16ac186835307364284068834725b100160168d0b00fe02046398d190112019465d80051a3a001c61f84b700ce3272003cd19010231cc0028d1d00fe019465d80d5011203b464180dd01b600e4198852f0a5a14ac0aa854f000e19dc03080630dd6317c04c809b014d001603f800500ca32ec0168d0b06860e0c7a8400589ea3464044807f01da320c198806519761474690818302f2317c64e800500e202646874081827602e2002c335000a020203fc07f1a31019e0768c8300720cc4297813f01c200a4296800700ce317c07d86770dd6018429581791a424d84117809b873e0c74687407f81da320c03f80dd01c202e4639407f80fe32ec06d8d13067603b464180390a5e14b4044813b193a02f462f80b70a220dcc38b871d0caa1bb404d806307be30fc1b29370817b344c03f8cbb011204ec64e80f518e600b4685833118560bec32b925d187e0e7c0b08d1d017a13d427d8d211fa600541a6838d100d02f6689807f1976022409d8c9d066203d46398c2b05f630fc32b839f01b603b46418039017a0cec297852d089a4b2463289b90e2d058605e833b0a0e0dba09dc0ed190605dc68240f5805a342c07a84191a3903d606d80ed19060cc4283902f193a05d462f80f50e2e114a07ac0ed190600e4615852f0a5a195417d837e81b703b46418c2b0052009c6398c3f05f6317c0ba80b9a05e3272044c0ed1906022462f81811a0902260768c83085634840168d0b01da320c212842f258e343a040c52d0a5610bc18c402d8a5a14a401682fd1a3101960768c8302c205a40b68c9d18be4274690402d80ca00b468c407f81da320c0b58d04805b00b465d86db0cfe03b46418c2b00fe31cc06e86a3187e0bec040407f805a32ec1a58c9d0dc61c6417c807f187e022403582c50836009493392d4811301ac0728cbb01da320c19881cd1a26144c226842b06ce348203fc02d19760d2c64e86dd0cde03b4641807f1a3a02240b68d20811300b40768c8319760d2c64e8497010305a462f407f81720be423e814f25ae106c0309034805b00b4032c3391a3100b636d867f0dc61c1c37086eb005a03b464180390a5e14b4295806518e60374044865500c2036c64e80f5187e018c040807f18be195c063839f062e343c37280991a42344c1ef84fb1a3103d603286e30e320be468c86b709ea03b46418331089a10ac690851b0845036e63980ed1856046409d8067187e03d462f40658dc200b40768c83007230ac297852d01fa036c0728655193a019c0328c5f05f630fa076c109020a03b46158411042d0dfe0328c3e86e70cc4226434b82ca3412198c33118e6045468c43319c26320c0888d188637060c18d82e31f290c6e0cc8041019a36cc0a981a91ce50bfe7398e370306371a149cf951d6a060c70b414ba722052c0ab8f2485230a44149816d02e235c417d8dd68527263c17d8db285233cec7498d8903060bec6fb41a9a05e013e0d4837b009e1adc1488e45009e01046be815305c63bc2027c1a900820a4c70981ab05f6013c13e4293808206a406082fb05fd0a460d4804105220a4c17fc37b03550a4e14881a9042a1e3c020829302820b8c532429394c635c2148c6b703520bec148827d0182013e02781088523384c35b80c08353188c31081a8848314140bec24102fa05e46eb42419bd2060c740404f809e090400a80c1087e10ec88091f7095218841ec42418082013c0d381ab01822534311821482f74bcc43d87b502f636040a98e48809f423c0d39101224a013c21f880d042a188414384ee809f00540d384250c221c54027871d0dda0b9c87b8331052209043b6839f2175090625484e1064d06a63538ca2834f4d3c00a861f080a47841f8837b0952286c2b9410f87a2187c1bd8215224a1c548639052808300541bf810f11d2090413288cb04da159c30281a70082043c474824104ca079c00a87a5119609b41698567125e165c302938708fa139c04e891f0aa6245426787cd11b5010608788e9048209940f380150f4a232c13682d305261b4c3a18567125e165c302938708fa06a444d81190d4e19249a680211212245447d85b306ae01043b985cd1259090600a901d06fd06a60d489330b9e06a4499810f11d20794465826d0ace181400a87a5125e0b4c14986d30d5e46740d3c90907a2430c32489150956247c25d88da821f24bc2b388db034e226c17f810f119647bc325877712661abc9b383e90c920b648ce8908821f0bfc0d3889b0c4624bc00a856706ea119c13888cb054e043c89282f903a6) (ReplayFast.packedGroup 6 0x4a4172823c82ab0b8c11280a701fa110c2ac804d010636947ac81af1f1d029e3ae8803034a177445b40738332005417186a10166054c840863b243a07ec05585850b1e07e4030801d079e103c039409f802a0b8c173809f047e01840a9863b014d05060f089c51d3e04dc10189570b3e05547b541379ee63ab41428f6681b70b7406d409f847e4554059863b14bd01ce09b8a0c8073020415282e703d201cc2ea81f5002a0924030823f007203f400f81d5049e16341bd408185ce020403982070491020643387e505ce02040cc80c7013e092482b819b0281020643382e700e60154438824880e70b9c063819900e602040e7865703e63fc40964081818e066417381e9203a005415281f5047e018428d803910a20204404803080731d744018039034901ce0638199013e0b9c0f4901d002a49bc123820700e608fc0fe81f50a360204018862106f244d411340819dd235ec7718ef10102080c4cc41fd825a0de432b409f85ce15f493a8207018e004c04f886710e1027e1739275018e06642bd857503ea018428d81fd26c20d6c04f41fd8fce0f220f4c1e9045d07d60fa81e904be07f410780c70026087c117c2250e9a0324125421f80d20c543bf855926f107d60fe8015054a08fc17381f5043e02ac97b91cf00360754124421f85ce03f4074801f03aa0924063805f083507f643e837b0ffd07d617381fd0b1a07d41bd92f70155081e173926903a207540f981fd849e031c1ad41ed810a07b484080cd25be49a40de81e58ab6004a0f1c15b01f107765f58be90c9a2f6a0a9d02f09fd03268288557204d02d605a8bb3095a2ea205ac4b5095e2f42031c58b0b020b941e4405b80b649a4649806305f635cc75e8085016a38f40a9812f037609ec75140b5a05e00fa031c06305ce20b2042d2690d65018e75e8eb1007e049c1478ddd105a0774042806280b700fc1738e9b1d8e20b40b980c923063b4432484e109ae016a042c03f1d7a081c6b98403239e20b2031c0b5205e4bdc71e8d7302a6018c33a80851d5219cc36c82c104f649bc75141dd9d6240bc71e81dd26e23b1c6ee823703fa02d435b84f506ca040c094832f1d9a096c1f141dd9bba3ac476382371d7a35cc3a68153240e09920e9cf931d7a060470e41179d72177475640b9861a16ac8c5839b068e1522032c065000a266c83d4065924a454c493811722a6249c4928899000a187c80e8265025e0dec15d842326e60c344904005894e126c0028927094201043288924800b02e409786050c3207742508041094e11f40f180650ede1c84002891d07fe1d3c2b6925f11c100160ee81e308fa001405c812f114a1a7c25380650eea1aec302862306ea09a4138870b1272074c0d982f9050203dc89241e3817204bc00284a1008211f489c83e9218e174c10f85a523de078c3bb8651121a1c2449d40b9800a07742508041094e2514451913912820fa486385b70ba6166c0f18257127a243c99883db0eaa177a002c4a1008202e414184ad07fe129c00288f11146079423e871111bd02e6253800511e2228c0f281dd128a187c250837504d208fc478804108fa02e41e88351121d02e685a868f23e9001600284a1008211f4117821e800b02e40ee84a708fa23cc47183511122230c15d91ef05961ddc00283f70b9d08be0f282b50966048480f82770532196c2f38779074d02e625080410172087e32888a0817302e446a847d094201040ee8007043e180c15a83a70ede1c848058276843f419449c40b9800e1284020847d0172169c47540b98942001c23e8603008202e413283e103c60ad413782cd0659077631c84a10082129c0bc40078aae001a097c12f002a23420e6c0a1002104be0e6812f11a5073630f88cf20ca0084462801511a2194402081c589420b1c1bd8176838324040108940833b26c49148e0682eb09bc0f385c5039215349bd828d0e8e05d432e417b8c3621da0bcc4f5110905de02e83ea82c326dc4e9414b8296273a0acc353070905063f2847080f712c403d413f8646201a09dc62308cd04562ce853a822318542b040fb88c2105a06ec0dd116e19444b089fa81eb299c535865114d903b65018ac281c31a740f040dd95ae0b4c4ff40db85be27fc15e8880816744fc05940c38f4a26fc442864f138d02f616782d903dd02ee328864f002a2da205cc041002a4074442400380063e5205bc403076902ce1518273020902c60e286448157221c3da40a782f61fac0ac888681330a4c17f81531b6635440c18d70812b09941e082d911a9020e45b8053812a02ca018c03100a62062040cef10c7e3bda03fc99513ad000e7c88f8f1cce3e347c5811505d6000a033ccaf0c3a188c31088190c3e00c432589af1a55000600092e300d2473c1b28067043e087417d92b5213e187c3108caf1a5633946818231073e077c040807f02460f142768d4109ea030c19983df210a097203fc6230c42187c03f80308103000417d8caf106a188c31088190c3e00c484f808109b61934353408180020bec3118caf0c42187c857803080ff18fc6a440678002473c97185b3018a0bec84f887d033216a4184923080a7192c04d4027939a192c4e5400180fe4f4404080ab1dda01fc04c80a71dce3bf41198e131d120a140ee8d810176031c0cc9361073e00040138f0a807317744d940279c26)))) (q (q (q (ReplayFast.packedGroup 6 0x35689c8645218e174c06d925501aa1cfc32c93db001e2b8206dc2bd0c0a07842cb842509d6036c0538aea81b7078430f80db0e4e1ddc9f193db038a2b7a06dc743057a18142cb80a70ee62bea06ad1390ba6431c576877316090336187853e819306cc37486bb12e5031e1ba84ec8187156c02a40b7802a2512059c7350d1e496a058c2d902e902ae8d08000814f122408e905905e9027e161820e81330e1c420407f85a601fa04ac4d907c9020e1a883ff0841020626286130c2a0cac313807480ff01fc3698727094501fe0f381f080f3031c32b87d680eb09bc16783ff26ee118c1ff937480db072c2dc406b891a29a2002c0050951018e1c5846d044d0186020805f802a05e2026c2e50252250c0108902805f0134017899d048500ce00a823e805f065c11d8015009a00cc0cb82e305ce1f9c8958109050600bc61289bf09a22052026c2e3032e0b9c01981ed016e49a40598015051e0154103935102a606ec02688ab23be0a4c12a816103c6134424f404d80c60a92019c19705c60b9c019804d00be192c03088ab11c20b3c47982a5040e018e0f981ce80c30134019832305c60b9c8a690c700c249a490e901d03aa195c13282590c5616ba030d01d0129017e019805f11ba0b642e7405f92860b7446e404d802a01348a693f7218e1364487891b127a464c493404d806600544a282dd11bd00ce19180150cce065c17384f5006601347d88f870bba2502026c04d1f5e017c3f38fa90846384c38a8ec3085e246a026c9410bba017c3f38f811f060dac14a86e7092500ce333832305c60184019862b009a1774814403385c60c8c33380610c4a065c1738f870bba1f9c02f83231a5600cc1ca82fb05920e4c486403386463e4c47f80330122488c0369081137d013617183230cce0184315866705c613d446e806311de013426c84d512860424925853680c73e4405981531d6a104c03a8e6680c33e3c3158fb0809b0a3c09690291f1e3bc42ee8434808b12cc22c91fd13f9008e0119270807326b45bb402782fa06140c3817f1b9d000e171804d0006100c9b881030d6e03340358337004e0c242d9917f20221ad409680450541009e02680030d6e04a49b8400380c6013481782e3002a00e489f80790c8a000c041809880070134817800321ee01840bb805480070b8c026902f00c6005401c913f00f2191417381ed0186081c01383cb0006111c017807f0192065c02f407f946a2ea438f8bea8007111c01780030b5e28e416e89f680f3013417182e7014e02141718027009a40bc03c91390b0a0a842ff80b1227e107423487150e7501e61718207013e00e403c804d205e01fa03cc04d227e005403182e305ce066487b807912ce02aa03fc055064605da013c04d0fca0b8c1738027044a07b443381bd0b5a18d43ef4027804e1f9c06a819700c6013417182e70102219c03f80150c8a08fc01c913f03a202aa03fc2e3010201fc02688670376009c3f380d5032e018c8178039227e22dc70b8f8f04aa3ad4280831a8103009c3f38197009a0b8c17392690c8a06ec06d8015040e020489f81e1026e3a7c4e282031392277432689da81b7009c3f380d5032e0326171864500c6013481782e7002a081c01c913f0156030e04c80db136d02ae47a869d0b5e030c09b4027809a0b8c17380a7010a009a053c7e5025a4c7423781cd042d009e3f38197013e0b8c01c8015009a40bc1739269040e06ec0138967014e005406a819700ba02ac03c402785c649a40dd8197227e005406a805d205e029c05580e100f223d409b8257004d02ae86391390aba15d42e983b9064e151a053c7e50336005409f84690e1e1cec202870b083e0c7ca03854107fa13ba04fc04d227e0b8c01c801500c640bc1738081013e029c934820703760a2c0a040a790ce3f4c0e881bb0281027e00a808103c208943a692352272271404289b31fa6265c9794081a2aa02144df4063809a1f9417182fb01024972026c04d019a1adc00a834900be1f9c04f82fb00d24b8c84f896500c600743b8409f809a033402f834905c61adc173809f014e44e47bc922f0942398a053c2e70156092404f804d019a1f9c1a4801505c60ed4053823f137e0b5445e8f7906fa0f3440f80c31f0a3e0c1d18e0e8187177471082351ed9029e1a482e3010634248148f8f042a177405340ab809a033408182e305ce067c438409f809a040c04f855b20a1027e02680cd0fce017c1a4801502060b8c1da86b705ce092404f80ab035e020c00183230d5502ae124823f05aa22f4110855b037a006c048917f006225fc775409f809a033402f834902061adc32291390ab60c8c2c181bd00361dc2039c249062a092a026c09f002a0b8c1738153009a08fc3a680732272065c061404d85c600e417182e701fa013407480e702a6384c03980c701aa029c2ee8d17042d029e45b8a64813f01cc06a80c705c600e400a82e7013e06943ae80a70bba1a843a980b3040e07840dd88a7138a3a7c1018956813f027c3a980b314be455204fc23f117a08943a6923522720b543e3407385c600e400a82e70332004c0aa80c9035e01cc04f874d0ea644e445e89bf05aa1f1c98b92290bba0b945264073802605540d782e300720b9c03980ab00c2029a0d7c0fd0ab6494a0aac19900260b8c01c801505ce089404f807302aa) (ReplayFast.packedGroup 6 0xffc28689248087182c138857f05a24e543c287830e861dcc12e8557008621ac1ff850d04ed049603a806081670b449f3906680eb095c03a901d04ca08c4074827080eb0494059807524aa0666328804080eb095c80e826503ce04940598613059e186c097860523f6003403a86510da6248c02085cd111610cc1fc89068167407412b8265016606640208649097202cc0f3857f038202749f287cc8333095c13280b309b21924219832e8167079c167826f016504960928246816709dc15a84c501661dac3e6834f06a2066404b825b0afe1ab402041258b9e0494118c0d7008104960748256820f0e7c1189363020e4684914812484af0964020826704ae23ba133c0d711e509661f0845c84af192c22e41998daa1a4c32d86d1218a1eb494b850b0331076616c81010972505c8564199820212e40c441699e2e3a840b48e00822310f415640d7a03a45340cc914d27ee431c06b81e124aa0ccc322832317ca0cc412b8267260a05dc0ec848904b228b451a89ed27c60ffc135865b0221099e0f08331116e0ccc0bb812d0912026c77e425785ce035c0f080d704ae431c9fb914d116e03bc92a826721164bbc0ae817684cf42ac09680c084af191419184d9218e4fdc8a681e102ee0b8489c8585243a0a84387902f143a00420bbc90d12762464043826481af191492a9139064615d419b817705ce149c06b801304ce0b0c802855b07de11920bbc337227216143228323229a06640bb8527020a0ce405480c1205e4c34094873104ca008412b8892867305dc436833682ef19141918055088605da19bd3f7066e4954096914d033214d219bd255025a45349fb81990c8a1474173810914bd06660cc922901dd0cd64928247090a23fa082d13f27a60412199cbd1147a2ecc0438bfc866307ec0f081f103ea021c0e7432f84ba021c2bf432d8972064c241408783921714043432b980612cc60a40b5816a2fc43b38bda859b0b340f8864d14b1052665981488653000c0174327868e149a0c1c1830b1100e625e84bf007100de01b888885e30bc45dd43218e72140c4ba431f86be14cc77b40158c2a47aa002c0150009057e00a815e83bb00540ee42d5802a0b52029c01500a5014600a805081db00540764031802a00c218ec0151031038600a80e081bb005406e40f5802a03d20e0c01503810c6e00a87f280b3005402c4319802a309218bc01511790c4600a881e861f00544c64309802a0f5a182c0150e650bfe00a89c685fb00544fc42f9802a26da17ac01526bd0bce00a89be85e3005431742eb802a23d216fc01511cd0b3600a88ec8597005434e42c9802a0bc2162c0150f4908b600a822c858300541d442bb802a294a15ac015263d0a8e00a9154853300548974295802a3082149c01516250a3600a8af6850b005451b4281802a2eaa13dc015152d09e600a8c1284ef00544934271802a237a12ec0151279096e00a8900848f00544a04243802a2d2a11fc015158108f600a8b08846f00546074235802a305a119c01513fd08be00a8af0844f00545aa4225802a2f72110c0151779087e00a8a48841f00545e24207802a28ba101c01517cd07f600a8bec83f700545f441f9802a2c5a0fbc015183907d600a8bc683e3005452b41ed802a2f2a0f4c01513bd075600a8b6483a3005460241cf802a308a0e6c0150595072e00a8a6c837b005456241af802a2aaa0c0c015173d05fe00a8ae682cf00545cd4165802a276a052c0150b69010e00a8936802f010c0fb81c7210e0d841b18273002d028675c8f8f0302386200cc01902ca02840b9817f1dad028679281671de100664a3827d05f6006400a82a5047e097c179401984fa0c844a3827d0346477c052801901420dd408541659f2a3bdc0b28f2e835b00544f989be834b09f441c80be833f00741f24143833e326c0a18c36833f04e40a78c32811f37f40478def1c262802033c7e500cd06668ae92290a4d05f68f08012800300040474179802a30020bac0151851007600a84db003a44048c68e1323c21c541638326815b260c00a898502ea05e44be80ad24aa25ea056c015015a2614244888e815b00544c280ad130e192c4c140ad911e05e44be925512f6047480e894902fa10cc4c0819912f20bd43938703015a430c4bb419982f24fdc4be417d802a40744a4897b023a05e44be84df003a13744bb80ab12f202742e58def0f864b341888313255e26020bcc015130a19444c141758c96261a0b0c01502c2305c25c8bec82c3005425f84d117b9056613a92db042d05569fd89dc828347e46fb413f89c240ea09bc6d5020212e408d8193245903a6328864d00162c6431280e917924ef40bc40e98ca219340058b19059a189407682b104de334c60191fb0daa1a4c27a835d01d211f427c850f1fe607747fb92ea81d31944326800b16320b3431280ed056209bc6698c03020609e2005c65103c20b4c0ba813f275a06b4074820b0aae2e642d1848b001503a609f8605056219440f0826f05a647ec36886bb04fe03dc0f38175026e12ac07490c70aba2ff41a28328827f0b4c32881e102ea00ec89c4137886619440f090c317864ef449d410399aa168c8ca8ba081d3120432140e78f1205641cc40db802a036c92a8b0881b7036c92a8a6681b707842cb901d24aa27ec56789610016101c0d4847d0839)) (q (ReplayFast.packedGroup 6 0x2c5168a3514a20c4c06b828f0c3e10e405e838903c100360528093021e407486380d7010600ec5198bd9153a00345794083814a024c89c85d3203a431c06b8a2917722a440068aec8077024c80e80d7218e020c52280a52272043c055803b05621814136861b0c8a12ac08382d30eae1b4c36886af0e060ec42168427085e04246438760810702ac05285970126186c80e80d70626021c4f4826d0c0a020c51d80d701260a3c08791390ba64074863861f087213dc05e838901b5020e3078082810f024c147810f01ae4d9c04380da8157407486380d7148e30340438b06814b043c06b93670c8a024c147810f2272174c255901d218e035c19880bd014a02ac14282bb043e081c08083db02123b041d08ec2815702ac14780b1041e4ef400a40a58c3608f4146822f052608cc0e5810703ce1454364840706ee05fc08c849b1fc1024e08791390ba616dc32284ab203a431c06b8093014a0354146822f060a0a4c119809d06264bb41d740d5821e44e42e9901d218e035c06a80ab043d035608791390ba64074863861f01aa0a1415d810104ca064c21c84f700063a5206ad01d218e043c89c85d30c8a075c25582d901aa080c14081c9013a067206ac2d90202035413d811f041d035608082d9013a021c192825d03260634348800f0e06471c0b340ab844a08840438236812702940498651021e44e42e9901d218e03540f08177091e44e42e9810f218e191480e81e102ee0a2c00b80ab2116000c41640d58126194408791390ba6407486381ef064a2cc406e8b3e8127043c89c85d3203a431c06b80a5012607bc1928b39165a021c567409381ae043c89c85d3203a431c02080d5012629145ec8bb905b2040404e804f2342422c6eb409381ae043c322804101aa407486381d701c644e42e980e113d20af407a84692116024c0d4841c81eb043c89c858501ae421c02793890125038616c81c9009e0b648d0908b078e381c04e8ba681ab2bcc06a80f481bb021c0f040a5821e035c9b340a181260b4407081fd05b2099c0508061081a40ec052844505c204fc311800306f6077440b80c105160bec19f8874814b0a940a980030e9247fc4cf40a181c207f416882d904ce024c0ff84ef014605f2049c04505a202840fe8093014a10c45ef40a58d121cec03a860501c2040475f82e1058601849828eb30006068c0dd832d1d4a2fd44e68205014d024e05080e103fa01d413580450c0a0b4416c8267059e018406e865117be040404984f101c602949ed800f172502960f9837901461dd435d8003002609fc8ff910501ee107c18580a48127002408c843d172608b400191ff012627344c5825b0fa5037603080e1182a2fac0f1817b0326123c06e80090cfa3afc21e812725f604c206ec40709e20a2c1ae81c708aa3af2050c64526ce407405e91390ba6160c863804501ba194405080410bba058490e92691a5211a4817837082c30b8489c85d3203a187c171837b01524ad48d086a481bb02f40f0828b05b205dc0e38a47091e46840df82e303a502863229367203a02f407191390ba6160c2c2861f008a19440e88041243a0a8469480032342004417480dd01410116022861f0c8a44e480e85d3017a05840d9936703a248748e891a10142498411d41d1817a042417180e303a2030411ac29d042d06fe17680c10a1214c20d9c045203a44e42e98161017a161430f81b305c604140df81d1a2ba468416d41bf856a03020d9d1390ba6161480e8645243a0a848d0913f0bfe028493090390889058618282d903e2087c1ed820681bb0bdc93c404585a203840fe82d904ce08d406e81d1096605d4030930503260bf408e800323fe07a402282df0e1606cc0df8f191e363c5476983dd080a1cea06ec061000608d406e81ed097a01840c981f30496041418d903b02c10c6e11a817503da0f6c07184f1088a0c6c16d833f01810c6e31182b5853a0dd2125d1ff054a0ba479784690e59037611a80610326028c06e91ff03d2092c17082a5080240bc3a482b484970d742eb80a303e6188c1258545020a297417d831b02f61384507431b91523a3a06ec00300c102f605e80dc85a30b74166c63901c10ad679784fd1e550a5606b812485070b7416c895882d73afc7ca816b1e5d04d66688cb3026a31420d9c29503d206cc0de4267859a292a05dcb5701762d9a131c2630c9e19340ea41dd88d226ea0b0c0e102f6099c74e867d02c219440ee426783260182131c823044d096e0b98d7484b303ac588423188be0caa0fec94d1366038416780ba82f7038408081dd12de19440fe4155858a0c6432782f282630a748eb81dd02023b246ba82dd02a902ce9fe80b280eb01d418d412586520ba2051c26301461512057c405015e1052061c4a1232a13cc061852281db145c0988a7481672fac2678bc880eb03b4328864f0379005600a828280870b840a54015824a01d40178075002a250c021802101030d64481404380ea005412b88e1016e3fc40408928802b01d412b805f0082010c00a8271074a3fc413b401580ea010c02f8041002a15640bd802f016505ee1f68012816701d402f83fb0081005632588dd00ea010c02f8041127604bc2e080150f0620aa00ac01507fe3fc4492404380ea017c0208257025e010c325920b0c0a237448680b305a24e542b7878302f6) (ReplayFast.packedGroup 6 0x45ec54f40258996157c2b18368804700fc0f082dd000e122408e8a9f0fc6113c4f685c10d06028c1ad8aba801f4634892847d093100265d08005183d001e0168009092a26ec8178009005a001c24a8016801300b42038007004a002c007847505160022007c02d000e049c0058407051e056c31081e1001e0aa422a829f002200f4173908f06f64dc420f899b010a0c1c011828b0592157410082550ba20a0a01ec007005a101c22a81e1004a422c005828f02b6188401e828b02d6006c16e8ec905223cec080814d123100f64cd802c800f002c003802d1fe2078402c81010c2626cc012803f007a2d9c1378289008e1b0a01ec1e100b2040430989b3007a2cc43a2878321c64714144403d804a02cc0f080590202184c4d9803f04de01541448a95056200f202ac1e1004a015401f4059800e00b401281e1007e2cfc5f58ff1175201563a28781008f3f9c31b8014800f020c0f089b3004a00fc0038beb182a005409b8636800f0784012803f000e2f6c0808015056e046c1e9403d8d86438c7f3878320ce15ac5a8402d83c200f460182dd004a03e45e881010c2600b45fe804710c900b60168bf100b2156402a806385ca0fea02cc1e1007a300c16e802517a204043098bb30e8a011e3c190e3051209ac554403d805a035c5f8402d807e19340058c02804b002c0128c03007e19345f88329033d009601680b1004900b60f0802d05e600f41548269001626cc01284e10ce200fc60a8ba117922d9c0818943091e064c15b811b21964a8c36980f70dee11fc892403d855209a400589b3004a13842558671081a00fc02387830f02438c08a803d0aae16c4365404796a219342e382f0807b00fc3268c08805b188424d83f0804b3f7400fd0931c2610f4510401b807e47a44a1401385860fd2003c64d007d00162d5820b061a011c0168007000a06e4009849b094202d400f840b0812009401e81eb01160e5c1a3927b01be152c161801a803f00b450d401b802a04b427589748027082c0dc824522e50016016830d000a12842114005808e001c00983570b06162c10581bb034200b418685ab084602d400f8005057e0a8c03184eb141a4c140e64013841606ec00f801b000e00b4023830d0b5602e424d8005016a4b34275855b0026473c97b810b0435004e1cb80df12e9001e18685ab0ab6001c0098355011a4d22016c02d000e06c40f2402d808e082c8ca802d016a076c428402d808e465401681db01fa039413a813b0c3e0054274809b1965011e02386232345011e8c78405061a082c8929195231a384c4ae81590e2a12ac30f802d025a13bc0d883c52596315201fc24700f605d40fc803f07a207d402382d90155011e02c8179014a0c3c104872b0d2a09e40c9811d008e062c04e80aba03a07c203dc24700f60754052805904f2011c0bc803f023a064c06a82dd05361a4c05540d5814a0b3203dc0a504f201640bc82d700f502ae0c480ff015602c614582a68157424c01f40a5807e027e00e809781ae0ca41f2404780b205e401f84c90996011a02cc03f00b2025c13c93f702ea134c055409780b200fc25f84bd008f011c0ba4059807e02c427081f500b205d42e381e1202a029404b82dd02321e047f380d503a9025e02c8175007e02c427081f50b8e078480a87870d261e1437b82dd0c1a029408c84d504f2091c0c98551031607c404b809f001e060204fc279200e027c0b240a5816202941458016814b01640ba803f016213840fa85c703c240543c08fe703aa0b5c05280d585e646ba052c0a503a902c602c8175007e103405881f503c219c416e827901aa11ec1ab89d106123eca06ac11900b205d405881f50b8e078480a87870d2600fc338827905ba091c0c9818901fe40ea058c03f1fde155401f4059807e138c8b681f103c20b64324934d195a07d2023c3d103e900fe0fc803f001605d201fc2dd03f6134411f826b007e073c02c88650f061e1c8718693215a1f140e181f10162036c06a81d5008e091a06ac27905ba1344080824703263fd40c68119012e0a941708248807f07ec11f826b05ba1344080861301ba07c490f80d50f0a1e0c3c0878707fe1aa48718fe70d2605e485680db04f2091c93b8193007e07540c681d902ca0a8c00782390422060201fc4d10c26487c3c08fe705ba49dc0ea82c3007d03760fd823f04d60b74080861301ba0a242ab81f705ba1b1c87190d50f0614f49ca816503ea09841ad40dd847e09ac16e81c3215a1b0c8718fe70f064e540fa835b0146075493b824681b709ac16e81010c263fc40fa90e50e89035613584d10c2e184c90f878321c627943e281f70aae073a05dc4d101aa3fd2058c179048e02c405d81f081ab1a1434685690ae102ee16e81fb07fe13443098247023a1c8c0fa83a503aa188c08080a301761a141ad80588177091c0c8819304f203bc1ac84390302121c76340b185ba05e40fd83ff09a2184c08e872303ea17243f18685061e121c0c89197030100fe0588119007e0a2c0db40b189a2184c90f87870d26172416e81010d0a063c0c9809d04f202ae7f881f4814b046c1234087814a021c70f816f1f2902967928df5030e3cba049c2e701dd015e173832700ad021e0b993688107098c05d403b89b60f92006c03f064606da005d1390ba6043c86384f7203a029400686510126))) (q (q (ReplayFast.packedGroup 6 0x4400f80d7000e188401f83fb064603441f3809127a20942003c0190956001c0e682190446007c06b80230056160c1de80488047006417d80050036007c19184ab000e073400c821d002214e4709820c803f0064008801f1c26002c01182fb0181008e25585f90c42165401f8445078a315200fc00b003212ac00381cd0432088c00f80230b2a06d4278402380324a44892401f800a12ac003801b039a006410e80110a72007c31082fb042a083200fc22310b60e041c7808d224a165427584ed0ba603ea00cc0230032004413e4019808e006c0088031003e0cf41708019019612ac01a8108808f004402380110436008e2558022806300447098031008f007c25581a28063004470980c08047004400f80c1042a007c008801b0bf2187c310814301b2019c01f83230b2a216c62a8445050e384c439401f800e004400d80230bf2187c310814300ce04d401f83bf064616541e284451c26007a011c011003600c40118974806300c40034039829e04e40ca40318022006c01c83b7006200ec023404998b200fa023c01107f500e6191803185c2006c0088031000a0dec43a4031868e208200fc2e1003321d400240078022006400d801f00723b5c797811b0646001c018833d1c2603b4382803ba7a2048a018c01b0022006401c8cbf0062085407640398022006400d819300720cf401d80310266058c65082148063031417d92b500d20c54129861f0062328201dc01f0022006400d831f01da0c8c17d80070236328201cc0110032384c177401f8022006400d87b10ffe21f470982fb01d90066002801b0556004400c801f007200ec18884c9029200fc02382c5035a49f480e872716be0c5a023c01b0022006401d82ab003e00e418884c90292035c01fc4ef003a13ca01dc0110076018c0aa403b80360aac0088019003e187c1e182c506f601243ff835510b500e601c8969035d00e615e82af0485007e08d811d063a0af453b40198556188400d8019003e139404a8311058a0f6c1bd87490ffe01ac09e401f80320aac00d801f0f620c8c0aa401f8066006c01c8311003e027418b825f02aa188417d80190556006c19187ff1c26083420380990835007e31082fb0032006c00f82c50646023c0a881451bc1007e01c862105f6006c0c9801f035a05146fc806b011d00e600c84d702a9007e00c801b032613d427881ad081a3b6c03589d108f1001e003822680330064310801f005b0bec13e401f84fa4fbc1d9801f0047384c0d1401f8556213483d920f003625d439c8023003e0bd2011c0390956006c42693ef25c2008c15984bd097e00b408d8b34804712ac9f78583109a12f425f81cd0c8e008c0f640398956006c01c80f704264fbc1d98302807312ac01c806f01a20c0a01cc4ab04fa12ac9f783b3064100b60c98ed705ce12ac83d884d27de15ec2c78391045600e46bd402385c2101c42693ef166a01e42c1920701d228c2008c0030035002600480078016001c02a8083000a006c1628075005a165c13686210c0a101c154803b0da242fc3bd93db0c5a2e4c23e8357232a10f483d854307e2302c0cd801109e2032441c807701ce273200fc4ab000e006c011847d0922007c01f843d20120ab41ae84cf16d900fe255801b179a1a2426790c30581007e011847d0956001c0d380551fe6007a011c023007e011a02ac02d17e900fe0d382c5003600b401f4047834e020a011c00700462d1459c84d1099e2d5c3248b2c80470b14003801b00461344005803f956e181400285970c5a1dbc805803ba1962c2a011c4ab179a2a7401190bf0ef64f6c0884023a1962bca003c0230012069c00384ab099213148618ba6800f00241628023034e006c24480050b2e407405e800714f22ce430280a68047008c016c64b0009008e00280830ca22adc4a6801b05fe122408e84570852001c85f84ab0d121dec4ae93db0fb644945c9830d1815006e00280230332006c33880148047005400d86710036008c0978257002a0104466819109c645b48618265038215fc9ab84bd02320dda00dc02304ae005400d93f7005d008e00a802301ae00ec01080810c960d640e040238082002c02f401b8082017c32883d1203a09dc2bf807f04c9003e84a80c280131944002c00b0009001e090800e800b00fc0038005001212240114005800a006a009c623002500960c28182804700144a1400fa03e0a5c2b29020801300144a18023000a001c01f8047000a00fc012800708ae08c408e802303c201d4302917b112a09ac007877721720022012c005004a00b45f54025800e008c0028025007d011e5f58025814e18145614023800a00fc2d1859d00110016011800708ae001419a80250c7200f2002c0250046078430682dd000e132c0029015243e21941148265127634941ad80a300290016012803f0046001c265878120fa011c00288ff225a4544090891904ae07fc18085570c4608541918586808f1e0483e8025007e008c31c8007099600f447f912d22a2048448c825703fe0c8c066403d805e0d62012c0230c720182011c1e105ba001c265803f0912047432693df0ede00948bd8ab3004600b6001819e8047001c01f848903c20b74265811d27be1dbc012917b08ae00b405d819101de019c21c8001004604b2016c007007e12240f082dd099604749ef876f004a) (ReplayFast.packedGroup 5 0x8d400b4041801600fc00783bf0a4d008e00583288027002400182e8801b003404f8012801b004c00680190016057c011803d00e2010444191cf02560394022909d0646149a022c00901de4462020c02300320034009803d00e227aa01ec00b004e13cc1df83fa804700640f9802300aa421a011c0130032422c011802c8043014c1fd400d80420064009800d002e008e02683fa80434ffc009c0090016004c010802305720112011c1bd05ba072a010c0ad05ba07a200cc003001100568e78953001f00640058545007e008a004c0090009003619193fe8013010400a800b119a003c7f893ff064600f4325891d11c20404010800d23a2013402d862b022e0b9c8c280091d69008600588cd001e3fc4010803d0c96240c22b8058807b010400588cd001e3fc429080b704e2014441582dd0f06438c01e812e80b3007c032400f825e0104005800f016e16ec290827110561e0c87182dd007b09ac8b3400f8082002c32588e1025e09ac302891d12520ffc14c88cd007a24e4007890315a61c949938557127d00f6020800b0c96238448e861307fe2334228872515a600f4481404180b2194404f804080b3002c46680070c4602bc0e281c080ab4e24060404d80a60014005804d02520b9432581c080a7007484e851d0646014c008d08b002220b40ab902f0069014e00e909d0a3a0c8c00f930d211601268178730808f3b0c0b68f34805f20b40238034805b0064016402780a6009c06b802f0091014e0018049804e148c0778027804e08543118006804f068c3c78026804b044c0868e9280330064012404781ee11f44dd847d0e7603dc88040358b421272012c0251bae05c47494027804e01b2019c25f1f7500b64c780238af2264200fc2c3000d006e065823a80234f84004c8370045001e008802d0c8a0024174801b000e0024016801f063200cc096825f1f760b5418b871f06220d7401a8e13131e452c25f82c4806b1f940d280bf01d601f4148402d800a0024003812d003611a4016800b205e1cb40a5825f00a500b600482e8804722e4748401f8fca021c409847305f603940674009801200b400f8007025a1f9400d803508d6008c40980f1042d008e00f801b005a011c004824d000e008c0b88dc7028e3542011d13f0045011e023800b03f90026023802d003e0aac003812d003611a400480451e45011e016801f000e006c1fd848d07ca427400e908b0e6100d67919119005606140b98473006323043d4402da05e001a015c4491e45008e01180191321008e0a0824c803f001c3f2883901e6218410b4019804a05cc0c38dd0800f00440038019005a00444a380078032)) (q (ReplayFast.packedGroup 4 0x4e0008009000600340098197205e3c8c97a805d058d004e000809700120074845800f000638a420080230091003e00583290002000c0078015012e002400e908b00a6007c0f984f5001a002c3118013014640bc01f8f2301c64d6417d807306ca20b406980350152093c52189510052009481e8169009637dc88981df006d004e000800f0012000c00f800d080240bc791400f852a015c001c02301dd000600b80010646009a000c00d001e004c001862300120bec0448001007227d2001c00d0012000c0ae400f802e003c0844013802e003412080c105ce147400940178016188c013802b002e0fc4276402b801240140068031000600aa018c009001a013c00189b48057009c0048d110356384c01d80c0804311a4063400d800a0084006800b05d60b64165402180460f9400c800d0c46002410a83fb00a649cc060400d83e60414006400f803a009a006c00f05ce00340498015004e030400b801d0079005600482e700420b9c291400d801e097c002800d0016002432582f90141004e52f8004801f004c155800f03e6041400580a0801f008c0778013003e01049ff8023004e0054004800f00e2096409580e5008a05cc0c28030801f004c00f804127fe008c01380150012003c709802a80830c8c009801d00460424311804101c6) (q (ReplayFast.packedGroup 2 0x40bc31182fb00020a7400280090006003c006800b0f763c8c010824d0bba006c023400f85c2000400680110012003c8eb8273227e40bc0218441005900461708001001a00cc007c0091fda1d02001c00f012e000c0008009003a422c00982e71f7600447f680488023002400f80108027002c009801f0249) (ReplayFast.packedGroup 1 0x70032003c1748001227e000414e80030016188c002802d004240bc01740058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29682 : (runProg 6 (evenMask 217) (s29682,get4 s29682 0) p29682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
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
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h95 h96 h106 h108 h120 h123 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u116 := (R (R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124) u128 128)
  have u84 := (R u116 (R u92 (R u68 Z1016 68) 92) 116)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u124 (R u96 (R u92 Z1427 92) 96) 124)
  have u90 := (R u124 (R u96 (R u92 Z1433 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 Z1439 92) 96) 124)
  have u52 := (R u116 Z2666 116)
  have good : Claims4 f s29682 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4354 u91 91) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1087,(R Z5221 u91 91),Z1087,Z1087⟩,⟨(R u57 Z2097 57),(R Z5833 u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z6950 u95 95),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨Z237,(R Z4718 u120 120),Z237,Z237⟩,⟨Z1313,(R Z5339 u90 90),Z1313,Z1313⟩,⟨Z2351,Z6182,Z2351,Z2351⟩,⟨Z3422,(R Z7179 u95 95),Z3422,Z3422⟩⟩,⟨⟨(R u15 Z512 15),(R Z4847 u78 78),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u106 Z1740 106),(R Z5487 u91 91),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u64 Z2462 64),Z6478,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3683,Z7373,Z3683,Z3683⟩⟩,⟨⟨(R u15 Z722 15),(R Z5097 u91 91),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1959,Z5679,Z1959,Z1959⟩,⟨(R u117 Z2743 117),Z6775,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3882,(R Z7652 u95 95),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4486,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1121,Z5253,Z1121,Z1121⟩,⟨(R (R u106 Z2187 106) u122 122),Z5862,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7003 u95 95),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z310,(R (R Z4764 u78 78) u120 120),Z310,Z310⟩,⟨(R Z1495 u95 95),(R Z5388 u90 90),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u106 Z2385 106),Z6256,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3498,(R Z7206 u95 95),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z615 15),(R Z4877 u78 78),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1805,Z5524,Z1805,Z1805⟩,⟨(R (R Z2501 u108 108) u128 128),Z6557,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3733,(R Z7425 u95 95),Z3733,Z3733⟩⟩,⟨⟨(R u65 Z843 65),Z5136,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1982,(R Z5704 u120 120),Z1982,Z1982⟩,⟨(R u53 Z2760 53),Z6821,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨(R Z4024 u78 78),(R Z7760 u108 108),(R Z4024 u78 78),(R Z4024 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4594,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1155,Z5291,Z1155,Z1155⟩,⟨(R (R Z2236 u108 108) u123 123),Z5990,(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨Z3237,Z7056,Z3237,Z3237⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4784 u78 78) u90 90) u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1521 u32 32),(R (R Z5413 u90 90) u120 120),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2412,(R Z6314 u95 95),Z2412,Z2412⟩,⟨Z3570,(R Z7258 u95 95),Z3570,Z3570⟩⟩,⟨⟨Z660,(R (R Z4899 u78 78) u120 120),Z660,Z660⟩,⟨(R u116 (R u68 Z1854 68) 116),Z5557,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u116 Z2598 116),Z6660,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3787,Z7471,Z3787,Z3787⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5168 u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2014,(R Z5739 u120 120),Z2014,Z2014⟩,⟨(R u53 Z2817 53),Z6886,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z4164,(R Z7834 u108 108),Z4164,Z4164⟩⟩⟩,⟨⟨⟨Z175,Z4652,Z175,Z175⟩,⟨Z1211,(R (R Z5316 u90 90) u91 91),Z1211,Z1211⟩,⟨Z2320,Z6062,Z2320,Z2320⟩,⟨Z3351,(R Z7109 u95 95),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4812 u78 78) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 (R u92 Z1643 92) 96),(R Z5447 u91 91),(R u96 (R u92 Z1643 92) 96),(R u96 (R u92 Z1643 92) 96)⟩,⟨Z2438,Z6378,Z2438,Z2438⟩,⟨Z3632,Z7304,Z3632,Z3632⟩⟩,⟨⟨(R u15 Z706 15),(R Z5077 u90 90),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u117 Z1914 117),Z5579,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2722 53),(R Z6739 u95 95),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3837,Z7549,Z3837,Z3837⟩⟩,⟨⟨Z1023,(R (R Z5193 u90 90) u91 91),Z1023,Z1023⟩,⟨Z2055,(R Z5803 u120 120),Z2055,Z2055⟩,⟨(R u57 Z2914 57),Z6917,(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4366 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1093,Z5227,Z1093,Z1093⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5839 u120 120),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3010 57),(R Z6966 u108 108),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z251,Z4732,Z251,Z251⟩,⟨(R Z1364 u28 28),(R Z5358 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2358,(R Z6198 u95 95),Z2358,Z2358⟩,⟨Z3456,Z7184,Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),(R Z4852 u78 78),(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨(R u106 Z1749 106),(R Z5492 u91 91),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u64 Z2466 64),(R Z6536 u95 95),(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3691,(R Z7383 u108 108),Z3691,Z3691⟩⟩,⟨⟨(R u15 Z728 15),Z5103,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1965,Z5686,Z1965,Z1965⟩,⟨(R u117 Z2748 117),(R Z6784 u95 95),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3886,(R Z7657 u95 95),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4508,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1125,Z5261,Z1125,Z1125⟩,⟨Z2194,(R Z5871 u120 120),Z2194,Z2194⟩,⟨(R u64 Z3171 64),Z7016,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z330,(R (R Z4769 u78 78) u91 91),Z330,Z330⟩,⟨(R Z1499 u95 95),(R (R Z5393 u90 90) u120 120),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2398 u78 78),Z6270,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3531,Z7223,Z3531,Z3531⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4882 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1815,(R Z5528 u120 120),Z1815,Z1815⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6584 u95 95) u108 108),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3739,Z7447,Z3739,Z3739⟩⟩,⟨⟨(R u65 Z854 65),(R Z5144 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1995,(R Z5721 u120 120),Z1995,Z1995⟩,⟨(R u117 Z2784 117),Z6844,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨(R Z4042 u78 78),(R Z7776 u95 95),(R Z4042 u78 78),(R Z4042 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4614,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1176 u95 95),Z5296,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R Z2241 u123 123),Z6006,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R (R Z3263 u95 95) u123 123),Z7064,(R (R Z3263 u95 95) u123 123),(R (R Z3263 u95 95) u123 123)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4791 u78 78) u90 90),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1541 96),(R Z5420 u91 91),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u15 Z2416 15),Z6326,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3578,(R Z7262 u95 95),Z3578,Z3578⟩⟩,⟨⟨Z664,(R Z5058 u91 91),Z664,Z664⟩,⟨Z1871,(R Z5562 u120 120),Z1871,Z1871⟩,⟨Z2613,Z6692,Z2613,Z2613⟩,⟨Z3801,(R Z7479 u108 108),Z3801,Z3801⟩⟩,⟨⟨Z935,(R Z5174 u120 120),Z935,Z935⟩,⟨Z2024,(R Z5749 u120 120),Z2024,Z2024⟩,⟨(R u53 Z2821 53),Z6895,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z4186⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4666,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1235,(R (R Z5322 u90 90) u91 91),Z1235,Z1235⟩,⟨Z2325,Z6090,Z2325,Z2325⟩,⟨Z3357,Z7131,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z422 65),(R Z4819 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z5453 u91 91),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2448,Z6410,Z2448,Z2448⟩,⟨Z3641,Z7333,Z3641,Z3641⟩⟩,⟨⟨(R u15 Z710 15),(R Z5082 u90 90),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1931,Z5586,Z1931,Z1931⟩,⟨(R u53 Z2728 53),Z6745,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3861,Z7574,Z3861,Z3861⟩⟩,⟨⟨(R u117 Z1053 117),(R Z5201 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2060,(R Z5812 u120 120),Z2060,Z2060⟩,⟨(R u57 Z2920 57),(R Z6923 u95 95),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4288 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4402,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1100,(R Z5231 u120 120),Z1100,Z1100⟩,⟨(R u121 Z2125 121),Z5846,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3014 57),Z6976,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4754 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1450,(R Z5366 u90 90),Z1450,Z1450⟩,⟨Z2368,(R Z6214 u108 108),Z2368,Z2368⟩,⟨Z3464,Z7192,Z3464,Z3464⟩⟩,⟨⟨(R u4 Z555 4),(R Z4858 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1765,(R (R Z5499 u91 91) u120 120),Z1765,Z1765⟩,⟨(R u64 Z2471 64),Z6542,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3719,(R Z7389 u108 108),Z3719,Z3719⟩⟩,⟨⟨Z758,Z5109,Z758,Z758⟩,⟨Z1970,Z5691,Z1970,Z1970⟩,⟨(R u117 Z2752 117),Z6790,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨(R (R Z3986 u78 78) u90 90),(R (R Z7736 u95 95) u108 108),(R (R Z3986 u78 78) u90 90),(R (R Z3986 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4524,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1129,Z5267,Z1129,Z1129⟩,⟨Z2207,Z5966,Z2207,Z2207⟩,⟨(R (R Z3205 u122 122) u128 128),Z7031,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4775 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1507,(R Z5398 u90 90),Z1507,Z1507⟩,⟨Z2404,Z6282,Z2404,Z2404⟩,⟨Z3542,Z7234,Z3542,Z3542⟩⟩,⟨⟨(R Z650 u78 78),(R Z4887 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u4 Z1822 4),(R Z5538 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6606,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3763,(R Z7453 u95 95),Z3763,Z3763⟩⟩,⟨⟨Z879,Z5159,Z879,Z879⟩,⟨Z2003,Z5726,Z2003,Z2003⟩,⟨(R u117 Z2788 117),(R Z6852 u95 95),(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨(R Z4126 u90 90),(R Z7783 u95 95),(R Z4126 u90 90),(R Z4126 u90 90)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4622,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1180 u95 95),(R Z5303 u120 120),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R (R Z2266 u42 42) u60 60),Z6020,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u64 Z3278 64),(R Z7073 u95 95),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4797 u78 78) u90 90),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1566,(R Z5425 u91 91),Z1566,Z1566⟩,⟨(R u15 Z2420 15),Z6340,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3593,Z7287,Z3593,Z3593⟩⟩,⟨⟨Z668,Z5065,Z668,Z668⟩,⟨(R u53 Z1885 53),Z5567,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u116 Z2645 116),(R Z6722 u95 95),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3809,Z7502,Z3809,Z3809⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R Z5179 u120 120),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2028,(R Z5792 u120 120),Z2028,Z2028⟩,⟨(R u117 Z2845 117),Z6902,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4220⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4678 u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1279 121),(R Z5328 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2336,Z6110,Z2336,Z2336⟩,⟨Z3376,(R Z7141 u95 95),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z430 65),(R Z4824 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1692 65),(R Z5462 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2452 u79 79),Z6426,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3671,(R Z7353 u95 95),Z3671,Z3671⟩⟩,⟨⟨(R u15 Z714 15),(R Z5087 u90 90),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1942,Z5658,Z1942,Z1942⟩,⟨(R u53 Z2735 53),(R Z6755 u95 95),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3874,(R Z7601 u95 95),Z3874,Z3874⟩⟩,⟨⟨(R u117 Z1062 117),(R Z5207 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2071,(R Z5819 u120 120),Z2071,Z2071⟩,⟨(R u57 Z2927 57),Z6929,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4310 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4418,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1110,Z5249,Z1110,Z1110⟩,⟨(R u106 Z2180 106),(R Z5853 u120 120),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6995,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4760 u78 78),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1472,(R Z5372 u90 90),Z1472,Z1472⟩,⟨Z2377,Z6234,Z2377,Z2377⟩,⟨Z3471,(R Z7197 u108 108),Z3471,Z3471⟩⟩,⟨⟨Z599,(R (R Z4872 u78 78) u120 120),Z599,Z599⟩,⟨Z1789,(R (R Z5505 u91 91) u120 120),Z1789,Z1789⟩,⟨Z2482,(R Z6549 u108 108),Z2482,Z2482⟩,⟨Z3726,Z7407,Z3726,Z3726⟩⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u79 79),Z5114,(R (R (R Z806 u76 76) u78 78) u79 79),(R (R (R Z806 u76 76) u78 78) u79 79)⟩,⟨Z1974,(R Z5698 u120 120),Z1974,Z1974⟩,⟨(R u53 Z2756 53),Z6808,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨(R Z4008 u78 78),Z7751,(R Z4008 u78 78),(R Z4008 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4550,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1141,Z5284,Z1141,Z1141⟩,⟨Z2226,Z5974,Z2226,Z2226⟩,⟨Z3211,Z7047,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z345 4),(R Z4779 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1517,(R Z5407 u90 90),Z1517,Z1517⟩,⟨(R u15 Z2408 15),Z6302,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3550,Z7251,Z3550,Z3550⟩⟩,⟨⟨Z656,(R Z4893 u78 78),Z656,Z656⟩,⟨(R u4 Z1833 4),Z5552,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2560,Z6630,Z2560,Z2560⟩,⟨Z3780,(R Z7457 u95 95),Z3780,Z3780⟩⟩,⟨⟨Z897,Z5164,Z897,Z897⟩,⟨Z2009,Z5733,Z2009,Z2009⟩,⟨(R u53 Z2807 53),Z6871,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z4148,(R Z7823 u108 108),Z4148,Z4148⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4644,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1203 u32 32),(R Z5309 u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2304,Z6042,Z2304,Z2304⟩,⟨Z3331,Z7079,Z3331,Z3331⟩⟩,⟨⟨Z384,(R (R Z4804 u78 78) u91 91),Z384,Z384⟩,⟨(R u15 Z1570 15),(R Z5430 u91 91),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2430,(R Z6366 u95 95),Z2430,Z2430⟩,⟨Z3603,(R Z7298 u95 95),Z3603,Z3603⟩⟩,⟨⟨Z672,Z5072,Z672,Z672⟩,⟨(R u117 Z1907 117),Z5572,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u124 (R u116 Z2700 116) 124),Z6732,(R u124 (R u116 Z2700 116) 124),(R u124 (R u116 Z2700 116) 124)⟩,⟨Z3830,(R Z7522 u95 95),Z3830,Z3830⟩⟩,⟨⟨(R Z969 u91 91),Z5186,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2033,Z5797,Z2033,Z2033⟩,⟨(R u64 Z2867 64),Z6911,(R u64 Z2867 64),(R u64 Z2867 64)⟩,(R Z4240 u120 120)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z4692,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1296,(R Z5333 u90 90),Z1296,Z1296⟩,⟨Z2346,Z6146,Z2346,Z2346⟩,⟨Z3413,Z7167,Z3413,Z3413⟩⟩,⟨⟨Z461,(R Z4841 u78 78),Z461,Z461⟩,⟨Z1712,(R Z5481 u91 91),Z1712,Z1712⟩,⟨(R u64 Z2457 64),Z6456,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3677,(R Z7364 u95 95),Z3677,Z3677⟩⟩,⟨⟨(R u15 Z718 15),(R Z5093 u91 91),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1949,Z5673,Z1949,Z1949⟩,⟨(R u117 Z2739 117),Z6767,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3878,Z7646,Z3878,Z3878⟩⟩,⟨⟨(R u117 Z1069 117),(R Z5214 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2081 u120 120),(R Z5824 u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2940 121),Z6940,(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4338 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4355 u91 91) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1088,Z5223,Z1088,Z1088⟩,⟨(R u57 Z2100 57),(R Z5834 u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2951 57),Z6956,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z248,(R Z4719 u120 120),Z248,Z248⟩,⟨Z1352,(R Z5355 u90 90),Z1352,Z1352⟩,⟨Z2352,Z6193,Z2352,Z2352⟩,⟨Z3427,Z7180,Z3427,Z3427⟩⟩,⟨⟨Z517,(R Z4848 u78 78),Z517,Z517⟩,⟨(R u106 Z1743 106),(R Z5488 u91 91),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2463,Z6480,Z2463,Z2463⟩,⟨Z3684,Z7374,Z3684,Z3684⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z5098 u91 91) u120 120),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1961,Z5680,Z1961,Z1961⟩,⟨(R u117 Z2744 117),Z6776,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3883,(R Z7653 u95 95),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4488,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1122,(R Z5254 u120 120),Z1122,Z1122⟩,⟨(R (R (R u106 Z2188 106) u108 108) u122 122),(R Z5864 u120 120),(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R (R u106 Z2188 106) u108 108) u122 122)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7004 u95 95) u108 108),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z317,(R Z4766 u78 78),Z317,Z317⟩,⟨(R Z1496 u95 95),(R Z5389 u90 90),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u106 Z2386 106),(R Z6260 u95 95),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3500,Z7211,Z3500,Z3500⟩⟩,⟨⟨Z624,(R Z4878 u78 78),Z624,Z624⟩,⟨Z1808,Z5525,Z1808,Z1808⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6570 u95 95),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3735,Z7430,Z3735,Z3735⟩⟩,⟨⟨(R u65 Z845 65),Z5137,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1984,Z5707,Z1984,Z1984⟩,⟨(R u53 Z2761 53),Z6826,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨(R Z4032 u78 78),Z7763,(R Z4032 u78 78),(R Z4032 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4596,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1161,Z5292,Z1161,Z1161⟩,⟨(R (R Z2238 u108 108) u123 123),(R Z5994 u95 95),(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨(R (R (R Z3259 u95 95) u123 123) u128 128),Z7058,(R (R (R Z3259 u95 95) u123 123) u128 128),(R (R (R Z3259 u95 95) u123 123) u128 128)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4785 u78 78) u90 90),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1528 96),(R (R Z5414 u90 90) u120 120),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2413,(R Z6316 u95 95),Z2413,Z2413⟩,⟨Z3574,(R Z7259 u95 95),Z3574,Z3574⟩⟩,⟨⟨Z661,(R (R Z4900 u78 78) u120 120),Z661,Z661⟩,⟨(R u68 Z1857 68),Z5558,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u116 Z2599 116),Z6662,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3789,(R Z7474 u108 108),Z3789,Z3789⟩⟩,⟨⟨Z917,Z5171,Z917,Z917⟩,⟨Z2020,(R Z5743 u120 120),Z2020,Z2020⟩,⟨(R u53 Z2818 53),Z6888,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z4166,Z7837,Z4166,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4656,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1216 96),(R (R Z5318 u90 90) u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2321,(R Z6068 u95 95),Z2321,Z2321⟩,⟨Z3352,Z7114,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z415 65),(R Z4815 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 (R u92 Z1644 92) 96),(R Z5448 u91 91),(R u96 (R u92 Z1644 92) 96),(R u96 (R u92 Z1644 92) 96)⟩,⟨Z2439,(R Z6382 u108 108),Z2439,Z2439⟩,⟨Z3633,Z7310,Z3633,Z3633⟩⟩,⟨⟨(R u15 Z707 15),(R Z5079 u90 90),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u117 Z1917 117),Z5580,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2724 53),Z6740,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3839,Z7554,Z3839,Z3839⟩⟩,⟨⟨(R u53 Z1027 53),(R Z5194 u90 90),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2056,Z5806,Z2056,Z2056⟩,⟨(R u57 Z2916 57),Z6919,(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4266 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4388,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,Z5228,Z1095,Z1095⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5842,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3011 57),Z6967,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z264,(R Z4751 u78 78),Z264,Z264⟩,⟨(R Z1365 u28 28),(R (R Z5359 u90 90) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2362,Z6202,Z2362,Z2362⟩,⟨Z3458,Z7185,Z3458,Z3458⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4854 u78 78),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u106 Z1752 106),(R Z5493 u91 91),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2467,Z6537,Z2467,Z2467⟩,⟨Z3692,Z7384,Z3692,Z3692⟩⟩,⟨⟨(R u15 Z729 15),Z5106,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1966,Z5687,Z1966,Z1966⟩,⟨(R u117 Z2749 117),Z6787,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3889,(R Z7733 u95 95),Z3889,Z3889⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4510,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1126,Z5263,Z1126,Z1126⟩,⟨Z2196,Z5914,Z2196,Z2196⟩,⟨(R u64 Z3174 64),Z7019,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4770 u78 78),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1500,(R Z5395 u90 90),Z1500,Z1500⟩,⟨Z2401,Z6272,Z2401,Z2401⟩,⟨Z3534,Z7224,Z3534,Z3534⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4883 u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1816,Z5531,Z1816,Z1816⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6588 u95 95),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3741,(R Z7448 u108 108),Z3741,Z3741⟩⟩,⟨⟨Z859,Z5146,Z859,Z859⟩,⟨Z1998,Z5723,Z1998,Z1998⟩,⟨(R u117 Z2785 117),Z6845,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨(R Z4044 u78 78),(R Z7778 u95 95),(R Z4044 u78 78),(R Z4044 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4616,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1177 u95 95),Z5297,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R (R Z2263 u42 42) u60 60),(R Z6010 u108 108),(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R u64 Z3266 64),Z7065,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4792 u78 78) u90 90),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1551 u78 78) u90 90),(R Z5422 u91 91),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u15 Z2417 15),(R Z6330 u108 108),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3579,Z7275,Z3579,Z3579⟩⟩,⟨⟨Z665,Z5059,Z665,Z665⟩,⟨(R u53 Z1874 53),Z5564,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2634 u52 52),Z6713,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3803,(R Z7480 u108 108),Z3803,Z3803⟩⟩,⟨⟨Z938,Z5176,Z938,Z938⟩,⟨Z2025,Z5752,Z2025,Z2025⟩,⟨(R u53 Z2822 53),Z6897,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4668,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5323 u90 90) u91 91) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2328,Z6092,Z2328,Z2328⟩,⟨Z3359,Z7133,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z424 65),(R Z4820 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1663 1),(R Z5456 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2449 u79 79),(R Z6414 u95 95),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3642,(R Z7334 u95 95),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z711 15),(R Z5083 u90 90),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1935,Z5654,Z1935,Z1935⟩,⟨(R u53 Z2729 53),Z6748,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3866,Z7593,Z3866,Z3866⟩⟩,⟨⟨(R u117 Z1056 117),(R Z5203 u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2061,(R Z5813 u120 120),Z2061,Z2061⟩,⟨(R u57 Z2921 57),Z6926,(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R Z4298 u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4404,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1101,Z5233,Z1101,Z1101⟩,⟨(R u121 Z2126 121),(R Z5848 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3015 57),(R Z6977 u108 108),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4756 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1469,(R Z5368 u90 90),Z1469,Z1469⟩,⟨(R Z2374 u42 42),Z6220,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3465,(R Z7193 u95 95),Z3465,Z3465⟩⟩,⟨⟨(R u4 Z557 4),(R Z4868 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1782,(R Z5501 u91 91),Z1782,Z1782⟩,⟨Z2472,Z6545,Z2472,Z2472⟩,⟨Z3721,Z7392,Z3721,Z3721⟩⟩,⟨⟨(R u15 Z762 15),Z5110,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1971,Z5692,Z1971,Z1971⟩,⟨Z2753,Z6794,Z2753,Z2753⟩,⟨(R (R Z3988 u78 78) u90 90),(R Z7737 u95 95),(R (R Z3988 u78 78) u90 90),(R (R Z3988 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4528,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1134,Z5278,Z1134,Z1134⟩,⟨Z2212,Z5968,Z2212,Z2212⟩,⟨(R (R Z3206 u122 122) u128 128),Z7038,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4776 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1508,(R (R Z5399 u90 90) u120 120),Z1508,Z1508⟩,⟨(R u15 Z2405 15),Z6284,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3543,Z7235,Z3543,Z3543⟩⟩,⟨⟨Z653,(R Z4888 u78 78),Z653,Z653⟩,⟨(R u4 Z1825 4),Z5540,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6610 u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3775,(R Z7454 u95 95),Z3775,Z3775⟩⟩,⟨⟨Z882,Z5160,Z882,Z882⟩,⟨Z2004,(R Z5728 u120 120),Z2004,Z2004⟩,⟨(R u117 Z2789 117),(R Z6853 u95 95),(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨(R Z4130 u91 91),(R Z7784 u95 95),(R Z4130 u91 91),(R Z4130 u91 91)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4634 u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1181 u95 95),Z5305,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2267 u60 60),Z6034,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u64 (R (R Z3287 u32 32) u60 60) 64),Z7076,(R u64 (R (R Z3287 u32 32) u60 60) 64),(R u64 (R (R Z3287 u32 32) u60 60) 64)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4798 u78 78) u90 90),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u15 Z1567 15),(R Z5426 u91 91),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u15 Z2421 15),Z6350,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3594,Z7293,Z3594,Z3594⟩⟩,⟨⟨Z669,Z5066,Z669,Z669⟩,⟨(R u117 Z1900 117),(R Z5568 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u116 Z2649 116),Z6725,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3823,Z7504,Z3823,Z3823⟩⟩,⟨⟨(R Z966 u84 84),Z5181,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2029,Z5794,Z2029,Z2029⟩,⟨(R u117 Z2846 117),Z6905,(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z4226⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4679 u120 120),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1280 121),(R Z5329 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2342,Z6129,Z2342,Z2342⟩,⟨Z3378,(R Z7142 u95 95),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z431 65),(R Z4825 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1698 65),(R Z5474 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2453 u79 79),(R Z6430 u108 108),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3672,Z7356,Z3672,Z3672⟩⟩,⟨⟨(R u15 Z715 15),(R Z5088 u91 91),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1945,(R Z5659 u120 120),Z1945,Z1945⟩,⟨(R u53 Z2736 53),Z6760,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3875,(R Z7643 u95 95),Z3875,Z3875⟩⟩,⟨⟨(R u117 Z1064 117),(R Z5208 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2077 u120 120),Z5821,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2928 57),Z6934,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4314 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4472,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,Z5250,Z1114,Z1114⟩,⟨(R (R (R u106 Z2183 106) u108 108) u122 122),Z5856,(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R (R u106 Z2183 106) u108 108) u122 122)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6996 u108 108),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z296 15),(R Z4761 u78 78),(R u15 Z296 15),(R u15 Z296 15)⟩,⟨Z1473,(R Z5382 u90 90),Z1473,Z1473⟩,⟨(R u106 Z2379 106),Z6236,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3488,Z7198,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z602 15),(R Z4874 u78 78),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨Z1790,(R Z5508 u91 91),Z1790,Z1790⟩,⟨Z2484,(R Z6550 u108 108),Z2484,Z2484⟩,⟨Z3727,Z7408,Z3727,Z3727⟩⟩,⟨⟨Z811,Z5127,Z811,Z811⟩,⟨Z1975,Z5700,Z1975,Z1975⟩,⟨(R u53 Z2757 53),(R Z6809 u95 95),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨(R Z4016 u78 78),(R Z7754 u108 108),(R Z4016 u78 78),(R Z4016 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4552,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1146,Z5285,Z1146,Z1146⟩,⟨Z2228,Z5981,Z2228,Z2228⟩,⟨(R u64 Z3218 64),(R Z7048 u108 108),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4780 u78 78) u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1518,(R (R Z5408 u90 90) u120 120),Z1518,Z1518⟩,⟨Z2409,Z6309,Z2409,Z2409⟩,⟨Z3566,(R Z7252 u108 108),Z3566,Z3566⟩⟩,⟨⟨Z657,(R (R Z4894 u78 78) u120 120),Z657,Z657⟩,⟨(R u4 Z1836 4),Z5553,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2581 u52 52),(R Z6634 u108 108),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3782,(R Z7458 u95 95),Z3782,Z3782⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5165,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2010,(R Z5734 u120 120),Z2010,Z2010⟩,⟨(R u53 Z2808 53),Z6878,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z4154,(R Z7824 u108 108),Z4154,Z4154⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4646,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1206 u32 32),Z5312,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2316,Z6044,Z2316,Z2316⟩,⟨Z3337,Z7085,Z3337,Z3337⟩⟩,⟨⟨Z387,(R (R Z4806 u78 78) u91 91),Z387,Z387⟩,⟨Z1571,(R Z5443 u91 91),Z1571,Z1571⟩,⟨Z2432,(R Z6368 u95 95),Z2432,Z2432⟩,⟨Z3613,Z7301,Z3613,Z3613⟩⟩,⟨⟨Z675,(R (R Z5073 u90 90) u91 91),Z675,Z675⟩,⟨(R u117 Z1909 117),(R Z5573 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u124 (R u116 Z2706 116) 124),Z6733,(R u124 (R u116 Z2706 116) 124),(R u124 (R u116 Z2706 116) 124)⟩,⟨Z3832,Z7528,Z3832,Z3832⟩⟩,⟨⟨(R u4 Z973 4),(R Z5188 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2038,(R Z5798 u120 120),Z2038,Z2038⟩,⟨Z2869,(R Z6912 u108 108),Z2869,Z2869⟩,Z4246⟩⟩,⟨⟨⟨Z225,(R Z4694 u120 120),Z225,Z225⟩,⟨Z1305,(R Z5335 u90 90),Z1305,Z1305⟩,⟨Z2347,Z6172,Z2347,Z2347⟩,⟨Z3415,Z7173,Z3415,Z3415⟩⟩,⟨⟨(R Z462 u42 42),(R Z4842 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1734 u42 42),(R Z5483 u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2459,(R Z6460 u95 95),Z2459,Z2459⟩,⟨Z3679,(R (R Z7365 u95 95) u108 108),Z3679,Z3679⟩⟩,⟨⟨(R u15 Z719 15),(R Z5094 u91 91),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1950,Z5675,Z1950,Z1950⟩,⟨(R u117 Z2740 117),Z6769,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3879,(R Z7647 u108 108),Z3879,Z3879⟩⟩,⟨⟨Z1070,(R Z5215 u91 91),Z1070,Z1070⟩,⟨(R Z2082 u120 120),Z5827,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2942 121),(R Z6941 u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4342 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4356 u91 91) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1089,Z5224,Z1089,Z1089⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5837,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2953 57),Z6961,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z249,(R Z4720 u120 120),Z249,Z249⟩,⟨Z1358,(R Z5356 u90 90),Z1358,Z1358⟩,⟨Z2356,Z6194,Z2356,Z2356⟩,⟨Z3441,Z7182,Z3441,Z3441⟩⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R Z4850 u78 78),(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨Z1744,(R Z5489 u91 91),Z1744,Z1744⟩,⟨(R u64 Z2464 64),(R Z6533 u95 95),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3686,Z7379,Z3686,Z3686⟩⟩,⟨⟨(R u15 Z724 15),(R Z5100 u91 91),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1962,(R Z5683 u120 120),Z1962,Z1962⟩,⟨(R u117 Z2745 117),Z6781,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3884,(R Z7654 u95 95),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4498 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1123,Z5256,Z1123,Z1123⟩,⟨Z2189,(R Z5865 u120 120),Z2189,Z2189⟩,⟨Z3158,(R Z7005 u95 95),Z3158,Z3158⟩⟩,⟨⟨(R Z328 u79 79),(R Z4767 u78 78),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1497 u95 95),(R Z5390 u90 90),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2388,Z6262,Z2388,Z2388⟩,⟨Z3527,Z7212,Z3527,Z3527⟩⟩,⟨⟨Z644,(R (R Z4879 u78 78) u120 120),Z644,Z644⟩,⟨Z1813,Z5526,Z1813,Z1813⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z6576 u95 95),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3737,(R Z7444 u95 95),Z3737,Z3737⟩⟩,⟨⟨(R u65 Z849 65),Z5141,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1985,Z5717,Z1985,Z1985⟩,⟨(R u53 Z2762 53),(R Z6839 u95 95),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨(R (R Z4034 u78 78) u120 120),(R Z7770 u95 95),(R (R Z4034 u78 78) u120 120),(R (R Z4034 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4606 u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1167,Z5293,Z1167,Z1167⟩,⟨(R (R Z2239 u108 108) u123 123),Z5998,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨(R (R (R Z3260 u95 95) u123 123) u128 128),(R Z7059 u95 95),(R (R (R Z3260 u95 95) u123 123) u128 128),(R (R (R Z3260 u95 95) u123 123) u128 128)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4787 u78 78) u90 90),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1530 96),(R Z5417 u90 90),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u15 Z2414 15),Z6318,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3575,(R (R Z7260 u95 95) u108 108),Z3575,Z3575⟩⟩,⟨⟨Z662,(R Z4903 u78 78),Z662,Z662⟩,⟨(R u116 (R u68 Z1860 68) 116),Z5559,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u116 Z2602 116),Z6664,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3791,Z7475,Z3791,Z3791⟩⟩,⟨⟨Z924,Z5172,Z924,Z924⟩,⟨Z2021,Z5745,Z2021,Z2021⟩,⟨(R u53 Z2819 53),Z6891,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨(R Z4174 u120 120),(R Z7843 u108 108),(R Z4174 u120 120),(R Z4174 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4658 u120 120),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1222 96),(R (R Z5319 u90 90) u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2322,Z6070,Z2322,Z2322⟩,⟨Z3353,Z7115,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z418 65),(R Z4817 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1646 96),(R (R Z5450 u91 91) u120 120),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2441,Z6388,Z2441,Z2441⟩,⟨Z3635,(R Z7323 u95 95),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z708 15),(R Z5080 u90 90),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1924,(R Z5582 u120 120),Z1924,Z1924⟩,⟨(R u53 Z2725 53),Z6742,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3840,Z7561,Z3840,Z3840⟩⟩,⟨⟨(R u53 Z1032 53),(R Z5196 u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2057,(R Z5807 u120 120),Z2057,Z2057⟩,⟨(R u57 Z2917 57),Z6920,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4270 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4390,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1097,Z5229,Z1097,Z1097⟩,⟨(R u121 Z2121 121),(R Z5843 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3012 57),Z6972,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z270,(R (R Z4752 u78 78) u90 90),Z270,Z270⟩,⟨Z1367,(R Z5361 u90 90),Z1367,Z1367⟩,⟨Z2363,Z6206,Z2363,Z2363⟩,⟨Z3462,Z7188,Z3462,Z3462⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4855 u78 78) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u106 Z1755 106),(R (R Z5495 u91 91) u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u64 Z2468 64),Z6538,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3694,Z7385,Z3694,Z3694⟩⟩,⟨⟨(R u15 Z730 15),Z5107,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1967,Z5688,Z1967,Z1967⟩,⟨(R u117 Z2750 117),(R Z6788 u108 108),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨(R Z3982 u78 78),(R Z7734 u95 95),(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4512,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1127,(R Z5264 u120 120),Z1127,Z1127⟩,⟨Z2197,Z5954,Z2197,Z2197⟩,⟨Z3183,Z7024,Z3183,Z3183⟩⟩,⟨⟨(R Z333 u79 79),(R Z4772 u78 78),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1505,(R Z5396 u90 90),Z1505,Z1505⟩,⟨Z2402,(R Z6276 u108 108),Z2402,Z2402⟩,⟨Z3538,Z7228,Z3538,Z3538⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4884 u78 78),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1817,Z5535,Z1817,Z1817⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6592 u95 95),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3746,Z7449,Z3746,Z3746⟩⟩,⟨⟨Z864,Z5147,Z864,Z864⟩,⟨Z2001,Z5724,Z2001,Z2001⟩,⟨(R u117 Z2786 117),(R Z6850 u95 95),(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨(R Z4046 u78 78),(R Z7779 u95 95),(R Z4046 u78 78),(R Z4046 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4618,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1178,(R Z5299 u120 120),Z1178,Z1178⟩,⟨(R Z2264 u42 42),Z6014,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u64 Z3267 64),Z7070,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4794 u78 78) u90 90),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1564,(R Z5423 u91 91),Z1564,Z1564⟩,⟨Z2418,Z6336,Z2418,Z2418⟩,⟨Z3589,Z7279,Z3589,Z3589⟩⟩,⟨⟨Z666,Z5061,Z666,Z666⟩,⟨(R u53 Z1877 53),Z5565,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R Z2635 u52 52),Z6716,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3805,Z7483,Z3805,Z3805⟩⟩,⟨⟨Z940,Z5177,Z940,Z940⟩,⟨Z2026,Z5789,Z2026,Z2026⟩,⟨(R u117 Z2843 117),Z6898,(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4190 u90 90)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4670,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1242 57),(R (R Z5325 u90 90) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2330,Z6106,Z2330,Z2330⟩,⟨Z3373,Z7134,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z427 65),(R Z4821 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1680,(R Z5457 u91 91),Z1680,Z1680⟩,⟨(R Z2450 u79 79),Z6418,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3647,Z7339,Z3647,Z3647⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z5084 u90 90) u120 120),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1937,Z5656,Z1937,Z1937⟩,⟨(R u53 Z2731 53),Z6749,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3868,(R Z7599 u95 95),Z3868,Z3868⟩⟩,⟨⟨(R u117 Z1058 117),(R (R Z5204 u90 90) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2065,Z5816,Z2065,Z2065⟩,⟨(R u57 Z2922 57),(R Z6927 u108 108),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R Z4300 u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4408 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1102,Z5234,Z1102,Z1102⟩,⟨(R u121 Z2128 121),(R Z5849 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6978,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4757 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1470,(R (R Z5369 u90 90) u120 120),Z1470,Z1470⟩,⟨(R u106 Z2375 106),Z6221,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3467,Z7195,Z3467,Z3467⟩⟩,⟨⟨(R u4 Z561 4),(R Z4869 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1787,(R Z5502 u91 91),Z1787,Z1787⟩,⟨(R u64 Z2473 64),Z6546,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3722,Z7401,Z3722,Z3722⟩⟩,⟨⟨(R Z784 u32 32),(R Z5111 u120 120),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1972,(R Z5694 u120 120),Z1972,Z1972⟩,⟨(R u53 Z2754 53),Z6796,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨(R (R Z3992 u78 78) u91 91),(R Z7738 u95 95),(R (R Z3992 u78 78) u91 91),(R (R Z3992 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4538 u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1135,(R Z5281 u120 120),Z1135,Z1135⟩,⟨Z2214,Z5970,Z2214,Z2214⟩,⟨(R (R Z3207 u122 122) u128 128),Z7043,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4777 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1509,(R Z5401 u90 90),Z1509,Z1509⟩,⟨Z2406,Z6294,Z2406,Z2406⟩,⟨Z3546,(R Z7248 u95 95),Z3546,Z3546⟩⟩,⟨⟨Z654,(R (R Z4890 u78 78) u120 120),Z654,Z654⟩,⟨(R u4 Z1827 4),Z5541,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6614,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3776,(R Z7455 u95 95),Z3776,Z3776⟩⟩,⟨⟨Z885,(R Z5161 u120 120),Z885,Z885⟩,⟨Z2007,Z5730,Z2007,Z2007⟩,⟨(R Z2805 u120 120),(R Z6869 u108 108),(R Z2805 u120 120),(R Z2805 u120 120)⟩,⟨Z4134,(R (R Z7788 u95 95) u108 108),Z4134,Z4134⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4636 u120 120),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1182,Z5306,Z1182,Z1182⟩,⟨(R (R Z2268 u42 42) u60 60),Z6036,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨Z3317,(R Z7077 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4799 u78 78) u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1568,(R (R Z5427 u91 91) u120 120),Z1568,Z1568⟩,⟨Z2428,Z6354,Z2428,Z2428⟩,⟨Z3595,Z7295,Z3595,Z3595⟩⟩,⟨⟨Z670,Z5067,Z670,Z670⟩,⟨(R u117 Z1903 117),Z5570,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2665 u123 123),Z6727,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3826,Z7506,Z3826,Z3826⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),Z5182,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2030,Z5795,Z2030,Z2030⟩,⟨(R u117 Z2847 117),Z6907,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z4228⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4686,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5331 u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2344,Z6130,Z2344,Z2344⟩,⟨Z3382,Z7159,Z3382,Z3382⟩⟩,⟨⟨Z436,(R Z4838 u78 78),Z436,Z436⟩,⟨(R u65 Z1700 65),(R (R Z5477 u91 91) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2454,Z6453,Z2454,Z2454⟩,⟨Z3674,Z7358,Z3674,Z3674⟩⟩,⟨⟨(R u15 Z716 15),(R Z5090 u91 91),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1946,Z5661,Z1946,Z1946⟩,⟨(R u117 Z2737 117),Z6761,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3876,Z7644,Z3876,Z3876⟩⟩,⟨⟨(R u117 Z1065 117),(R Z5210 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2079 u120 120),Z5822,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2929 57),Z6936,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4322 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4480,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1116,Z5251,Z1116,Z1116⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),(R Z5858 u120 120),(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6997,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4762 u78 78),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1479,(R Z5383 u90 90),Z1479,Z1479⟩,⟨(R u106 Z2380 106),Z6253,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3489,Z7199,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z603 15),(R Z4875 u78 78),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨Z1791,Z5521,Z1791,Z1791⟩,⟨Z2489,Z6553,Z2489,Z2489⟩,⟨Z3729,(R Z7414 u95 95),Z3729,Z3729⟩⟩,⟨⟨(R u1 Z814 1),Z5131,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1976,Z5701,Z1976,Z1976⟩,⟨(R u53 Z2758 53),Z6819,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨(R Z4022 u78 78),Z7756,(R Z4022 u78 78),(R Z4022 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4590,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1151,(R Z5288 u120 120),Z1151,Z1151⟩,⟨Z2230,Z5982,Z2230,Z2230⟩,⟨(R u64 Z3220 64),Z7049,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4782 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1519,(R Z5410 u90 90),Z1519,Z1519⟩,⟨(R u15 Z2410 15),Z6310,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3568,Z7253,Z3568,Z3568⟩⟩,⟨⟨Z658,(R Z4896 u78 78),Z658,Z658⟩,⟨(R u68 Z1848 68),Z5554,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2582 u52 52),Z6642,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3783,Z7465,Z3783,Z3783⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5166,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2011,Z5736,Z2011,Z2011⟩,⟨(R u53 Z2809 53),Z6884,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z4158,Z7827,Z4158,Z4158⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4648,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1207 u32 32),(R (R Z5313 u90 90) u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2318,Z6054,Z2318,Z2318⟩,⟨Z3339,(R Z7098 u95 95),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4809 u78 78) u91 91) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u15 Z1572 15),(R Z5445 u91 91),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2433,Z6370,Z2433,Z2433⟩,⟨Z3620,(R Z7302 u108 108),Z3620,Z3620⟩⟩,⟨⟨Z676,(R Z5074 u90 90),Z676,Z676⟩,⟨(R u117 Z1911 117),Z5576,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),Z6736,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩,⟨Z3833,(R Z7533 u95 95),Z3833,Z3833⟩⟩,⟨⟨(R u4 Z976 4),(R Z5189 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2044,Z5800,Z2044,Z2044⟩,⟨(R u64 Z2879 64),Z6913,(R u64 Z2879 64),(R u64 Z2879 64)⟩,Z4248⟩⟩,⟨⟨⟨Z228,(R Z4714 u120 120),Z228,Z228⟩,⟨(R Z1310 u28 28),(R (R Z5336 u90 90) u120 120),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2348,Z6174,Z2348,Z2348⟩,⟨Z3417,Z7176,Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4844 u78 78),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R Z1736 u42 42),(R (R Z5484 u91 91) u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u64 Z2460 64),Z6462,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3680,(R Z7366 u95 95),Z3680,Z3680⟩⟩,⟨⟨(R u15 Z720 15),(R Z5095 u91 91),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1951,(R Z5676 u120 120),Z1951,Z1951⟩,⟨(R u117 Z2741 117),(R Z6770 u95 95),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3880,Z7648,Z3880,Z3880⟩⟩,⟨⟨Z1076,(R (R Z5218 u91 91) u120 120),Z1076,Z1076⟩,⟨Z2083,(R Z5828 u120 120),Z2083,Z2083⟩,⟨(R u121 Z2943 121),Z6942,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4344 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4362 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1090,Z5226,Z1090,Z1090⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5838,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2955 57),(R Z6962 u95 95),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z250,Z4730,Z250,Z250⟩,⟨(R Z1363 u28 28),(R Z5357 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2357,(R Z6197 u95 95),Z2357,Z2357⟩,⟨Z3451,(R Z7183 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4851 u78 78),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u106 Z1746 106),(R (R Z5490 u91 91) u120 120),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2465,(R Z6534 u95 95),Z2465,Z2465⟩,⟨Z3690,Z7380,Z3690,Z3690⟩⟩,⟨⟨(R u15 Z725 15),(R Z5101 u91 91),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1963,Z5685,Z1963,Z1963⟩,⟨(R u117 Z2747 117),Z6783,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3885,(R Z7656 u95 95),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4506,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1124,Z5257,Z1124,Z1124⟩,⟨Z2191,Z5868,Z2191,Z2191⟩,⟨(R u64 Z3170 64),(R Z7006 u95 95),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4768 u78 78) u90 90),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1498,(R Z5392 u90 90),Z1498,Z1498⟩,⟨(R u106 Z2391 106),Z6266,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3530,(R Z7218 u95 95),Z3530,Z3530⟩⟩,⟨⟨Z645,(R Z4881 u78 78),Z645,Z645⟩,⟨Z1814,Z5527,Z1814,Z1814⟩,⟨(R (R Z2506 u108 108) u128 128),(R Z6578 u95 95),(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3738,Z7445,Z3738,Z3738⟩⟩,⟨⟨(R u65 Z851 65),Z5142,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1986,Z5718,Z1986,Z1986⟩,⟨(R u53 Z2763 53),Z6842,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨(R (R Z4036 u78 78) u120 120),(R Z7772 u95 95),(R (R Z4036 u78 78) u120 120),(R (R Z4036 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4608 u120 120),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1174,(R Z5294 u120 120),Z1174,Z1174⟩,⟨(R (R Z2240 u108 108) u123 123),Z6002,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨(R (R Z3261 u95 95) u128 128),Z7062,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4788 u78 78) u90 90),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1535,(R Z5419 u91 91),Z1535,Z1535⟩,⟨Z2415,Z6322,Z2415,Z2415⟩,⟨Z3577,(R Z7261 u95 95),Z3577,Z3577⟩⟩,⟨⟨Z663,(R Z5057 u90 90),Z663,Z663⟩,⟨(R u116 (R u68 Z1863 68) 116),Z5561,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R Z2611 u122 122),(R Z6678 u108 108),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3792,Z7476,Z3792,Z3792⟩⟩,⟨⟨Z926,Z5173,Z926,Z926⟩,⟨Z2023,(R Z5748 u120 120),Z2023,Z2023⟩,⟨(R u53 Z2820 53),(R Z6892 u95 95),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z4182⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4660 u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5320 u90 90) u91 91),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2323,Z6078,Z2323,Z2323⟩,⟨Z3355,(R Z7128 u95 95),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z421 65),(R Z4818 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u92 Z1649 92) 96),(R Z5452 u91 91),(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,⟨Z2444,Z6390,Z2444,Z2444⟩,⟨Z3637,Z7328,Z3637,Z3637⟩⟩,⟨⟨(R u15 Z709 15),(R Z5081 u90 90),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1925,(R Z5583 u120 120),Z1925,Z1925⟩,⟨(R u53 Z2726 53),Z6744,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3854,Z7568,Z3854,Z3854⟩⟩,⟨⟨(R u53 Z1038 53),(R Z5200 u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2058,Z5809,Z2058,Z2058⟩,⟨(R u57 Z2918 57),Z6922,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4286 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4392,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1098,Z5230,Z1098,Z1098⟩,⟨(R u121 Z2123 121),Z5845,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3013 57),(R Z6973 u95 95),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4753 u78 78) u91 91),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1447,(R Z5362 u90 90),Z1447,Z1447⟩,⟨Z2364,Z6210,Z2364,Z2364⟩,⟨Z3463,Z7190,Z3463,Z3463⟩⟩,⟨⟨(R u4 Z551 4),(R Z4857 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1761,(R Z5498 u91 91),Z1761,Z1761⟩,⟨(R u64 Z2470 64),Z6541,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3696,(R Z7388 u108 108),Z3696,Z3696⟩⟩,⟨⟨(R u15 Z731 15),Z5108,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1968,(R Z5689 u120 120),Z1968,Z1968⟩,⟨(R u117 Z2751 117),Z6789,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨(R Z3984 u78 78),(R Z7735 u95 95),(R Z3984 u78 78),(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4520,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1128,Z5266,Z1128,Z1128⟩,⟨Z2198,Z5962,Z2198,Z2198⟩,⟨Z3204,(R Z7028 u108 108),Z3204,Z3204⟩⟩,⟨⟨Z334,(R Z4773 u78 78),Z334,Z334⟩,⟨Z1506,(R Z5397 u90 90),Z1506,Z1506⟩,⟨Z2403,Z6280,Z2403,Z2403⟩,⟨Z3540,(R Z7229 u95 95),Z3540,Z3540⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4885 u78 78) u120 120),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1818,Z5537,Z1818,Z1818⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6602,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3756,Z7450,Z3756,Z3756⟩⟩,⟨⟨Z875,Z5158,Z875,Z875⟩,⟨Z2002,Z5725,Z2002,Z2002⟩,⟨(R u117 Z2787 117),(R (R Z6851 u95 95) u108 108),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨(R Z4048 u78 78),(R (R Z7782 u95 95) u108 108),(R Z4048 u78 78),(R Z4048 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4620,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1179 u95 95),Z5302,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R (R Z2265 u42 42) u60 60),Z6018,(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,⟨(R u64 Z3272 64),Z7072,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4795 u78 78) u90 90) u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u15 Z1565 15),(R Z5424 u91 91),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u15 Z2419 15),Z6338,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3591,Z7280,Z3591,Z3591⟩⟩,⟨⟨Z667,Z5064,Z667,Z667⟩,⟨(R u53 Z1879 53),Z5566,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2639,Z6718,Z2639,Z2639⟩,⟨Z3806,Z7491,Z3806,Z3806⟩⟩,⟨⟨Z956,Z5178,Z956,Z956⟩,⟨Z2027,Z5790,Z2027,Z2027⟩,⟨(R u117 Z2844 117),Z6901,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4672,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1248 57),(R (R Z5326 u90 90) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2334,Z6108,Z2334,Z2334⟩,⟨Z3375,(R Z7139 u95 95),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4822 u78 78) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1689 65),(R (R Z5460 u91 91) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2451 u79 79),Z6422,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3651,Z7340,Z3651,Z3651⟩⟩,⟨⟨(R u15 Z713 15),(R Z5086 u90 90),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1939,Z5657,Z1939,Z1939⟩,⟨(R u53 Z2732 53),Z6754,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3873,(R (R Z7600 u95 95) u108 108),Z3873,Z3873⟩⟩,⟨⟨(R u117 Z1059 117),(R Z5206 u90 90),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2067,Z5817,Z2067,Z2067⟩,⟨(R u57 Z2926 57),Z6928,(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4306 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4414,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1108,Z5247,Z1108,Z1108⟩,⟨(R u106 Z2167 106),Z5852,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6992 u95 95),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z281,(R Z4759 u78 78),Z281,Z281⟩,⟨Z1471,(R Z5371 u90 90),Z1471,Z1471⟩,⟨Z2376,Z6222,Z2376,Z2376⟩,⟨Z3470,Z7196,Z3470,Z3470⟩⟩,⟨⟨(R u4 Z564 4),(R Z4870 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1788,(R (R Z5504 u91 91) u120 120),Z1788,Z1788⟩,⟨(R u64 Z2474 64),Z6548,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3725,(R Z7402 u95 95),Z3725,Z3725⟩⟩,⟨⟨(R u96 Z804 96),Z5113,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1973,Z5697,Z1973,Z1973⟩,⟨(R u53 Z2755 53),Z6803,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨(R Z3996 u78 78),(R Z7749 u108 108),(R Z3996 u78 78),(R Z3996 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4546,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1137,Z5283,Z1137,Z1137⟩,⟨Z2215,Z5972,Z2215,Z2215⟩,⟨(R Z3208 u128 128),(R Z7044 u95 95),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4778 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1510,(R Z5402 u90 90),Z1510,Z1510⟩,⟨Z2407,Z6298,Z2407,Z2407⟩,⟨Z3547,Z7250,Z3547,Z3547⟩⟩,⟨⟨Z655,(R Z4892 u78 78),Z655,Z655⟩,⟨(R u4 Z1831 4),Z5551,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6618,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3778,(R (R Z7456 u95 95) u108 108),Z3778,Z3778⟩⟩,⟨⟨Z887,Z5163,Z887,Z887⟩,⟨Z2008,Z5731,Z2008,Z2008⟩,⟨Z2806,Z6870,Z2806,Z2806⟩,⟨Z4142,(R Z7791 u95 95),Z4142,Z4142⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4642,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1186,(R Z5308 u120 120),Z1186,Z1186⟩,⟨Z2295,Z6040,Z2295,Z2295⟩,⟨Z3323,Z7078,Z3323,Z3323⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4802 u78 78) u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u15 Z1569 15),(R Z5429 u91 91),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2429,Z6362,Z2429,Z2429⟩,⟨Z3596,Z7297,Z3596,Z3596⟩⟩,⟨⟨Z671,(R Z5069 u120 120),Z671,Z671⟩,⟨(R u117 Z1905 117),Z5571,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u124 (R u116 Z2694 116) 124),Z6728,(R u124 (R u116 Z2694 116) 124),(R u124 (R u116 Z2694 116) 124)⟩,⟨Z3829,Z7509,Z3829,Z3829⟩⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R Z5183 u120 120),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2032,Z5796,Z2032,Z2032⟩,⟨(R u117 Z2848 117),(R Z6908 u95 95),(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R Z4238 u120 120)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4690,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1293,(R Z5332 u90 90),Z1293,Z1293⟩,⟨Z2345,Z6138,Z2345,Z2345⟩,⟨Z3412,Z7160,Z3412,Z3412⟩⟩,⟨⟨Z440,(R Z4840 u78 78),Z440,Z440⟩,⟨Z1706,(R Z5479 u91 91),Z1706,Z1706⟩,⟨Z2455,Z6454,Z2455,Z2455⟩,⟨Z3675,Z7359,Z3675,Z3675⟩⟩,⟨⟨(R u15 Z717 15),(R Z5091 u91 91),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1948,Z5662,Z1948,Z1948⟩,⟨(R u117 Z2738 117),Z6764,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3877,Z7645,Z3877,Z3877⟩⟩,⟨⟨(R u117 Z1067 117),(R Z5213 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2080 u120 120),Z5823,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2939 121),(R Z6937 u95 95),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4334 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4482,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1119,Z5252,Z1119,Z1119⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z5859 u120 120),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6998,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z304,(R Z4763 u78 78),Z304,Z304⟩,⟨Z1490,(R (R Z5386 u90 90) u120 120),Z1490,Z1490⟩,⟨Z2382,Z6254,Z2382,Z2382⟩,⟨Z3493,Z7205,Z3493,Z3493⟩⟩,⟨⟨Z609,(R Z4876 u78 78),Z609,Z609⟩,⟨Z1796,Z5523,Z1796,Z1796⟩,⟨Z2495,Z6556,Z2495,Z2495⟩,⟨Z3732,Z7424,Z3732,Z3732⟩⟩,⟨⟨(R u65 Z840 65),(R Z5134 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1977,(R Z5703 u120 120),Z1977,Z1977⟩,⟨(R u53 Z2759 53),(R Z6820 u95 95),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨(R Z4023 u78 78),(R Z7759 u108 108),(R Z4023 u78 78),(R Z4023 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4592,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1153,Z5290,Z1153,Z1153⟩,⟨Z2233,Z5989,Z2233,Z2233⟩,⟨(R u64 Z3221 64),Z7053,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4783 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1520,(R Z5411 u90 90),Z1520,Z1520⟩,⟨(R u15 Z2411 15),Z6312,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3569,Z7254,Z3569,Z3569⟩⟩,⟨⟨Z659,(R Z4897 u78 78),Z659,Z659⟩,⟨(R u68 Z1851 68),(R Z5555 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2585,(R Z6654 u108 108),Z2585,Z2585⟩,⟨Z3786,(R Z7469 u108 108),Z3786,Z3786⟩⟩,⟨⟨(R Z915 u90 90),Z5167,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2012,Z5737,Z2012,Z2012⟩,⟨(R u53 Z2810 53),Z6885,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z4162,(R Z7833 u108 108),Z4162,Z4162⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u76 76) u84 84),Z4650,(R (R (R u68 Z174 68) u76 76) u84 84),(R (R (R u68 Z174 68) u76 76) u84 84)⟩,⟨(R u96 Z1210 96),(R (R Z5315 u90 90) u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2319,Z6061,Z2319,Z2319⟩,⟨Z3341,Z7108,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4811 u78 78) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u15 Z1573 15),(R Z5446 u91 91),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2435,Z6374,Z2435,Z2435⟩,⟨Z3625,Z7303,Z3625,Z3625⟩⟩,⟨⟨Z677,(R Z5076 u90 90),Z677,Z677⟩,⟨(R u117 Z1913 117),(R Z5577 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2721 53),Z6738,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3835,(R Z7536 u95 95),Z3835,Z3835⟩⟩,⟨⟨(R u4 Z982 4),Z5192,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2052,Z5801,Z2052,Z2052⟩,⟨(R Z2882 u52 52),Z6914,(R Z2882 u52 52),(R Z2882 u52 52)⟩,Z4250⟩⟩,⟨⟨⟨Z230,(R Z4716 u120 120),Z230,Z230⟩,⟨(R Z1311 u28 28),(R Z5338 u90 90),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2350,Z6176,Z2350,Z2350⟩,⟨Z3420,Z7178,Z3420,Z3420⟩⟩,⟨⟨Z493,(R (R Z4845 u78 78) u120 120),Z493,Z493⟩,⟨(R Z1738 u42 42),(R Z5486 u91 91),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2461,Z6470,Z2461,Z2461⟩,⟨Z3682,(R Z7367 u95 95),Z3682,Z3682⟩⟩,⟨⟨(R u15 Z721 15),(R Z5096 u91 91),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1954,Z5678,Z1954,Z1954⟩,⟨(R u117 Z2742 117),Z6773,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3881,Z7649,Z3881,Z3881⟩⟩,⟨⟨Z1082,(R Z5220 u91 91),Z1082,Z1082⟩,⟨(R u57 Z2095 57),Z5830,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2944 121),Z6943,(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z4353 u91 91) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29682 ok29682)
