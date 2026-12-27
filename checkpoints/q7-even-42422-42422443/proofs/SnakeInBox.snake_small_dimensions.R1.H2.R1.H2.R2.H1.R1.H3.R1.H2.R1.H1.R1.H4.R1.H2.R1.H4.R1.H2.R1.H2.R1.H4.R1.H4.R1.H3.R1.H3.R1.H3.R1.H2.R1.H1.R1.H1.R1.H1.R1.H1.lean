import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s30532 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490077) (lf 7305793436785970806798) (lf 90117)) (node (lf 7046766631) (lf 117655261069317) (lf 7046766631) (lf 7046766631)) (node (lf 97926681079912863791333380) (lf 8264925065921484406828) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709622460577) (lf 1022438071088152588) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1812045835) (lf 3424597) (lf 891816090245054524) (lf 1812045835)) (node (lf 105015240155307) (lf 1008905279020367900) (lf 105015240155307) (lf 105015240155307)) (node (lf 100344827939109294114947084) (lf 9371864822732938641460) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909387) (lf 1022438072027676698) (lf 909387) (lf 909387))) (node (node (lf 5570224147) (lf 3473791) (lf 8117540254620284813338) (lf 5570224147)) (node (lf 34638441930775) (lf 1144052852273938460) (lf 34638441930775) (lf 34638441930775)) (node (lf 14430134467) (lf 1117004865827668044) (lf 14430134467) (lf 14430134467)) (node (lf 1007735) (lf 124806918553656) (lf 1007735) (lf 1007735))) (node (node (lf 33537051025421) (lf 1116988374025961518) (lf 7969822198936891752496) (lf 33537051025421)) (node (lf 8389107757) (lf 119860458373196) (lf 8389107757) (lf 8389107757)) (node (lf 53332555817037) (lf 8486529212276024311894) (lf 53332555817037) (lf 53332555817037)) (node (lf 139104664395965) (lf 8559982881516640485388) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1204359) (lf 3375405) (lf 720660612706992154) (lf 1204359)) (node (lf 8560118009301034123428) (lf 1035953267547095140) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7896134315035445444742) (lf 1008900880974118956) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731139018789) (lf 124804099981326) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81000833945388945089052676) (lf 3244383) (lf 108861584031814) (lf 81000833945388945089052676)) (node (lf 62125695688749) (lf 1135019264605519900) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707854109071898132620) (lf 9371972909123995729972) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859787) (lf 1022438072430329888) (lf 1859787) (lf 1859787))) (node (node (lf 1237015) (lf 136347495137285) (lf 7674638256163890004000) (lf 1237015)) (node (lf 855785096552431766) (lf 100067235512366) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 52232775720983) (lf 1117004865827897420) (lf 52232775720983) (lf 52232775720983)) (node (lf 1126034062429536434) (lf 1044959920871243838) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 123156108083344) (lf 1144014369836744758) (lf 8117450194722365145136) (lf 123156108083344)) (node (lf 4228341815) (lf 138552290541646) (lf 4228341815) (lf 4228341815)) (node (lf 51132995575837) (lf 9150612001129799385178) (lf 51132995575837) (lf 51132995575837)) (node (lf 1040509) (lf 7674638245168773726220) (lf 1040509) (lf 1040509)))) (node (node (node (lf 188423) (lf 3473719) (lf 846764700808478752) (lf 188423)) (node (lf 33538393350181) (lf 139647037456496) (lf 33538393350181) (lf 33538393350181)) (node (lf 13490512069) (lf 9372062976718496792620) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563847118798886) (lf 124807858520134) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 113809185431691) (lf 3211625) (lf 7305757412386998288406) (lf 113809185431691)) (node (lf 12282405043) (lf 138546787287068) (lf 12282405043) (lf 12282405043)) (node (lf 131405532684431) (lf 9371927874227233570870) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484325) (lf 1022418281623388198) (lf 16980484325) (lf 16980484325))) (node (node (lf 3825475609) (lf 15301910628) (lf 855771896439357472) (lf 3825475609)) (node (lf 1116994424494424216) (lf 117659824472116) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 66526963769431) (lf 9372062995410194464846) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147479) (lf 1022438076188426328) (lf 8121147479) (lf 8121147479))) (node (node (lf 88255274378863047984037892) (lf 112157702848517) (lf 855785090578890808) (lf 88255274378863047984037892)) (node (lf 139650796044462) (lf 139652339056726) (lf 139650796044462) (lf 139650796044462)) (node (lf 69825498701911) (lf 9150621013826612281444) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227907) (lf 8117504218126684389388) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1253511) (lf 3162439) (lf 828759098391986224) (lf 1253511)) (node (lf 103915460010125) (lf 15033171996) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 9298140893534214635566) (lf 13758980235) (lf 13758980235)) (node (lf 136904835916005) (lf 1022435872735952918) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5436088337) (lf 3539315) (lf 6789194537325686030362) (lf 5436088337)) (node (lf 101716973740197) (lf 123152819290140) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085573325) (lf 9371927876426256826426) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718439) (lf 1022431476434206768) (lf 17114718439) (lf 17114718439))) (node (node (lf 10404224881745549475850) (lf 918828887084204037) (lf 8560280130087163756576) (lf 10404224881745549475850)) (node (lf 9224227823600260169882) (lf 138550679928886) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9150593986187843141784) (lf 1035953265466703956) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905574121688) (lf 855765302456598540) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 88859811084653856798556166) (lf 117653516222469) (lf 7674737355146901635140) (lf 88859811084653856798556166)) (node (lf 3825606689) (lf 138553766936676) (lf 3825606689) (lf 3825606689)) (node (lf 6510338129) (lf 1022395190134030348) (lf 6510338129) (lf 6510338129)) (node (lf 3162383) (lf 6125039686479826386958) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 155659) (lf 3244321) (lf 8117504219226196017166) (lf 155659)) (node (lf 7046832169) (lf 1026940568519524357) (lf 7046832169) (lf 7046832169)) (node (lf 918844288368394372) (lf 810742496564248620) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709823778976) (lf 124804503027726) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 11476770955) (lf 3424599) (lf 103364025892924) (lf 11476770955)) (node (lf 105015240155279) (lf 1008906378532012060) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912724082829) (lf 1116991671688134708) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007659) (lf 1022407286104293408) (lf 1007659) (lf 1007659))) (node (node (lf 14161191059) (lf 1105948) (lf 1044919782925385754) (lf 14161191059)) (node (lf 65424633159703) (lf 102266124582956) (lf 65424633159703) (lf 65424633159703)) (node (lf 981902380672499858) (lf 9150548943038434689100) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 811091) (lf 1022431477239513148) (lf 811091) (lf 811091))) (node (node (lf 51129505521677) (lf 837768490630152197) (lf 7305757426680649449520) (lf 51129505521677)) (node (lf 68723570810909) (lf 13691125836) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725718605909) (lf 9150621006130030886998) (lf 68725718605909) (lf 68725718605909)) (node (lf 1139548161054572732) (lf 7231844329804901122060) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1335443) (lf 3506477) (lf 846761402273595418) (lf 1335443)) (node (lf 3959808043) (lf 1117018059967332357) (lf 3959808043) (lf 3959808043)) (node (lf 8486466157489704943750) (lf 8265105209906579554348) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598678076771388835266596) (lf 124805308383264) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 112711552835723) (lf 3473761) (lf 114359142170704) (lf 112711552835723)) (node (lf 97318524526761) (lf 981897974504865820) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232238784583) (lf 1144013269855240244) (lf 52232238784583) (lf 52232238784583)) (node (lf 9224444023323630321834) (lf 1022408385884373028) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10256777044238889312262) (lf 11543830572) (lf 6936804522011184791584) (lf 10256777044238889312262)) (node (lf 66524279136309) (lf 11677630510) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441748167) (lf 9372081008709192351820) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566565) (lf 1022438074846249028) (lf 8389566565) (lf 8389566565))) (node (node (lf 123156108083344) (lf 981886979388424197) (lf 891809489551409200) (lf 123156108083344)) (node (lf 8523341879) (lf 15033172052) (lf 8523341879) (lf 8523341879)) (node (lf 139103322218715) (lf 9372081016405773746266) (lf 139103322218715) (lf 139103322218715)) (node (lf 8523751521) (lf 7010591487311040937996) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 1237127) (lf 3473723) (lf 936836693356052512) (lf 1237127)) (node (lf 90671650296583557193433100) (lf 1144052852743716988) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027399365) (lf 9371783754641110941742) (lf 14027399365) (lf 14027399365)) (node (lf 128108608413863) (lf 138003474448476) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7600842263877932630150) (lf 3506539) (lf 891795195900248086) (lf 7600842263877932630150)) (node (lf 12550856883) (lf 1035945568885194780) (lf 12550856883) (lf 12550856883)) (node (lf 1071971074416656526) (lf 9150620988537844842550) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16980484269) (lf 1022425978204897318) (lf 16980484269) (lf 16980484269))) (node (node (lf 10805780631) (lf 1106032) (lf 8560172043696106668064) (lf 10805780631)) (node (lf 94905178124558541550600218) (lf 126455917625396) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103971162662587912732344344) (lf 1035945568885194836) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7986798647) (lf 1044959922884509788) (lf 7986798647) (lf 7986798647))) (node (node (lf 125906229436579) (lf 1135019265209892940) (lf 8117540271112959230008) (lf 125906229436579)) (node (lf 4228325425) (lf 136354072559706) (lf 4228325425) (lf 4228325425)) (node (lf 69825364451407) (lf 1144039658134306916) (lf 69825364451407) (lf 69825364451407)) (node (lf 3482023) (lf 8560280119092047478796) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1253509) (lf 3293511) (lf 891809493175287856) (lf 1253509)) (node (lf 8707709976289488486564) (lf 16643981340) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698504387) (lf 1144009971320356910) (lf 14698504387) (lf 14698504387)) (node (lf 136904835899561) (lf 1022405086678351898) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11879456911) (lf 3187075) (lf 792718203121172506) (lf 11879456911)) (node (lf 101716973625493) (lf 1117018059967332380) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085556881) (lf 9371981919621785370682) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114718383) (lf 1044959919931719728) (lf 17114718383) (lf 17114718383))) (node (node (lf 10404369013426299748362) (lf 1035922481221517356) (lf 8117360116132747804708) (lf 10404369013426299748362)) (node (lf 4094124061) (lf 12482936890) (lf 4094124061) (lf 4094124061)) (node (lf 52232909840411) (lf 1117019159478976596) (lf 52232909840411) (lf 52232909840411)) (node (lf 136904768684216) (lf 990873291277959180) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 100617059360931) (lf 125351037140997) (lf 8117504250012521594950) (lf 100617059360931)) (node (lf 11806195463340117327904) (lf 138553901154406) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 53332555800609) (lf 1022405085738827788) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326223) (lf 7674584203072756809742) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548883) (lf 3178789) (lf 1044913185855619086) (lf 548883)) (node (lf 12416524455) (lf 1117012563281772634) (lf 12416524455) (lf 12416524455)) (node (lf 1026932878649892996) (lf 9371765739143089799212) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 827491) (lf 1022408384407977998) (lf 827491) (lf 827491))) (node (node (lf 13624270987) (lf 3293529) (lf 990896381559013438) (lf 13624270987)) (node (lf 105015105872015) (lf 1135009369000722460) (lf 105015105872015) (lf 105015105872015)) (node (lf 121510062301325) (lf 9298140896832749518900) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941731) (lf 828750299010629664) (lf 1941731) (lf 1941731))) (node (node (lf 12013756563) (lf 112155286536197) (lf 6789149504627947126816) (lf 12013756563)) (node (lf 101717107957911) (lf 119858310889516) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726248130400632900) (lf 9371927886321861476428) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007267) (lf 1044959920737026108) (lf 2007267) (lf 2007267))) (node (node (lf 85837127663781805736280076) (lf 1026919677798285317) (lf 846773493277622320) (lf 85837127663781805736280076)) (node (lf 139100906021037) (lf 13825114190) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725718605853) (lf 1135024762163953750) (lf 68725718605853) (lf 68725718605853)) (node (lf 8523604031) (lf 8560009903114404757516) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 106501) (lf 3457327) (lf 972862191840198682) (lf 106501)) (node (lf 11611234443) (lf 1144039658604183652) (lf 11611234443) (lf 11611234443)) (node (lf 5973286983) (lf 9371927868729675431980) (lf 5973286983) (lf 5973286983)) (node (lf 9003074085041039229124) (lf 124806382125104) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 918828891447050372) (lf 3424613) (lf 120956211937372) (lf 918828891447050372)) (node (lf 797232803100295312) (lf 1135020364117164060) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232104501263) (lf 9371783759039157452854) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584194637) (lf 1022421580024102948) (lf 7584194637) (lf 7584194637))) (node (node (lf 819738705199775878) (lf 12214902838) (lf 828750298675085344) (lf 819738705199775878)) (node (lf 136901614297257) (lf 136351119769646) (lf 136901614297257) (lf 136901614297257)) (node (lf 118761685926086) (lf 8412679181188222074958) (lf 118761685926086) (lf 118761685926086)) (node (lf 7852564533) (lf 1022435875957178438) (lf 7852564533) (lf 7852564533))) (node (node (lf 11476967587) (lf 1135009369739460666) (lf 990888681353740336) (lf 11476967587)) (node (lf 69823216705583) (lf 16912449620) (lf 69823216705583) (lf 69823216705583)) (node (lf 123160135155916) (lf 1035951067114553440) (lf 123160135155916) (lf 123160135155916)) (node (lf 1024121) (lf 8117414146134136815628) (lf 1024121) (lf 1024121)))) (node (node (node (lf 204805) (lf 3375425) (lf 1044923084413141024) (lf 204805)) (node (lf 90673421238059478307602444) (lf 12080021532) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15638077641) (lf 9298086850338686091310) (lf 15638077641) (lf 15638077641)) (node (lf 1908841) (lf 1022405086409916438) (lf 1908841) (lf 1908841))) (node (node (lf 1140973581) (lf 3441009) (lf 6493974574551758274586) (lf 1140973581)) (node (lf 12550824083) (lf 1008926169741606940) (lf 12550824083) (lf 12550824083)) (node (lf 53331750412365) (lf 9372080996614564446262) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211023) (lf 124805710594086) (lf 7584211023) (lf 7584211023))) (node (node (lf 12416393365) (lf 16912523388) (lf 7969930276531855818784) (lf 12416393365)) (node (lf 105016045559963) (lf 139650057355316) (lf 105016045559963) (lf 105016045559963)) (node (lf 136903762043081) (lf 1008926169741606996) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121032761) (lf 7674485122781442850828) (lf 8121032761) (lf 8121032761))) (node (node (lf 6641602578041397330052) (lf 113255335444485) (lf 891816086621175868) (lf 6641602578041397330052)) (node (lf 516145) (lf 126458870415456) (lf 516145) (lf 516145)) (node (lf 1843297) (lf 1135033558256975974) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 855765302590816270) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1384593) (lf 3457357) (lf 1044931880506163248) (lf 1384593)) (node (lf 8707709976289488437388) (lf 837764092583575580) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 42336231399437) (lf 819754093865517108) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150634525732254580904) (lf 828747000475746330) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14026940557) (lf 3416479) (lf 8117396139432208695322) (lf 14026940557)) (node (lf 134702322458773) (lf 1117019159478976540) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008921229322190992) (lf 9372080998813587701818) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7584161873) (lf 1022421581366280248) (lf 7584161873) (lf 7584161873))) (node (node (lf 119857170497674) (lf 1116987274514333740) (lf 6936768496512700645414) (lf 119857170497674)) (node (lf 68723570860085) (lf 126456320278586) (lf 68723570860085) (lf 68723570860085)) (node (lf 121510733439131) (lf 139646433362004) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007675) (lf 8117243009348296425484) (lf 1007675) (lf 1007675))) (node (node (lf 8486285992611741450374) (lf 136347495596037) (lf 990900775981645894) (lf 8486285992611741450374)) (node (lf 14161584323) (lf 17046683760) (lf 14161584323) (lf 14161584323)) (node (lf 6510288977) (lf 828739303894351884) (lf 6510288977) (lf 6510288977)) (node (lf 3277079) (lf 7674638246268285353998) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 846759203250339862) (lf 1204357)) (node (lf 15637749925) (lf 123154228707424) (lf 15637749925) (lf 15637749925)) (node (lf 98531217785703672605851654) (lf 9371783753541599313964) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892579) (lf 1022425976594284558) (lf 1892579) (lf 1892579))) (node (node (lf 1155085) (lf 3440987) (lf 990899680093896772) (lf 1155085)) (node (lf 8781505959783715651726) (lf 963882476215304220) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306960629901) (lf 9298167918430513791028) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958115) (lf 1022424878290599968) (lf 1958115) (lf 1958115))) (node (node (lf 83572884127876) (lf 119852807454725) (lf 6936768493214165762080) (lf 83572884127876)) (node (lf 105015642841239) (lf 11543642156) (lf 105015642841239) (lf 105015642841239)) (node (lf 12544308438262509879364) (lf 9371972922318135263308) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2056403) (lf 1022435875420307518) (lf 2056403) (lf 2056403))) (node (node (lf 2214830105) (lf 1144013270325116980) (lf 8560145030894435418160) (lf 2214830105)) (node (lf 138551150198956) (lf 125358150811726) (lf 138551150198956) (lf 138551150198956)) (node (lf 68725987057741) (lf 1008926170815397978) (lf 68725987057741) (lf 68725987057741)) (node (lf 17114808510) (lf 6789194529629104635916) (lf 17114808510) (lf 17114808510)))) (node (node (node (lf 1220741) (lf 3506485) (lf 738678309751390240) (lf 1220741)) (node (lf 12550758563) (lf 1135033558995271782) (lf 12550758563) (lf 12550758563)) (node (lf 7047028805) (lf 9371972904725949218860) (lf 7047028805) (lf 7047028805)) (node (lf 1892455) (lf 124806918996024) (lf 1892455) (lf 1892455))) (node (node (lf 9961448974183116652550) (lf 3359079) (lf 8117288050842128351254) (lf 9961448974183116652550)) (node (lf 1466419) (lf 123151745450012) (lf 1466419) (lf 1466419)) (node (lf 131405666967751) (lf 1116992771199762486) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315693613) (lf 1022435873675477028) (lf 7315693613) (lf 7315693613))) (node (node (lf 1253401) (lf 1106004) (lf 8560136014899087638560) (lf 1253401)) (node (lf 833265998702641304) (lf 102266661453876) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 118211594469526) (lf 981897975981359182) (lf 118211594469526) (lf 118211594469526)) (node (lf 16712114357) (lf 1022435876628267088) (lf 16712114357) (lf 16712114357))) (node (node (lf 1351717) (lf 963882476215304197) (lf 7969840217733447778360) (lf 1351717)) (node (lf 140200551833775) (lf 125358687682646) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690034775) (lf 1144037459111051360) (lf 53332690034775) (lf 53332690034775)) (node (lf 991345) (lf 8117423153333391573004) (lf 991345) (lf 991345)))) (node (node (node (lf 335889) (lf 3195205) (lf 990882087907852324) (lf 335889)) (node (lf 103915728511141) (lf 13825064988) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107553867) (lf 963865985285799982) (lf 6107553867) (lf 6107553867)) (node (lf 66528037642343) (lf 1022420479572934678) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2214731789) (lf 3391859) (lf 7674566195271317061658) (lf 2214731789)) (node (lf 11363716799950966136882) (lf 1135026961187029020) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 101553901350691461298487368) (lf 9371873833230728282170) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7449927727) (lf 1130506872374657072) (lf 7449927727) (lf 7449927727))) (node (node (lf 14564139161) (lf 783720902088310828) (lf 8117540257918819696672) (lf 14564139161)) (node (lf 105015911211163) (lf 123157516910646) (lf 105015911211163) (lf 105015911211163)) (node (lf 1117015867454570696) (lf 1135026961187029076) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905641238745) (lf 747678911399510028) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8412526040113757855876) (lf 1026933971449659397) (lf 8117450202418946539582) (lf 8412526040113757855876)) (node (lf 499769) (lf 139653010145376) (lf 499769) (lf 499769)) (node (lf 53332690051105) (lf 9372081023002843512934) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326217) (lf 6936651389728249266190) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1646761) (lf 3457359) (lf 972878684514615352) (lf 1646761)) (node (lf 34637904994319) (lf 1008901980485435420) (lf 34637904994319) (lf 34637904994319)) (node (lf 51132458639373) (lf 9297996781644673400884) (lf 51132458639373) (lf 51132458639373)) (node (lf 893003) (lf 1022424877887946778) (lf 893003) (lf 893003))) (node (node (lf 7674638256168252850316) (lf 3539325) (lf 8117423161029972967450) (lf 7674638256168252850316)) (node (lf 9002839869819446395028) (lf 138546787516444) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167571) (lf 963882476215369804) (lf 5839167571) (lf 5839167571)) (node (lf 111225344864161882050265136) (lf 1022435875017654328) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 981886983751221386) (lf 918829990421299246) (lf 846767995719483430) (lf 981886983751221386)) (node (lf 4094074925) (lf 139650460008506) (lf 4094074925) (lf 4094074925)) (node (lf 9224362949183415074970) (lf 8412697199984778100822) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2056379) (lf 6936669403027247153164) (lf 2056379) (lf 2056379))) (node (node (lf 1384489) (lf 981902372551442437) (lf 990906273539784784) (lf 1384489)) (node (lf 1613893) (lf 7527055302971760164908) (lf 1613893) (lf 1613893)) (node (lf 106389051217826615441096736) (lf 1022424876948422668) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3195163) (lf 8117414147233648443406) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 155653) (lf 3522845) (lf 7674728318260832927758) (lf 155653)) (node (lf 3825541157) (lf 1117010363385823237) (lf 3825541157) (lf 3825541157)) (node (lf 97926681115941660810297348) (lf 9297942734051098345516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709823844560) (lf 1130524462145044492) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 1812062219) (lf 3473749) (lf 936852086518841404) (lf 1812062219)) (node (lf 97318524510351) (lf 98963563118620) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939107644646129676) (lf 9298086853637220974644) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909355) (lf 1130524463084568602) (lf 909355) (lf 909355))) (node (node (lf 10134659219) (lf 3506559) (lf 972862188216320026) (lf 10134659219)) (node (lf 31339772698647) (lf 95669054717996) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134419) (lf 1135019264605585484) (lf 14430134419) (lf 14430134419)) (node (lf 974947) (lf 1044959920468590648) (lf 974947) (lf 974947))) (node (node (lf 51129237069837) (lf 1135002772535476270) (lf 828759094768107568) (lf 51129237069837)) (node (lf 8389107741) (lf 123158993305676) (lf 8389107741) (lf 8389107741)) (node (lf 68725987057755) (lf 9150611998930776129622) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104127525053) (lf 6493974566855176880140) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1204363) (lf 3391789) (lf 747682210471264282) (lf 1204363)) (node (lf 1400875) (lf 1035953267681312868) (lf 1400875) (lf 1400875)) (node (lf 8486430125394151096454) (lf 94565516869676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076773038304280644) (lf 1044959917650018318) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 81000834017446539126980612) (lf 3277151) (lf 1044943975134068806) (lf 81000834017446539126980612)) (node (lf 3288719377) (lf 1144026463994478620) (lf 3288719377) (lf 3288719377)) (node (lf 8707854107422429315212) (lf 9298194940028278063156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859755) (lf 1130524463487221792) (lf 1859755) (lf 1859755))) (node (node (lf 10256632912558071889926) (lf 136348368306204) (lf 8117360113933724549152) (lf 10256632912558071889926)) (node (lf 855784546461073558) (lf 102266258800686) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 48934106488855) (lf 1135019264605814860) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131109) (lf 1022425980218163268) (lf 8121131109) (lf 8121131109))) (node (node (lf 15033704600) (lf 1144014369970962486) (lf 882802290296651824) (lf 15033704600)) (node (lf 4228341807) (lf 139651802185806) (lf 4228341807) (lf 4228341807)) (node (lf 68725718556701) (lf 9298185953719744233562) (lf 68725718556701) (lf 68725718556701)) (node (lf 8523817073) (lf 8117360102938608271372) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 319495) (lf 3359035) (lf 855771900063236128) (lf 319495)) (node (lf 26941055082509) (lf 1135043454465704056) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399367) (lf 9372080991117006307372) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563297027211302) (lf 124808529608784) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 113811198713999) (lf 3309929) (lf 7674692293861860409366) (lf 113811198713999)) (node (lf 12550840499) (lf 139646433132572) (lf 12550840499) (lf 12550840499)) (node (lf 1071971074416656582) (lf 9371954895824997842998) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 15906676941) (lf 1022420480646676518) (lf 15906676941) (lf 15906676941))) (node (node (lf 5972959257) (lf 15435874309) (lf 7305793446681575456800) (lf 5972959257)) (node (lf 1531963) (lf 119858847760436) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 981902372551442516) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147447) (lf 124809066037336) (lf 8121147447) (lf 8121147447))) (node (node (lf 88255274414891845003001860) (lf 112159112429644) (lf 8117450199120411656248) (lf 88255274414891845003001860)) (node (lf 139650796011694) (lf 123159932829786) (lf 139650796011694) (lf 139650796011694)) (node (lf 69825498701903) (lf 9371981942711529554020) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326211) (lf 936825694615896076) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1384583) (lf 3211591) (lf 846773496901500976) (lf 1384583)) (node (lf 130304812884133) (lf 15301640220) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893198019) (lf 1008901981559586862) (lf 13893198019) (lf 13893198019)) (node (lf 136904835915977) (lf 1022438071759241238) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5436219409) (lf 3252619) (lf 6936768489915630878746) (lf 5436219409)) (node (lf 103915996995749) (lf 1135030259721961500) (lf 103915996995749) (lf 103915996995749)) (node (lf 114912858316945) (lf 1008908578629353530) (lf 114912858316945) (lf 114912858316945)) (node (lf 16040911055) (lf 1022435874480783408) (lf 16040911055) (lf 16040911055))) (node (node (lf 10404368996933625331722) (lf 94563637493765) (lf 1044923081460269088) (lf 10404368996933625331722)) (node (lf 1548349) (lf 139650191573046) (lf 1548349) (lf 1548349)) (node (lf 1117015867454455960) (lf 1117018059967332436) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136905574121656) (lf 882786900220870668) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 88859811120682653817520134) (lf 117656670355540) (lf 891820484667686980) (lf 88859811120682653817520134)) (node (lf 466993) (lf 139653278580836) (lf 466993) (lf 466993)) (node (lf 53332689952801) (lf 124804503011340) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211535) (lf 6493974567954688507918) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 286731) (lf 3277089) (lf 8560226076996030562318) (lf 286731)) (node (lf 7046897705) (lf 119854284357637) (lf 7046897705) (lf 7046897705)) (node (lf 8412634141899923931268) (lf 810742498443296812) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709555343520) (lf 1022399588314824718) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 13624254603) (lf 3178841) (lf 1044938477575929916) (lf 13624254603)) (node (lf 131404458762415) (lf 1144014369366392860) (lf 131404458762415) (lf 131404458762415)) (node (lf 121510062301381) (lf 1144013269855010868) (lf 121510062301381) (lf 121510062301381)) (node (lf 614443) (lf 1022408385615937568) (lf 614443) (lf 614443))) (node (node (lf 10403111059) (lf 94560953008133) (lf 6493992592248802672672) (lf 10403111059)) (node (lf 93696104730989123407855654) (lf 112161729380396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972369477) (lf 8265123241897275113548) (lf 48933972369477) (lf 48933972369477)) (node (lf 811059) (lf 1022435875286089788) (lf 811059) (lf 811059))) (node (node (lf 51131384602653) (lf 918833285130780677) (lf 7674692308155511570480) (lf 51131384602653)) (node (lf 68723570745373) (lf 136353133035596) (lf 68723570745373) (lf 68723570745373)) (node (lf 51133398294557) (lf 9298194958719975735382) (lf 51133398294557) (lf 51133398294557)) (node (lf 1139548160517701820) (lf 7674566187574735667212) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1597587) (lf 3522861) (lf 855768601528352794) (lf 1597587)) (node (lf 11745468587) (lf 1117018060839911524) (lf 11745468587) (lf 11745468587)) (node (lf 1646665) (lf 963864885774172204) (lf 1646665) (lf 1646665)) (node (lf 134705812644037) (lf 124805576818724) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 112711552868493) (lf 3514795) (lf 1044949472692207696) (lf 112711552868493)) (node (lf 97318524526737) (lf 1008919572671741980) (lf 97318524526737) (lf 97318524526737)) (node (lf 44535523106831) (lf 9298276004821570879540) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941613) (lf 1022413883442593828) (lf 1941613) (lf 1941613))) (node (node (lf 10256777044238822162438) (lf 11678031918) (lf 7010591498306157215776) (lf 10256777044238822162438)) (node (lf 8120639543) (lf 119858445107246) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748119) (lf 981897974504915022) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566549) (lf 124807723860036) (lf 8389566549) (lf 8389566549))) (node (node (lf 2617548835) (lf 102262098051077) (lf 8560181059691454447664) (lf 2617548835)) (node (lf 8523341871) (lf 15301640276) (lf 8523341871) (lf 8523341871)) (node (lf 139103053766861) (lf 8486529217773582450784) (lf 139103053766861) (lf 139103053766861)) (node (lf 1040497) (lf 7231952416195958210572) (lf 1040497) (lf 1040497)))) (node (node (node (lf 1368199) (lf 3506491) (lf 972865490375082016) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 1144052852877934716) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564270277) (lf 8043699246124900122670) (lf 14564270277) (lf 14564270277)) (node (lf 1071984270166999238) (lf 9932922974) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 927837190414786694) (lf 3539307) (lf 936831192174034966) (lf 927837190414786694)) (node (lf 12282388643) (lf 117655261069340) (lf 12282388643) (lf 12282388643)) (node (lf 1071971074416623758) (lf 9371981917422762115126) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 15906480301) (lf 1022431475763118118) (lf 15906480301) (lf 15906480301))) (node (node (lf 12416393367) (lf 16644087928) (lf 7674737335355692335136) (lf 12416393367)) (node (lf 94905178115550791936065562) (lf 12080513076) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 103972048137830297584074776) (lf 117655261069396) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7986667575) (lf 127558583386206) (lf 7986667575) (lf 7986667575))) (node (node (lf 99517413531813) (lf 1144026463994478597) (lf 855787289602146364) (lf 99517413531813)) (node (lf 4228325409) (lf 138553095848026) (lf 4228325409) (lf 4228325409)) (node (lf 69825364418639) (lf 9298276031209849946212) (lf 69825364418639) (lf 69825364418639)) (node (lf 3514795) (lf 720657313769455630) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384581) (lf 3342663) (lf 936845489449074736) (lf 1384581)) (node (lf 8707655931444491223180) (lf 16912449564) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698504331) (lf 9372062977818008420398) (lf 14698504331) (lf 14698504331)) (node (lf 1117020816129425608) (lf 1022407285701640218) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14026940559) (lf 3219847) (lf 8560081968405024210970) (lf 14026940559)) (node (lf 134702591025317) (lf 1135032458745249820) (lf 134702591025317) (lf 134702591025317)) (node (lf 1008921229322191048) (lf 1135009369001164858) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16040714415) (lf 846777891659677752) (lf 16040714415) (lf 16040714415))) (node (node (lf 120409073868947) (lf 94565516541957) (lf 792723700679311396) (lf 120409073868947)) (node (lf 8389107771) (lf 119859250413626) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825608357357961290) (lf 1144040757645852756) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1024123) (lf 81373256466444) (lf 1024123) (lf 1024123))) (node (node (lf 127005875298467) (lf 126452763508820) (lf 936857580453101638) (lf 127005875298467)) (node (lf 4765294659) (lf 139653412798566) (lf 4765294659) (lf 4765294659)) (node (lf 6510321745) (lf 1022407284762116108) (lf 6510321745) (lf 6510321745)) (node (lf 3162391) (lf 6936768483318561112078) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548899) (lf 3195173) (lf 720658413683736598) (lf 548899)) (node (lf 15637749927) (lf 1144034161046044762) (lf 15637749927) (lf 15637749927)) (node (lf 1630279) (lf 8264979109117012951084) (lf 1630279) (lf 1630279)) (node (lf 843875) (lf 1022413881966198798) (lf 843875) (lf 843875))) (node (node (lf 11476885643) (lf 3342681) (lf 104463537520702) (lf 11476885643)) (node (lf 7010555477762724118670) (lf 1144016568389681180) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323533) (lf 9371927873127721943092) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056429) (lf 1022418281220735008) (lf 2056429) (lf 2056429))) (node (node (lf 14161240211) (lf 113254932381701) (lf 8117315077937450762272) (lf 14161240211)) (node (lf 105015777091751) (lf 123156845821996) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544200349672429731908) (lf 1008918474234003532) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2007251) (lf 1022424880303865918) (lf 2007251) (lf 2007251))) (node (node (lf 10478164998020038606860) (lf 98963563118597) (lf 8560136023695180660784) (lf 10478164998020038606860)) (node (lf 139100905971885) (lf 117661569302606) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332555767885) (lf 1144031961552912470) (lf 53332555767885) (lf 53332555767885)) (node (lf 115457101795695841518534718) (lf 8117306059743079727116) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 303109) (lf 3375413) (lf 990876590349713434) (lf 303109)) (node (lf 11745452195) (lf 1144039658738401380) (lf 11745452195) (lf 11745452195)) (node (lf 7047028807) (lf 1008900882047959084) (lf 7047028807) (lf 7047028807)) (node (lf 9003074085041039229092) (lf 96766956363824) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 918828891648401540) (lf 3457381) (lf 1044956069761974364) (lf 918828891648401540)) (node (lf 97318457409680) (lf 1144027563506122780) (lf 97318457409680) (lf 97318457409680)) (node (lf 100949364644900102929465414) (lf 9371864823832450269238) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194605) (lf 1022424878559035428) (lf 7584194605) (lf 7584194605))) (node (node (lf 963853893275631750) (lf 12214919222) (lf 8560118000500578123808) (lf 963853893275631750)) (node (lf 136901614297241) (lf 138550143057966) (lf 136901614297241) (lf 136901614297241)) (node (lf 118761685926038) (lf 8486466157483194499150) (lf 118761685926038) (lf 118761685926038)) (node (lf 7852433461) (lf 1022438074980466758) (lf 7852433461) (lf 7852433461))) (node (node (lf 12013838499) (lf 1144016568860000314) (lf 8560280138883256778800) (lf 12013838499)) (node (lf 105015911309487) (lf 17046683732) (lf 105015911309487) (lf 105015911309487)) (node (lf 138553499295962) (lf 9371981940512506298464) (lf 138553499295962) (lf 138553499295962)) (node (lf 8389533793) (lf 846753702068322316) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 335877) (lf 3440961) (lf 792723704303190052) (lf 335877)) (node (lf 103915728511147) (lf 12214255644) (lf 103915728511147) (lf 103915728511147)) (node (lf 15638143177) (lf 95665028497454) (lf 15638143177) (lf 15638143177)) (node (lf 62129454243941) (lf 1022407285433204758) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 2214731791) (lf 3457393) (lf 6789122479731647971354) (lf 2214731791)) (node (lf 1482805) (lf 1026940568519524380) (lf 1482805) (lf 1482805)) (node (lf 62127843434573) (lf 9298077849736501100602) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584210991) (lf 1044959919260631078) (lf 7584210991) (lf 7584210991))) (node (node (lf 14563877013) (lf 16912539772) (lf 8117504229121800667168) (lf 14563877013)) (node (lf 103916399648923) (lf 102266795671606) (lf 103916399648923) (lf 103916399648923)) (node (lf 136903762043033) (lf 1026940568519524436) (lf 136903762043033) (lf 136903762043033)) (node (lf 8120901689) (lf 693635715870965772) (lf 8120901689) (lf 8120901689))) (node (node (lf 8412490009117514285188) (lf 113258623828046) (lf 8560181066288524214332) (lf 8412490009117514285188)) (node (lf 516129) (lf 15033303136) (lf 516129) (lf 516129)) (node (lf 53332690051161) (lf 1144040757645934694) (lf 53332690051161) (lf 53332690051161)) (node (lf 3227913) (lf 891794099609845774) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1646737) (lf 3490125) (lf 846777894948012088) (lf 1646737)) (node (lf 1433647) (lf 1008900880973791260) (lf 1433647) (lf 1433647)) (node (lf 51132727140421) (lf 9297978767246163886132) (lf 51132727140421) (lf 51132727140421)) (node (lf 1117020816129196200) (lf 1022418280818081818) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 11879587985) (lf 3441021) (lf 8560117997202043240474) (lf 11879587985)) (node (lf 6936804533563976614036) (lf 1135033558256893980) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1008921229322158224) (lf 8265069198701746569292) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7584161841) (lf 1022424879901212728) (lf 7584161841) (lf 7584161841))) (node (node (lf 119859250946194) (lf 1135001673023848492) (lf 8560081975002093977638) (lf 119859250946194)) (node (lf 33539064438813) (lf 12483166266) (lf 33539064438813) (lf 33539064438813)) (node (lf 1126020867820241098) (lf 1144050653250650196) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2072827) (lf 5903651734897633214476) (lf 2072827) (lf 2072827))) (node (node (lf 8486322021408760414342) (lf 136348368306260) (lf 1044943972181196870) (lf 8486322021408760414342)) (node (lf 14161600707) (lf 138555109113976) (lf 14161600707) (lf 14161600707)) (node (lf 53332287299617) (lf 1022418279878557708) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293463) (lf 792711606051405838) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 891795199524126742) (lf 1335429)) (node (lf 12416589993) (lf 123154362925152) (lf 12416589993) (lf 12416589993)) (node (lf 98531217821732469624815622) (lf 918828889500385324) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859779) (lf 1022431474152505358) (lf 1859779) (lf 1859779))) (node (node (lf 24740957921293) (lf 3473755) (lf 1044942875622441028) (lf 24740957921293)) (node (lf 8781505959783715618958) (lf 981896874993221660) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898132676) (lf 9371954894725486215220) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056431) (lf 1022425977802244128) (lf 2056431) (lf 2056431))) (node (node (lf 810731505810817156) (lf 125351036682245) (lf 7010555469509138186272) (lf 810731505810817156)) (node (lf 855785096552530086) (lf 136350985551916) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 12544308438262711230532) (lf 1035940071998275660) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1859795) (lf 1022438074443595838) (lf 1859795) (lf 1859795))) (node (node (lf 6509830173) (lf 981884780365135877) (lf 7305793455477668479024) (lf 6509830173)) (node (lf 1135011022429913260) (lf 126457662455886) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332555702301) (lf 9298167939321234718810) (lf 53332555702301) (lf 53332555702301)) (node (lf 140204511707326) (lf 6936768482219049484300) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1351813) (lf 3522869) (lf 747685509006147616) (lf 1351813)) (node (lf 12550758539) (lf 138546787516421) (lf 12550758539) (lf 12550758539)) (node (lf 5973352521) (lf 9371981911925203976236) (lf 5973352521) (lf 5973352521)) (node (lf 65427989127207) (lf 124807187431484) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 9961593089371192508422) (lf 3408231) (lf 6936768487716607623190) (lf 9961593089371192508422)) (node (lf 3691421747) (lf 125351037141020) (lf 3691421747) (lf 3691421747)) (node (lf 114912858267791) (lf 1144014369366638646) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389501005) (lf 1022438072698765348) (lf 8389501005) (lf 8389501005))) (node (node (lf 2214797335) (lf 14362402902) (lf 7674701306558673305632) (lf 2214797335)) (node (lf 1116994424628740264) (lf 112162266251316) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1777753) (lf 9298140911126400680014) (lf 1777753) (lf 1777753)) (node (lf 16980549861) (lf 1022438075651555408) (lf 16980549861) (lf 16980549861))) (node (node (lf 55528357437477) (lf 981896874993221637) (lf 8117414170323392626744) (lf 55528357437477)) (node (lf 105015844192430) (lf 14362214486) (lf 105015844192430) (lf 105015844192430)) (node (lf 53332690034767) (lf 9372063005305799114848) (lf 53332690034767) (lf 53332690034767)) (node (lf 991329) (lf 8117450174931155845132) (lf 991329) (lf 991329)))) (node (node (node (lf 598033) (lf 3227973) (lf 792724803814817830) (lf 598033)) (node (lf 97318390243469) (lf 688156) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893214411) (lf 9298122879135705120814) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642341) (lf 1022424877619511318) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3288473613) (lf 3424627) (lf 7969714100451206758426) (lf 3288473613)) (node (lf 11363716799950764785700) (lf 1144034160575987740) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 101553310987325458780586000) (lf 102262098264122) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523735119) (lf 1022421580829409328) (lf 8523735119) (lf 8523735119))) (node (node (lf 1269787) (lf 810742494416699397) (lf 972865486751203360) (lf 1269787)) (node (lf 9224227824150620029098) (lf 125356540198966) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1008925627905540248) (lf 1144034160575987796) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 136905641238713) (lf 792714907673296908) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 30239724216359) (lf 113258624057422) (lf 891817186132803646) (lf 30239724216359)) (node (lf 4094042145) (lf 126459138850916) (lf 4094042145) (lf 4094042145)) (node (lf 53332690018385) (lf 1144050653250650224) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195149) (lf 7305586271203111387150) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7379454317793767374980) (lf 3178833) (lf 990893083024130104) (lf 7379454317793767374980)) (node (lf 34637770711055) (lf 819754091852234780) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114947140) (lf 9371783757939645825076) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 892971) (lf 1022425977399590938) (lf 892971) (lf 892971))) (node (node (lf 1204243) (lf 3359103) (lf 7969930273233320935450) (lf 1204243)) (node (lf 9002857884217955877012) (lf 139646433361948) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6107603027) (lf 981896874993287244) (lf 6107603027) (lf 6107603027)) (node (lf 958563) (lf 990893079735795768) (lf 958563) (lf 958563))) (node (node (lf 18143888236557) (lf 95666437783598) (lf 6936804530807277813808) (lf 18143888236557)) (node (lf 4094074909) (lf 113263388508236) (lf 4094074909) (lf 4094074909)) (node (lf 1126020317460381850) (lf 981902374027870294) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2072701) (lf 7010456379322219577356) (lf 2072701) (lf 2072701))) (node (node (lf 2751782949) (lf 1008923970718318597) (lf 8560280156475442823248) (lf 2751782949)) (node (lf 55531042021443) (lf 783720898799976492) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709890961617) (lf 1022425976460066828) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244315) (lf 846754801579950094) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 286725) (lf 3178785) (lf 882783598598979598) (lf 286725)) (node (lf 7046766629) (lf 1135024762163740677) (lf 7046766629) (lf 7046766629)) (node (lf 125907840311491) (lf 9371729710346070769708) (lf 125907840311491) (lf 125907840311491)) (node (lf 1013430876934635680) (lf 124803965763596) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 9597722763) (lf 3490133) (lf 972880883537870908) (lf 9597722763)) (node (lf 105015240155303) (lf 1135006070465789980) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827939109294114897932) (lf 1026919677798547508) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 811083) (lf 124804905287706) (lf 811083) (lf 811083))) (node (node (lf 10403094675) (lf 9059926021) (lf 990876586725834778) (lf 10403094675)) (node (lf 34638307581975) (lf 98967589650476) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569923) (lf 1144026463994544204) (lf 14698569923) (lf 14698569923)) (node (lf 974931) (lf 1022424880169648188) (lf 974931) (lf 974931))) (node (node (lf 51131384569883) (lf 1144009971790233646) (lf 8560118009296671146032) (lf 51131384569883)) (node (lf 33538661785629) (lf 125358016593996) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332555816989) (lf 9298185951520720978006) (lf 53332555816989) (lf 53332555816989)) (node (lf 1139548161054703836) (lf 6789122472035066576908) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1335435) (lf 3440941) (lf 792718206745051162) (lf 1335435)) (node (lf 3154485291) (lf 125351842578437) (lf 3154485291) (lf 3154485291)) (node (lf 8486466154191170060422) (lf 1116987273641623596) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076773038304280612) (lf 124804637294614) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 81000834017453136398098436) (lf 3318163) (lf 972891878654148688) (lf 81000834017453136398098436)) (node (lf 7583703087) (lf 113255335444508) (lf 7583703087) (lf 7583703087)) (node (lf 8707854109071898083468) (lf 9371981916323250487348) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056395) (lf 124805307940896) (lf 2056395) (lf 2056395))) (node (node (lf 10256777027746147745798) (lf 139646432673797) (lf 792721501656055840) (lf 10256777027746147745798)) (node (lf 1515577) (lf 112161863598126) (lf 1515577) (lf 1515577)) (node (lf 52232641372183) (lf 1144026463994773580) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131093) (lf 1022431477776384068) (lf 8121131093) (lf 8121131093))) (node (node (lf 15033704592) (lf 918836583665713157) (lf 8560172052492199690288) (lf 15033704592)) (node (lf 8523341883) (lf 14362001492) (lf 8523341883) (lf 8523341883)) (node (lf 68725718491165) (lf 9371972930014716657754) (lf 68725718491165) (lf 68725718491165)) (node (lf 8523817057) (lf 792710506539778060) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 581639) (lf 3391803) (lf 882793497827508256) (lf 581639)) (node (lf 33538393350157) (lf 1144050653250650117) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564270279) (lf 8043591159733843034158) (lf 14564270279) (lf 14564270279)) (node (lf 131407277777095) (lf 124809066479704) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 783705509597364358) (lf 3359083) (lf 7969840199041750106134) (lf 783705509597364358)) (node (lf 12148170915) (lf 981902372551442460) (lf 12148170915) (lf 12148170915)) (node (lf 936862535504150670) (lf 8486529194683838267446) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 15906676909) (lf 1022421580158320678) (lf 15906676909) (lf 15906676909))) (node (node (lf 5973155865) (lf 15436144742) (lf 7674728328156437577760) (lf 5973155865)) (node (lf 94905178124558541550665770) (lf 123157382692916) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426865737) (lf 1008923970718318676) (lf 66526426865737) (lf 66526426865737)) (node (lf 8523800663) (lf 1044959922616074328) (lf 8523800663) (lf 8523800663))) (node (node (lf 99517413499043) (lf 1117004865827602437) (lf 936849883871707192) (lf 99517413499043)) (node (lf 1144019321196298414) (lf 125358956118106) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 52232909938767) (lf 1117018059967430756) (lf 52232909938767) (lf 52232909938767)) (node (lf 3416479) (lf 8117540246923703418892) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646727) (lf 3227975) (lf 855780696156258352) (lf 1646727)) (node (lf 130304812884109) (lf 15435874332) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698537163) (lf 9298194936729743179822) (lf 14698537163) (lf 14698537163)) (node (lf 136904835915945) (lf 124804636852246) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9731956877) (lf 3408249) (lf 7674638252865355120666) (lf 9731956877)) (node (lf 103916265447589) (lf 1144037459110920220) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709085573265) (lf 9298167921729048674362) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040911023) (lf 1022438073504071728) (lf 16040911023) (lf 16040911023))) (node (node (lf 10404369013426366930962) (lf 981879282806915077) (lf 6789149506826970382372) (lf 10404369013426366930962)) (node (lf 4094124085) (lf 112162668904506) (lf 4094124085) (lf 4094124085)) (node (lf 1794139) (lf 1144039658134208596) (lf 1794139) (lf 1794139)) (node (lf 136905573990584) (lf 936830095749414924) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 88859811120685952419553286) (lf 119852807913477) (lf 936856480941473860) (lf 88859811120685952419553286)) (node (lf 466977) (lf 15435956326) (lf 466977) (lf 466977)) (node (lf 6510338081) (lf 1022399588180606988) (lf 6510338081) (lf 6510338081)) (node (lf 3244303) (lf 7674566188674247294990) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548875) (lf 3326241) (lf 972855591146553358) (lf 548875)) (node (lf 11342766245) (lf 119855693824090) (lf 11342766245) (lf 11342766245)) (node (lf 1026930679425286276) (lf 9297969755648862617644) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1013430876934635680) (lf 1022405085873045518) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 10403045515) (lf 3227993) (lf 936853186030469182) (lf 10403045515)) (node (lf 131403519221903) (lf 102262098051100) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724033677) (lf 9298122882434240004148) (lf 114912724033677) (lf 114912724033677)) (node (lf 109412288176133264657432618) (lf 1022413883174158368) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12013723795) (lf 98959536390149) (lf 8117306070738196004896) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 113261241024556) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133264076869) (lf 981896876469731404) (lf 51133264076869) (lf 51133264076869)) (node (lf 679987) (lf 1022438074309378108) (lf 679987) (lf 679987))) (node (node (lf 51131384569869) (lf 98961684070405) (lf 7969840213335401267248) (lf 51131384569869)) (node (lf 103916399665325) (lf 138552156323916) (lf 103916399665325) (lf 103916399665325)) (node (lf 68725718605901) (lf 9371981935014948159574) (lf 68725718605901) (lf 68725718605901)) (node (lf 9335178535360133824700) (lf 8117288045344570212364) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597603) (lf 3408175) (lf 882790199292624922) (lf 1597603)) (node (lf 11611234467) (lf 1135032459349426276) (lf 11611234467) (lf 11611234467)) (node (lf 4899528773) (lf 9371909854331165917228) (lf 4899528773) (lf 4899528773)) (node (lf 134705812644005) (lf 124805711036454) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 774698310208405636) (lf 3375461) (lf 990910675210174552) (lf 774698310208405636)) (node (lf 797232803100295312) (lf 113257214492700) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232238784527) (lf 9372062981116543303732) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584194661) (lf 1022418281489170468) (lf 7584194661) (lf 7584194661))) (node (node (lf 118207768879251) (lf 11678048302) (lf 7674674284960909033504) (lf 118207768879251)) (node (lf 8120639541) (lf 123156980039726) (lf 8120639541) (lf 8120639541)) (node (lf 119311441649815) (lf 1135020364117213262) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566517) (lf 1044959921273897028) (lf 8389566517) (lf 8389566517))) (node (node (lf 87650737709102135901454371) (lf 102263507779642) (lf 8117504237917893689392) (lf 87650737709102135901454371)) (node (lf 34638576148527) (lf 917588) (lf 34638576148527) (lf 34638576148527)) (node (lf 139103322218701) (lf 1026943867859796064) (lf 139103322218701) (lf 139103322218701)) (node (lf 1040481) (lf 8117396131735627300876) (lf 1040481) (lf 1040481)))) (node (node (node (lf 1630343) (lf 3522875) (lf 990879888884596768) (lf 1630343)) (node (lf 90673421238059478307651596) (lf 11543085084) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638012101) (lf 918829989012013102) (lf 15638012101) (lf 15638012101)) (node (lf 1071984270166999206) (lf 15234924638) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 927837190347636870) (lf 3285391) (lf 6051252716781923729434) (lf 927837190347636870)) (node (lf 12282388627) (lf 1135024762163740700) (lf 12282388627) (lf 12282388627)) (node (lf 1071970524325265550) (lf 1144014369366868022) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1957999) (lf 1022435873809694758) (lf 1957999) (lf 1957999))) (node (node (lf 14563877015) (lf 16644104312) (lf 8117459193125526880288) (lf 14563877015)) (node (lf 94905178124557991190806554) (lf 136351522422836) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709622509769) (lf 1117010363385823316) (lf 123709622509769) (lf 123709622509769)) (node (lf 2039929) (lf 5903597691702104670220) (lf 2039929) (lf 2039929))) (node (node (lf 125906229469349) (lf 1144026464464650316) (lf 7674737350748855124028) (lf 125906229469349)) (node (lf 516153) (lf 139652607492186) (lf 516153) (lf 516153)) (node (lf 12913153249393756520526) (lf 9372063007504822370404) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3383707) (lf 747678911533727758) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1646725) (lf 3375437) (lf 990888684977618992) (lf 1646725)) (node (lf 8707709976289488486540) (lf 17046683676) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679437) (lf 9372080992216517935150) (lf 1679437) (lf 1679437)) (node (lf 1117020816129425576) (lf 1022408385213284378) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10805715085) (lf 3375485) (lf 6936804518712649908250) (lf 10805715085)) (node (lf 134702591025301) (lf 1144039658134208540) (lf 134702591025301) (lf 134702591025301)) (node (lf 8265082710607389065360) (lf 1144016568390123578) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1144045712428351662) (lf 1022420481854636088) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 120409073868939) (lf 94566926385196) (lf 7305739405685070168100) (lf 120409073868939)) (node (lf 33539064504365) (lf 123157785346106) (lf 33539064504365) (lf 33539064504365)) (node (lf 104576584825608357357961242) (lf 136347495825492) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1040507) (lf 1044916486806503436) (lf 1040507) (lf 1040507))) (node (node (lf 127005875364007) (lf 7516880901) (lf 8560226107782356140102) (lf 127005875364007)) (node (lf 13356277955) (lf 16643981424) (lf 13356277955) (lf 13356277955)) (node (lf 53332555735073) (lf 1022408384273760268) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211543) (lf 7231916388498450808846) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 792716007721795606) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 1026943869403299936) (lf 11879653541) (lf 11879653541)) (node (lf 56630687948871) (lf 837764096207568940) (lf 56630687948871) (lf 56630687948871)) (node (lf 811043) (lf 1022418280012775438) (lf 811043) (lf 811043))) (node (node (lf 13624369291) (lf 3359067) (lf 1044939577087557694) (lf 13624369291)) (node (lf 8781505959783715651750) (lf 927853678659469340) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306960629957) (lf 8412724202890844700724) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941707) (lf 1022420480244023328) (lf 1941707) (lf 1941707))) (node (node (lf 7748434236364146507923) (lf 5637373957) (lf 8560036935707285307424) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 125355869110316) (lf 105015777091735) (lf 105015777091735)) (node (lf 12544308438262711230546) (lf 9298167931624653324364) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2007219) (lf 1022425979815510078) (lf 2007219) (lf 2007219))) (node (node (lf 10478164998020239958028) (lf 98964972896308) (lf 7674701315354766327856) (lf 10478164998020239958028)) (node (lf 103916332548268) (lf 119860592590926) (lf 103916332548268) (lf 103916332548268)) (node (lf 68725987057749) (lf 9298276023513268551766) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114808558) (lf 738667311011233804) (lf 17114808558) (lf 17114808558)))) (node (node (node (lf 565253) (lf 3424565) (lf 84672328220698) (lf 565253)) (node (lf 12550791339) (lf 126452763590758) (lf 12550791339) (lf 12550791339)) (node (lf 5436416069) (lf 9298167914032467279916) (lf 5436416069) (lf 5436416069)) (node (lf 8707908163813707907236) (lf 138000521658416) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1171471) (lf 3506533) (lf 5903651740395191353366) (lf 1171471)) (node (lf 97318457376912) (lf 117653516222492) (lf 97318457376912) (lf 97318457376912)) (node (lf 100949364644900102929465358) (lf 1026920777310175286) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389501029) (lf 1022425978070679588) (lf 8389501029) (lf 8389501029))) (node (node (lf 963870386017198214) (lf 12483354682) (lf 7674692299359418548256) (lf 963870386017198214)) (node (lf 136901614280873) (lf 139649654702126) (lf 136901614280873) (lf 136901614280873)) (node (lf 972895731106496662) (lf 963883577471844430) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16980582645) (lf 124807858077766) (lf 16980582645) (lf 16980582645))) (node (node (lf 12013887651) (lf 112155823800325) (lf 7231970454783723536440) (lf 12013887651)) (node (lf 140200551866551) (lf 119861129461846) (lf 140200551866551) (lf 140200551866551)) (node (lf 138553297944780) (lf 1117015860944175200) (lf 138553297944780) (lf 138553297944780)) (node (lf 1024113) (lf 7231979437793722482700) (lf 1024113) (lf 1024113)))) (node (node (node (lf 598021) (lf 3547567) (lf 846766899831734308) (lf 598021)) (node (lf 103915460059301) (lf 12482723868) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302231115) (lf 1116988373153251374) (lf 5302231115) (lf 5302231115)) (node (lf 66527500755045) (lf 1022408384944848918) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288473615) (lf 3482023) (lf 6936696432321592819738) (lf 3288473615)) (node (lf 33538930286629) (lf 1035947767908483100) (lf 33538930286629) (lf 33538930286629)) (node (lf 62128917192783) (lf 9371864826031473524794) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523735143) (lf 1022418282294476848) (lf 8523735143) (lf 8523735143))) (node (node (lf 12416458905) (lf 17046741118) (lf 936836689732173856) (lf 12416458905)) (node (lf 103916399583387) (lf 112162400469046) (lf 103916399583387) (lf 103916399583387)) (node (lf 136904298930377) (lf 119854284357716) (lf 136904298930377) (lf 136904298930377)) (node (lf 66527500640313) (lf 720657313635237900) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8412526037914533249156) (lf 963883575726948357) (lf 972880879913992252) (lf 8412526037914533249156)) (node (lf 4094107697) (lf 136354475212896) (lf 4094107697) (lf 4094107697)) (node (lf 53332690051153) (lf 9298276032309361573990) (lf 53332690051153) (lf 53332690051153)) (node (lf 3260681) (lf 936830095883632654) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1384601) (lf 3539277) (lf 882806691967041592) (lf 1384601)) (node (lf 34637904994343) (lf 1135001672419213340) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535388872717) (lf 9371765743541136310324) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117020815994978472) (lf 1022420479841370138) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 14027071633) (lf 3473789) (lf 8117414153830718210074) (lf 14027071633)) (node (lf 9002857885867424759972) (lf 1144040757645852700) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008921229187940496) (lf 927853680941187148) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 62129454063665) (lf 1022425979412856888) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 119859250946186) (lf 1144008871808172037) (lf 7674692302657953431590) (lf 119859250946186)) (node (lf 68723570860077) (lf 136351925076026) (lf 68723570860077) (lf 68723570860077)) (node (lf 1126020867820241050) (lf 1144052852273938516) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2089211) (lf 6493947545257412608012) (lf 2089211) (lf 2089211))) (node (node (lf 8486322024707362447494) (lf 139646433132549) (lf 8117540284307098763344) (lf 8486322024707362447494)) (node (lf 14161633475) (lf 139654620758136) (lf 14161633475) (lf 14161633475)) (node (lf 6510288929) (lf 1022420478901846028) (lf 6510288929) (lf 6510288929)) (node (lf 3326231) (lf 8560081961807954444302) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1597573) (lf 3260711) (lf 936831195797913622) (lf 1597573)) (node (lf 15637815465) (lf 1144037459580928096) (lf 15637815465) (lf 15637815465)) (node (lf 118211393151171) (lf 9371864818334892130348) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859747) (lf 1022435872199081998) (lf 1859747) (lf 1859747))) (node (node (lf 42334217805837) (lf 3490139) (lf 936857584076980294) (lf 42334217805837)) (node (lf 8781505959233624260750) (lf 1008918473160097820) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8117504253868195217548) (lf 1026919678603984948) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958091) (lf 1022431475360464928) (lf 1958091) (lf 1958091))) (node (node (lf 98966046916740) (lf 7516422149) (lf 7231916398394055458848) (lf 98966046916740)) (node (lf 855785096552530070) (lf 139649520484396) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1761367) (lf 9150621000632472748108) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 124807321206846) (lf 1859763) (lf 1859763))) (node (node (lf 10625756950164750401552) (lf 1026920777309929477) (lf 7674728336952530599984) (lf 10625756950164750401552)) (node (lf 138551150149804) (lf 13825343566) (lf 138551150149804) (lf 138551150149804)) (node (lf 68725987057693) (lf 9371954915616207143002) (lf 68725987057693) (lf 68725987057693)) (node (lf 8523849849) (lf 7010555458514021908492) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 1613957) (lf 3408183) (lf 792721505279934496) (lf 1613957)) (node (lf 1417261) (lf 138547391594608) (lf 1417261) (lf 1417261)) (node (lf 7047094345) (lf 1135001672419770412) (lf 7047094345) (lf 7047094345)) (node (lf 57731273252903) (lf 124807321649214) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81605370723237347941498886) (lf 3424615) (lf 7231916392896497319958) (lf 81605370723237347941498886)) (node (lf 3959857203) (lf 126450682986524) (lf 3959857203) (lf 3959857203)) (node (lf 131405666967695) (lf 9150548930943806783542) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389500973) (lf 124805576376356) (lf 8389500973) (lf 8389500973))) (node (node (lf 3825410071) (lf 14630838362) (lf 7969849211738563002400) (lf 3825410071)) (node (lf 1116994424628740248) (lf 113261777895476) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 53332287348821) (lf 9371954909019137376334) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980549813) (lf 124808529166416) (lf 16980549813) (lf 16980549813))) (node (node (lf 55528894341157) (lf 1008918475777507404) (lf 8560136028093227171896) (lf 55528894341157)) (node (lf 1144019321196298414) (lf 136353804124246) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 69825498701915) (lf 9372081019704308629600) (lf 69825498701915) (lf 69825498701915)) (node (lf 925793) (lf 882782499087351820) (lf 925793) (lf 925793)))) (node (node (node (lf 79791760605869320014184452) (lf 3293509) (lf 855775198598119462) (lf 79791760605869320014184452)) (node (lf 103915728511117) (lf 14362001436) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980291) (lf 8412697177994545545262) (lf 13758980291) (lf 13758980291)) (node (lf 108807751456828358694338600) (lf 1022425977131155478) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5435957261) (lf 3473779) (lf 8117288053041151606810) (lf 5435957261)) (node (lf 11363716799950966136868) (lf 1026943867054456860) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 101553901350691461298487312) (lf 1144016568389894202) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8523735087) (lf 1022424879364341808) (lf 8523735087) (lf 8523735087))) (node (node (lf 50031738724379) (lf 819749699107340332) (lf 8560262115688654241824) (lf 50031738724379)) (node (lf 9224227824150620029082) (lf 12214730806) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1117015867454570648) (lf 123152819290196) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136905641107641) (lf 828743704692326412) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 56628540203047) (lf 113258758275150) (lf 7969930293024530235454) (lf 56628540203047)) (node (lf 499761) (lf 15301738596) (lf 499761) (lf 499761)) (node (lf 6510338137) (lf 1144052852273938544) (lf 6510338137) (lf 6510338137)) (node (lf 3244301) (lf 675618015739559950) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1138699) (lf 3342673) (lf 1044936278552674360) (lf 1138699)) (node (lf 91277957943850287122169894) (lf 837768490630152220) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344237589254090412032012) (lf 918833287546896436) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 909411) (lf 1022431474957811738) (lf 909411) (lf 909411))) (node (node (lf 1812127763) (lf 3383707) (lf 936833391197290522) (lf 1812127763)) (node (lf 9002857885867424645268) (lf 1135043453861691420) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6107619411) (lf 1008918473160163404) (lf 6107619411) (lf 6107619411)) (node (lf 958547) (lf 1022438074040942648) (lf 958547) (lf 958547))) (node (node (lf 33537319477275) (lf 981880385204600878) (lf 7010591507102250238000) (lf 33537319477275)) (node (lf 8389107765) (lf 13690896460) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 9298140915524447191126) (lf 1810525) (lf 1810525)) (node (lf 8389369917) (lf 8117261023746805940236) (lf 8389369917) (lf 8389369917))) (node (node (lf 3288670247) (lf 1008923973335646294) (lf 1044949469739335760) (lf 3288670247)) (node (lf 55531042086981) (lf 7895990184446622285868) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709890961569) (lf 1022431474018287628) (lf 123709890961569) (lf 123709890961569)) (node (lf 3375389) (lf 8560136005003482988558) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 548869) (lf 3211553) (lf 8117459183229922230286) (lf 548869)) (node (lf 3825606697) (lf 1135024762902249558) (lf 3825606697) (lf 3825606697)) (node (lf 125907840344261) (lf 6862999537914772619308) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709823844512) (lf 1044959917515800588) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 10403029131) (lf 3539285) (lf 990895282047385660) (lf 10403029131)) (node (lf 97318524477583) (lf 1144013269854748700) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510062301387) (lf 98963563380788) (lf 121510062301387) (lf 121510062301387)) (node (lf 811051) (lf 1044959918455324698) (lf 811051) (lf 811051))) (node (node (lf 12013707411) (lf 1089564) (lf 8560280126788628873242) (lf 12013707411)) (node (lf 65425170161703) (lf 100067101294636) (lf 65425170161703) (lf 65425170161703)) (node (lf 14698569875) (lf 8486466156383682871372) (lf 14698569875) (lf 14698569875)) (node (lf 974899) (lf 1022425979681292348) (lf 974899) (lf 974899))) (node (node (lf 33537319477261) (lf 1144009971924451374) (lf 7231970450385677025328) (lf 33537319477261)) (node (lf 68723570810925) (lf 126457528238156) (lf 68723570810925) (lf 68723570810925)) (node (lf 51133398294605) (lf 9371972927815693402198) (lf 51133398294605) (lf 51133398294605)) (node (lf 1139548161054703804) (lf 6936696424625011425292) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1597579) (lf 3457325) (lf 828747003764080666) (lf 1597579)) (node (lf 3959791659) (lf 125353251962980) (lf 3959791659) (lf 3959791659)) (node (lf 8486466157489772093574) (lf 1144008871808499756) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 107598382910851810972958756) (lf 124804905730074) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 112709673787531) (lf 3342687) (lf 990906277163663440) (lf 112709673787531)) (node (lf 7583703085) (lf 963883575726948380) (lf 7583703085) (lf 7583703085)) (node (lf 1695823) (lf 1135006070466281524) (lf 1695823) (lf 1695823)) (node (lf 1663147) (lf 1044959918857977888) (lf 1663147) (lf 1663147))) (node (node (lf 84023517546404981246148614) (lf 139646903238684) (lf 8560081971703559094304) (lf 84023517546404981246148614)) (node (lf 3825655861) (lf 113261375242286) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215151174) (lf 9372062994310682837068) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121131061) (lf 1022435875822960708) (lf 8121131061) (lf 8121131061))) (node (node (lf 123156108083344) (lf 102260219002885) (lf 7674737344151785357360) (lf 123156108083344)) (node (lf 4228309039) (lf 14630469716) (lf 4228309039) (lf 4228309039)) (node (lf 123709890977997) (lf 1144034160576168026) (lf 123709890977997) (lf 123709890977997)) (node (lf 1040505) (lf 6936804511016068513804) (lf 1040505) (lf 1040505)))) (node (node (node (lf 1171591) (lf 3440955) (lf 891800697082265632) (lf 1171591)) (node (lf 33538124849165) (lf 1144050653720461432) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638012103) (lf 9297969756748374245422) (lf 15638012103) (lf 15638012103)) (node (lf 131407277777063) (lf 124809334915164) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 927820697673220230) (lf 3457387) (lf 846759199626461206) (lf 927820697673220230)) (node (lf 12148170899) (lf 1008923970718318620) (lf 12148170899) (lf 12148170899)) (node (lf 8781587041621250719886) (lf 9371972910223507357750) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16980484301) (lf 1022424878693253158) (lf 16980484301) (lf 16980484301))) (node (node (lf 10268893333) (lf 1089648) (lf 8117450185926272122912) (lf 10268893333)) (node (lf 94905178124558541550665754) (lf 125356405981236) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426865689) (lf 1026938369496236116) (lf 66526426865689) (lf 66526426865689)) (node (lf 7986798679) (lf 124809334472796) (lf 7986798679) (lf 7986798679))) (node (node (lf 125905692565667) (lf 1117004866700378188) (lf 8560226100085774745656) (lf 125905692565667)) (node (lf 4228358177) (lf 14630649946) (lf 4228358177) (lf 4228358177)) (node (lf 69825364451415) (lf 1135032458745348196) (lf 69825364451415) (lf 69825364451415)) (node (lf 3449251) (lf 990868890144440332) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1187973) (lf 3260743) (lf 882802293920530480) (lf 1187973)) (node (lf 6936768500368374268044) (lf 917532) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893197963) (lf 1135002771931398190) (lf 13893197963) (lf 13893197963)) (node (lf 136904835899593) (lf 1044959918186889238) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10805715087) (lf 3449251) (lf 8117360110635189665818) (lf 10805715087)) (node (lf 103916265447573) (lf 125351842578460) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709085556937) (lf 9150611983537613340730) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718415) (lf 124806381682736) (lf 17114718415) (lf 17114718415))) (node (node (lf 10404369013426366930954) (lf 1026915279751708677) (lf 6936768495413189017636) (lf 10404369013426366930954)) (node (lf 4094124077) (lf 113262180548666) (lf 4094124077) (lf 4094124077)) (node (lf 52233044189211) (lf 126451354222676) (lf 52233044189211) (lf 52233044189211)) (node (lf 1121530463204868280) (lf 972858892768444428) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 127005338443943) (lf 123154362794068) (lf 990899676470018116) (lf 127005338443943)) (node (lf 401441) (lf 136354877866086) (lf 401441) (lf 401441)) (node (lf 6510321753) (lf 1022401787203895308) (lf 6510321753) (lf 6510321753)) (node (lf 3260687) (lf 8560009904213916385294) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 286739) (lf 3359011) (lf 990869989656068110) (lf 286739)) (node (lf 11879653543) (lf 1117012562409111557) (lf 11879653543) (lf 11879653543)) (node (lf 1026932878448541828) (lf 9371756731943835041836) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859683) (lf 1022407284896333838) (lf 1859683) (lf 1859683))) (node (node (lf 11476787339) (lf 3277145) (lf 972881983049498686) (lf 11476787339)) (node (lf 105015105904783) (lf 1116994970222805020) (lf 105015105904783) (lf 105015105904783)) (node (lf 130306960662733) (lf 981883682330198068) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958125) (lf 1130500274231050272) (lf 1958125) (lf 1958125))) (node (node (lf 14161207443) (lf 102258473926661) (lf 6494001599448057430048) (lf 14161207443)) (node (lf 105015777091763) (lf 11543412780) (lf 105015777091763) (lf 105015777091763)) (node (lf 64327403610181) (lf 9298140910026889052236) (lf 64327403610181) (lf 64327403610181)) (node (lf 111830139851395718072385586) (lf 138001326522428) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10478164998020239958042) (lf 981883680853491717) (lf 8117414165925346115632) (lf 10478164998020239958042)) (node (lf 139100906021045) (lf 139651667968076) (lf 139100906021045) (lf 139100906021045)) (node (lf 51133398229021) (lf 1117010363386036310) (lf 51133398229021) (lf 51133398229021)) (node (lf 2089087) (lf 720652912501719052) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 3440943) (lf 936833394821169178) (lf 7158066364012550996100)) (node (lf 12550774955) (lf 1144039658134208517) (lf 12550774955) (lf 12550774955)) (node (lf 5436416071) (lf 981879284283686956) (lf 5436416071) (lf 5436416071)) (node (lf 128108474179749) (lf 96766956167216) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 918813498284261508) (lf 3391845) (lf 1044953870738718808) (lf 918813498284261508)) (node (lf 97318457409704) (lf 1117005965339246620) (lf 97318457409704) (lf 97318457409704)) (node (lf 43435743043599) (lf 9372080995515052818484) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389533805) (lf 1022420480512458788) (lf 8389533805) (lf 8389533805))) (node (node (lf 118209782145171) (lf 12080701492) (lf 8117396142730743578656) (lf 118209782145171)) (node (lf 136901614297269) (lf 11677859886) (lf 136901614297269) (lf 136901614297269)) (node (lf 118211661586583) (lf 8265105228598277226574) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852564565) (lf 1022431477910601798) (lf 7852564565) (lf 7852564565))) (node (node (lf 11208532131) (lf 1116994970222804997) (lf 936845485825196080) (lf 11208532131)) (node (lf 69823216705591) (lf 16643981396) (lf 69823216705591) (lf 69823216705591)) (node (lf 1135030266232520908) (lf 9371972933313251541088) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8389599345) (lf 7231970430594467725324) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 139271) (lf 3350935) (lf 87970863104032) (lf 139271)) (node (lf 90673421238057828838834188) (lf 11677319196) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564335817) (lf 9371864819434403758126) (lf 14564335817) (lf 14564335817)) (node (lf 1071983720075411622) (lf 127558583746664) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1187857) (lf 3375473) (lf 6125039693076896153626) (lf 1187857)) (node (lf 12550824099) (lf 1144031961552699420) (lf 12550824099) (lf 12550824099)) (node (lf 1712209) (lf 9372062982216054931510) (lf 1712209) (lf 1712209)) (node (lf 7584211047) (lf 1022438072832983078) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805780629) (lf 16912449541) (lf 8560181050895361425440) (lf 10805780629)) (node (lf 105016045559987) (lf 138550545711156) (lf 105016045559987) (lf 105016045559987)) (node (lf 136904298930391) (lf 1135024762163740756) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121032793) (lf 6493893502061884063756) (lf 8121032793) (lf 8121032793))) (node (node (lf 125906229502117) (lf 1144026463994478599) (lf 7969885255928744820796) (lf 125906229502117)) (node (lf 4228259873) (lf 125359358771296) (lf 4228259873) (lf 4228259873)) (node (lf 12913288357932668993614) (lf 9372081021903331885156) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3178761) (lf 792714907807514638) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1253521) (lf 3440973) (lf 96766956126256) (lf 1253521)) (node (lf 8707709974640019669132) (lf 810742494416699420) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921925) (lf 6863008549512073887796) (lf 44535388921925) (lf 44535388921925)) (node (lf 1049465172316979368) (lf 1022413882771505178) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11879456909) (lf 3391869) (lf 7969822186842263846938) (lf 11879456909)) (node (lf 103915996881045) (lf 126451354222620) (lf 103915996881045) (lf 103915996881045)) (node (lf 941365585509941392) (lf 9372062984415078187066) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 62129856716849) (lf 846777893270290488) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 102264984453258) (lf 1116987273641295877) (lf 846766896207855652) (lf 102264984453258)) (node (lf 33539064504349) (lf 125356808634426) (lf 33539064504349) (lf 33539064504349)) (node (lf 104576584816600607743361050) (lf 138546787516500) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1007707) (lf 6493929530858903093260) (lf 1007707) (lf 1007707))) (node (node (lf 6715398561535624495238) (lf 8926396500) (lf 972886377472131142) (lf 6715398561535624495238)) (node (lf 13624713411) (lf 16912449648) (lf 13624713411) (lf 13624713411)) (node (lf 6510321697) (lf 1022413881831981068) (lf 6510321697) (lf 6510321697)) (node (lf 3227927) (lf 7305703364793423233038) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 828744804740825110) (lf 1138821)) (node (lf 12416524453) (lf 1035951068658057312) (lf 12416524453) (lf 12416524453)) (node (lf 98530627489893313900199942) (lf 9297996777246626889772) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876195) (lf 1022424877082640398) (lf 1876195) (lf 1876195))) (node (node (lf 7453250302387237781643) (lf 3391835) (lf 936856484565352516) (lf 7453250302387237781643)) (node (lf 8781442908838841073806) (lf 112155823800348) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121509793800333) (lf 8486511179185817124916) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941675) (lf 1022421579755667488) (lf 1941675) (lf 1941675))) (node (node (lf 810731505810817156) (lf 117653515763717) (lf 6789194540624220913696) (lf 810731505810817156)) (node (lf 101717107859607) (lf 126455380754476) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308436063486623812) (lf 9371954907919625748556) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056419) (lf 1022431477373730878) (lf 2056419) (lf 2056419))) (node (node (lf 1318945) (lf 1135006071070359604) (lf 855780692532379696) (lf 1318945)) (node (lf 138551150198964) (lf 123159127523406) (lf 138551150198964) (lf 138551150198964)) (node (lf 53332555767837) (lf 9372081014206750490710) (lf 53332555767837) (lf 53332555767837)) (node (lf 140204511707326) (lf 8117315066942334484492) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1155205) (lf 3473717) (lf 1044919785878257690) (lf 1155205)) (node (lf 11745452171) (lf 126452897808486) (lf 11745452171) (lf 11745452171)) (node (lf 5973286981) (lf 9371954890327439704108) (lf 5973286981) (lf 5973286981)) (node (lf 9003074083391570215076) (lf 101165002678328) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 43433863553039) (lf 3539301) (lf 6493974572352735019030) (lf 43433863553039)) (node (lf 97318323159184) (lf 119852807913500) (lf 97318323159184) (lf 97318323159184)) (node (lf 114912858300559) (lf 1035927976699134006) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315693645) (lf 1022431475628900388) (lf 7315693645) (lf 7315693645))) (node (node (lf 963870385950048390) (lf 13825531982) (lf 8117414157129253093408) (lf 963870385950048390)) (node (lf 136901614280857) (lf 100067638165556) (lf 136901614280857) (lf 136901614280857)) (node (lf 118761685827734) (lf 9298122896727891165262) (lf 118761685827734) (lf 118761685827734)) (node (lf 16712114405) (lf 1044959921408114758) (lf 16712114405) (lf 16712114405))) (node (node (lf 8338730055520019054755) (lf 112159112200268) (lf 7674692312553558081592) (lf 8338730055520019054755)) (node (lf 140200551866543) (lf 123159664394326) (lf 140200551866543) (lf 140200551866543)) (node (lf 138553499295948) (lf 1135030259722092640) (lf 138553499295948) (lf 138553499295948)) (node (lf 1024097) (lf 7674701295563557027852) (lf 1024097) (lf 1024097)))) (node (node (node (lf 204817) (lf 3178821) (lf 936838892379308068) (lf 204817)) (node (lf 103915460059277) (lf 13690830876) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107537483) (lf 1135002771931168814) (lf 6107537483) (lf 6107537483)) (node (lf 57731273498665) (lf 1022413882503069718) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5435957263) (lf 3359091) (lf 7010483408616565243930) (lf 5435957263)) (node (lf 93091568025198314593337380) (lf 1117012562409111580) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192781) (lf 9298086856935755857978) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449927759) (lf 1022420481317765168) (lf 7449927759) (lf 7449927759))) (node (node (lf 14563942553) (lf 17046757502) (lf 8560226086891635212320) (lf 14563942553)) (node (lf 105015911276699) (lf 119858981978166) (lf 105015911276699) (lf 105015911276699)) (node (lf 136904298930329) (lf 1117012562409111636) (lf 136904298930329) (lf 136904298930329)) (node (lf 113643491687329514818043960) (lf 738671712144752652) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 8412526040113556504708) (lf 1008919575289135182) (lf 8560280145480326545468) (lf 8412526040113556504708)) (node (lf 4094107681) (lf 138553498501216) (lf 4094107681) (lf 4094107681)) (node (lf 6510338141) (lf 9372063008604333998182) (lf 6510338141) (lf 6510338141)) (node (lf 3293449) (lf 81373390684174) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1646745) (lf 3440975) (lf 936849887495585848) (lf 1646745)) (node (lf 26941189316623) (lf 1144008871808172060) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132727140365) (lf 8264979113515059462196) (lf 51132727140365) (lf 51132727140365)) (node (lf 893027) (lf 1022421579353014298) (lf 893027) (lf 893027))) (node (node (lf 14027202705) (lf 3506557) (lf 846761398649716762) (lf 14027202705)) (node (lf 9002857885867424759956) (lf 136347495825436) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728595) (lf 9371873843126332932172) (lf 1728595) (lf 1728595)) (node (lf 7583965233) (lf 1022431476971077688) (lf 7583965233) (lf 7583965233))) (node (node (lf 981886983751221386) (lf 1144008872278605868) (lf 8117414160427787976742) (lf 981886983751221386)) (node (lf 68723570860061) (lf 138550948364346) (lf 68723570860061) (lf 68723570860061)) (node (lf 1126020867820175514) (lf 8265123247394833252438) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2056411) (lf 6789095450437302304780) (lf 2056411) (lf 2056411))) (node (node (lf 8486322024707295297670) (lf 139646903238740) (lf 972891875030270032) (lf 8486322024707295297670)) (node (lf 8338874188302428700867) (lf 139654889193596) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510223393) (lf 1022421578413490188) (lf 6510223393) (lf 6510223393)) (node (lf 3162395) (lf 7674692289463813898254) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1138823) (lf 3309863) (lf 990874391326457878) (lf 1138823)) (node (lf 15637881001) (lf 1144037459715145824) (lf 15637881001) (lf 15637881001)) (node (lf 127008023109831) (lf 981879282807242796) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 1022438071222370318) (lf 1876069) (lf 1876069))) (node (node (lf 80999653353768227677749252) (lf 3539291) (lf 990900779605524550) (lf 80999653353768227677749252)) (node (lf 3288719405) (lf 112157702848540) (lf 3288719405) (lf 3288719405)) (node (lf 8707800064226900869260) (lf 9150611980239078457396) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958059) (lf 1022435873407041568) (lf 1958059) (lf 1958059))) (node (node (lf 98966248267908) (lf 8926396444) (lf 7305703374689027883040) (lf 98966248267908)) (node (lf 828762948696850582) (lf 98967723868206) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 52232775721031) (lf 9371981929517390020684) (lf 52232775721031) (lf 52232775721031)) (node (lf 1728691) (lf 138001460740158) (lf 1728691) (lf 1728691))) (node (node (lf 10805772432) (lf 100064484524086) (lf 7969876242132420296752) (lf 10805772432)) (node (lf 1564735) (lf 136353267253326) (lf 1564735) (lf 1564735)) (node (lf 68725718556749) (lf 8486529214475047567450) (lf 68725718556749) (lf 68725718556749)) (node (lf 8523849841) (lf 7231916387398939181068) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 122887) (lf 3424567) (lf 828750302298964000) (lf 122887)) (node (lf 26941055131685) (lf 139646903238768) (lf 26941055131685) (lf 26941055131685)) (node (lf 7047159881) (lf 1144008871808729132) (lf 7047159881) (lf 7047159881)) (node (lf 108203214782563847118798918) (lf 124807724302404) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 96216999387275) (lf 3457383) (lf 7674638250666331865110) (lf 96216999387275)) (node (lf 3959873587) (lf 7516880924) (lf 3959873587) (lf 3959873587)) (node (lf 113813078204559) (lf 9371909859828724056118) (lf 113813078204559) (lf 113813078204559)) (node (lf 7315497005) (lf 1044959919126413348) (lf 7315497005) (lf 7315497005))) (node (node (lf 5972893719) (lf 15033475168) (lf 8117423164328507850784) (lf 5972893719)) (node (lf 1116994424628641944) (lf 12080283700) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 66526426882133) (lf 1026933972255146062) (lf 66526426882133) (lf 66526426882133)) (node (lf 16443547829) (lf 1044959922079203408) (lf 16443547829) (lf 16443547829))) (node (node (lf 88253503491431971867082756) (lf 1026932871938015237) (lf 7674701319752812838968) (lf 88253503491431971867082756)) (node (lf 139650796044470) (lf 138552827412566) (lf 139650796044470) (lf 139650796044470)) (node (lf 53332690001999) (lf 1035953266137808996) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195139) (lf 8117459182130410602508) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1187975) (lf 3342661) (lf 936839991890935846) (lf 1187975)) (node (lf 130304812916909) (lf 14630469660) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698520779) (lf 981880383795314734) (lf 14698520779) (lf 14698520779)) (node (lf 108807751488355205353373736) (lf 1022431474689376278) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 3288604689) (lf 3506547) (lf 720660609083113498) (lf 3288604689)) (node (lf 103916265447603) (lf 1035951066443415580) (lf 103916265447603) (lf 103916265447603)) (node (lf 101553901350691461164236816) (lf 9371909862027747311674) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7449731119) (lf 1022425978875985968) (lf 7449731119) (lf 7449731119))) (node (node (lf 50031738707987) (lf 837764092583575557) (lf 990879885260718112) (lf 50031738707987)) (node (lf 9224218816401005428890) (lf 136351656640566) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1117012018962432152) (lf 1135030259721961556) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136904835801273) (lf 846758103201841164) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88858040197222780681601030) (lf 1135020364721520718) (lf 936853182406590526) (lf 88858040197222780681601030)) (node (lf 499745) (lf 136354743648356) (lf 499745) (lf 499745)) (node (lf 53332690018337) (lf 9372081032898448162936) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326221) (lf 5903651735997144842254) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1006739467) (lf 3375445) (lf 855787293226025020) (lf 1006739467)) (node (lf 91277957943849737030778894) (lf 918833285130780700) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827885064449117683724) (lf 9298077846437966217268) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1007727) (lf 1022435873004388378) (lf 1007727) (lf 1007727))) (node (node (lf 3422740499) (lf 3408255) (lf 8560226083593100328986) (lf 3422740499)) (node (lf 1499191) (lf 1144050653250650140) (lf 1499191) (lf 1499191)) (node (lf 14698602707) (lf 112157702914124) (lf 14698602707) (lf 14698602707)) (node (lf 958515) (lf 990893081346408504) (lf 958515) (lf 958515))) (node (node (lf 51129505521691) (lf 95666438012974) (lf 7674674293757002055728) (lf 51129505521691)) (node (lf 4094009373) (lf 117661435084876) (lf 4094009373) (lf 4094009373)) (node (lf 53332555817045) (lf 8412724221582542372950) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852565098911132447113276) (lf 693631314737446924) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3825541159) (lf 1026938369496236037) (lf 990910671586295896) (lf 3825541159)) (node (lf 97926090784102505085681668) (lf 8043564137036567134252) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709890896033) (lf 1022435872064864268) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440925) (lf 855762000834707470) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p30532 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x56419c51df8aae182a8edc33100f5428682490479f9612ac8234fd7a1523f5c25590a09fff3ffc8ef84ab23b54c76024804b06454c6e2d0931987fa426298bc01f004205c298ad3150b42163c6ac53159582161c56c53138c261b643a481dd0c814c46389852b0ec9209e46a8826a4071164901530f882a3cd213fc6d90e92077413f527b845249ea905c22924154c3612986a890f3235443c53078a521c82463c1bd2619210e0de930688e300e471e446f8d6e1cc4308877104520af41a28843109223f446a88ad118e188c346847108de37f2981c5ff03514bfe39c92fea57b4af4981530d8d721844398837905760c9c312930b85ae22ce45988d5106d4c26113836724f54c1e39886110d720a7c11283790c4a092c982c8b111ce2092981c2bb064e0c2a980c831109148a6914870ea5ff00e401d82c1065e0be297ec1fb1da54ba6974805c814b017497480a4a5f7019c03582aca5f31a7c135485189e2214245ec8bd11ce21da97bc2c906354bd646a88b28fa7238c3e9805c901b21f40ce884f10194b2e02e92cb037d4bce45888e711e54bc614281f0a5df222c3f5c8e90fd54bb62ab807aa5d722fc44d52d382aa4b4a46cc8f111b21c3a96cc19d25b21fba974d2d70fa133f62c18cfca5cf35442cf8d0a99fb16342c48cfca5cb011c02684cca5c74b8c68ad2e51a2a161c6af52e58afe160468152e39b36343c2c98d58900f053409847db900e1f6a970c42509994b7e15e82bf18e520fe473883e981b0dec1bf8c0ca5bb1cc446dc8e711b61c3a446c8e311194b6e40287e191d21f8296cc8e3101134de96c8d371af94b662e385cb1a754b5e47587daa5ab055c969c0f300f54b462278760a59f03d403d52cd90fe1452965c8130fa14b26172926ca58f0b9c1cb4a33946228cc03d490381d601ea44ec15900f505d63a285c709fa15b444e88ab1096240c1a486830f2505ce0ba802302e54b162a785329a6f172469b4375844e0dd41a452c389fe0fcc21052c186460c6c085814b026521364268855113d1e5e3ba86e10f2d22264738888a4631dc40ae858f24614afe42a884ca57b210445fc8d5117d49f6346927d10914aee27888eca4f71dc41d0927aa5631de495852b9a4b21aa2940c61325014ade07480c6a56b1a8438d8578a567105431f52b186b61c543c352238b361afc04e9222a55f05fc81552ad8cda086c1a052ab88b6126a954c44d00f51fde47487f68fab1f5402e52a78c9219c2952c8c70d194a8e2d487890e2615ca946c7790e3e0b3c168928d0af523be282802e8f8b1f1447752a1846a1aa294fd28b0d5115663bc83b70ab1225647e8894a4431de40b6846b24421de411d816d06bd1576039807703411566374879a8567156403b855c855f0acc03882aea53b119c231802ea5371864371841f0c9d4a661dc8796918b186430e81f08f9b1f34462868ca52f1dfc94ac68d11da23f4462529390e622ac414489791e2225a948c46b25194a3e04a816b251b11a4017528b88c211740175289805605c21fac09507ea044c017528787221b2413452598c361874017521791ea21c646a8870908b16b490b47c98d66134c22a809d0901190e3659258895f13ec2c3856a84ff184c42288490f8a1f2441688bb118e09fc32184af0d194a1647388bca5070894150827ca5031054321527f81de0ad293ec8d5118d49ee15f8344a4f313e42935277912a23f4476483191aa20c293ac1ef0dca07ca939c04b03de1b9491a47d5919a1f52938c2cd0e42043c18e526f87da108a936c03b041a06bc0ea42fd862a0ce2179c2f30e2a0bf2935c0f3035102b601b825d0159201e475880682cf13fc2ba416582ce00240b252698212041c390526785860d6a932c0390e72047a931c71f0a61498601c815100f54946324844724a1497e0d781d2a4bb083c1068268a28749748a4843522ad10be8a1842f085a45128a1d14b086a450a92ec43d0872451292dc4410886126a92cc779045e1aa2926c22b249949460259250a4af012c108807a822f041408b525587761ba41df5253820a054408b525183e600b4212524f82aa067a926c6e5052d492e37986f722ad492612e82b6a48f1dd4390524584c248e2921c33f06721ce417d524185ca0ce291fd239015e1b2c134523d86a205ba91dc0ed033d48e601b80ac902723ac4095235841a48d291bc155034d48d602581af03e521864748860a467139c03d523186961c342b7522f837a0e143e3522d8ee61b0439d8786a457114403d46778cee1dfc47687cd1086235c1a286870e1d19de33b867b0e1e0d14914c8db11ce211a913c103023948463bb92108f8f16841fe872f013a184431488b10f8e4836412886f241a1a2c24148c980de156a3e5c8730d1a1f2c46452258dd61332278c8fd108513ae275807309e1488e26884550901488638f857a834b06942bd521f883a00ba906c6bf2419482630887310d72482290ec2c305f5486e30b8630a4331fbc47187e4a42f1b1c3c5521588961d82909c77709fe48462328572a40b1ddc902520f91e22112906c09d049d482e15e8344a41306f431452078fc223a443d520588ca0cf627f857a86770cf403a833aa4071dbc27d85890ad548061f684410e6e103247dc8fd11f506962828507005d068e0d1806f034919b60378075056d19ae33580790cd9) (ReplayFast.packedGroup 6 0x4eb61618720a7570d7c11a83c2a753022491c532f88be4cba9d3c80103214e9620f84c2a7470fc420453a18dc230f29cfd2f50c454e763288760a73706cc0e85399871214649cbc77f272b221447b539381d60a629c8c3ed08414e3e1fe851108f64e364388882a71716b49ad46638aaa198c3b05389833e182a9c3c3890efd217e1ff885f00b94e16360873b0f094e0e22284470ec118c63338630a6bb1b049ae536787fa4d9a9c0c08d01894dfe39a92d308a61d929bec38f07754a5e22a9296a6f7052c0985249a49200ac211537982b2158a9bbc21f0cdd4dd60e7866ea6e7086c19c5371846a0d6a9b7c2bd068d4db604680cca6d749a408d53698b52484a91ec6b724794d9e2c392a3095d4d960e782f491ff23fc44b84aea4ef49dc3bf53638d7a1dfa9b0c73905ed4d7e3f587c2a6bb1cec90d523f80ea154c3b4923f0ec94d6e3638784a6b3023406353578d2a1e129aac4e108b6130a9a9c58126854d463748c3ca69f188c288888511694d362d88784a6971b1c2d58784a69311942d48572a68f03ac06553458d8e1e1a9a1c4570ad54cbe2d38572a5e31a7461e52978ed608a41bb9296a5c308540ec52d38e6a1d8a960c21d0cdd4ace27d92a588b215aa951c5112533220444c5283821604c2924c5370a62140c098524189fe15ca91fc7370cdd48f61fe862290ef1ad43bf452790ee2224293523181d2032a262c69d0989482e1f6842491fb1b9c61e44af88ae12ba052c031014919de3b586768123011c04848f18c2e4cba475c01f25c123a622b923091cf4c7496041758ee205d20d2c7770349238e01b923e8c63185c31848e18e8e4aca46fc77725451f1e35f87c691bb1dd494c48d78ee2482a46ac04b25e1234e10d92d286eb1dc41ba42fd82960bf2466c6d3250512be3b784ae9197085c92048b9810e48f2457c0ef24910d263b883488c471844311463f8c2618fa0e0c0330381070e01981c2837f00cc0df4401806a10021ffc03507fd100e01a8402814700c4051409f8062027a050c0310141049e0208126824b0104092412b808204aa094c0410251048e0208122817300fc05c40bd807e02f205dc03f0175078602181e083c7010c0f141df8086077a0f2c04303c9106602284188837011420d4417808a105a320c6130c81208e4788822915723c445747d791fa1f5a0d6c8fd0359219e47e88b8903b233440e47e7919a1f9a432c8cd10cd1f0647187c090b7238c42d481b91c6206a3f7c8e30fdd215647188649077215441d482b90aa20aa401c85510052216455888490e722ac439480191562002461c8d5254922c646a88d2906b239c41a488191ce2202453c8e71161213e42788a690bf213c42f4893909e224a43ec84f10f921ae427886a914b2294461481f914a207a40ac8a510291efe47587be90b323ac42c47f991d61fe240bc8e9102d1c3e470870e901f237c38747d991ba1c3a3ebc8d70e1d1a36465868c835b203c0d6405d8fb201723e8c7d700b91f3e3e8805c8f871f3c02e40158f8600523e0c7c100291efe3df8014a6830ff435b872f0906026413781b90c510d163b88344869b1dc41a643478ee20d1a1a5c77106951dfe3b5877e8f271db43c9456b8ede15aa2b6c76f0ad915be3b7856e8c4b184431246278c22189a314c6110c5148be35f922e900f012440352b7808e4ada961c04d258549ce1069272a4eb012c93a40ad81de02b2937c04d24dd4a1e1179286908b1dcc422433d8eee0cf20b3c77702cd499e3bc9266a4bf083492f52538072494a928c21324a1045e01c811683df012c0f741f1809607c20f9c04b03e507de02581f6884b01342124429809a10a2211c04d084510860268420884f013421347998eea1e623cdc7750f3507d602581f483a700ec0e945778eee15da2bac7770ae90d863bc83608af71ddc2bd45738eee15ca2bcc7770af11e263b98788816300dc05840af806e02ba0dbc61d036d0fde30d83f6823b00e408e411980720462064c0470191033602380cc8c9f186432752278072489a099c049026504de0248136826b012409a40cb808e032a062c0470189031e02380c6816700dc059411b8072046a098c0490261047e01c811e8c67185c319464d8c321932325c6190c95074601d81d083b300ec0ec41d5807607520ebc03b03ad102e01e840a881300f4204440f807a103a206c03d0819104601e841086b71de41ad435d8ef20d721afc77906bd18d630b86348c6f185c31b478d8ee61e323c5c7730f151e1e3b987868f0b1dcc3c25337808e4cda95ac7772569231602588c4a40300f490047958d261a3c3ca4c3d8eea1e52048c0c5011e02443544c03987a0a941538c02987b319c14f8c3ca67f109430d83f30e414cf6351823b04721c8499dc5010a0600ba8b6d17122f60c0c85d5165a2ca44a41f19118a2cb0f941f3917a918f0c9c46381bd22da18f48b2533781d612dc99b53398e221d8299bc091018d4cd639b86170c661d8c10b931ea6671ae40de824aa64b4c94998c04d0a6d4cbe30e86a303aa09aa996c3e5224548561f183e72261476e19991da8c631cdc90a8630a6570f941f38f9902f64382994c533264f1c4c3b252e1804e119c97053258a6e14cc1f98422a62b055c0d452ed8aaa4bb2550d3151542340c2c58d0ea64705340a58764a6431c5498fc7610ec6)) (q (ReplayFast.packedGroup 6 0x2e405181bf08de07024ebc6990d421c6c30c8049008e013450b8539099a27f4a8f89d6aa7b1b243c783910726185c30c83c1077e54f430b861d06260cc40ea95490556476c3d58a18aa931a64351826b052e00dc07291daaa8f085c0ea5545892203c427a55439d4a0f9c77355418e62188416b553f8c2e18649bb553da5a619bc388876525a601c410e93152a7754dca9cce9307c63a32a9bc3e507ce3b52a9acf351e86148c7325531872254c26fbd5331d2e0f9c76d825d1bee05ec73b92531c7954cea929236aa631eac671552f843e0ce2a96ce871e9206247278e072a5704140439258aa53185c30c952780ee01d4337552580e203cc07688f0aa4736ec5ec55218e221e126ddc699187936d66dd8db4aa3f172c9874dbb8d3230f43d58dbaaa3b1144a8dc0f709e5546639d878caa2f1b9c3cd52a7888e4a9aa8ac68f0d2e0a62a89c6c524354a9e10992a6aa230fb4206452f8a5e1c82a87c21103e554363248760aa1706bc0e8550981de48e211cc2cf04720d6aa83c6370432486a8b7c6cb04dd3ece7d9916f04864642a82c0ef01ee127a9e3c0f5278d540e22f85a70aed4a3638f928caa031a9c11c823b034953fe07993148c470ff431154fd842e0762a7dc73528194fd61c793f491c3184c47054f9829204caa7bc2bb0e961f5aa7ac73526950f26890913b079244b2a79c14b02694a362bd846b251953c627f8530838b0714a6b54ef88be0cf2a76c2a7049553ae164835aa9d31f3441054e7a5ea226a311c62308f6539643988b4a9c708640ec54e185761f5aa6fc6cd187953763ba94db85821c82a6cc22706894aae27092aaa9af0b0c90e82f502a20462a6ac15729a703d40d354d18ca6188aa67d4cb029a04cc403852b06325322a66c4eb09ea03ac26654cb821a043ca64c7590e41531e0148023025a510aa62d2692969530e087810d0e41530604280e5247202bca3180c5297f116c3759492a97b1b9414a54bb81ce067aa5cc68f0d3a127a252c64f0cdd1276252869509392036070880d09b552de167823906bd52d60a78118a96718f40f054b1902e077c13980c4a95f00c406e87c2a95b1a5c35384a0a957114427a54a98e7e18da265c86b0fe9131626284caa94f011402090c88ac319cc03a8560a94b1144227807900ee0cfc19c87390ec1528e07b84f4a94301bc2b0549f892213d2a4ec0f109e5506e03a941aa937048c00781de9147020c451919ea9330ad410d821d0ed1525e2238426a92b1a3c34e84a0a9271b2c9f54d898ca63622a48c07900e213caa47c6530801523603f88a30175522e07b84f3291301e415a431b85820c6aa43c6e503da1932a42c6c90e7a1e32a41c48909261aa2088c111010e0d4c0bb5481917e1f62a3fc1110e4151f60d981d4a8f70864014926905e251e631681d4a8ef192433754758a3a156aa39c105023151c61888720a8df18bc206546789161022451d46701451f9e3f388a2a8db021c057546b8ace1feaa34c09302e1519e96b87e2a8cb01bc27740bd80fe02f288dd12b07c6446a3fdc0fd02c604943f787faa8c7021407280c6a8c31c7418f545f842a0752a2ec21703a5516e15d832705ad516609d919f01fa1f943f78124a55300f495454578faa01743f8886b024e004420b54558c5e1042a29c4ff0a6551462848720a89f1cbc39887231911304e609838119c948a691488d6a89b05441738340a33f020c05d44dd887610d48cf44d989b2016c26e544b88763cfaa24cf311d9a18f47a254478b9e511642787f4a8874cec29953998e5a4e62905c441241551060d581bea87f096c0e9543d86ca0de41bd8a70855b0a2407482aca87750645ae5435845e50d4a0654398f5a2bea9ffc77927fd50de0a9811ea86b1c541af541985925062a19c2d106bd50c607680b2a85f039c065542d811a05c2a15c0e50165509e1bd9426a8531cf41c782c30f0e1a5c1af5427906a5096399832705760b629eac2bb27a9508e164831c9bb71eb43dd8ddaa8430e2c9b1c72b26c5500e16483b5280650129f4c6b727d1507e15e8365068d50761b4837f1829506e03782b4a8330ecc11a8360a82f115c2415415912a1ff2a09c113282314240138170a81f1cd43b0540d8d920e443c3540b821604caa03d4071bb94f963d093e4a81305cc86b5361865e4d82a03c7a10f5a36daa02c3b50f35500e34f8360a8031b243c353ff85921c829cec53b27394fc639c93f0a7fb01bc08c4c9d8e66327464353fb8dc6107c32553f9837a1cc43124c9d8e5e32729fbc2bb11b51c1e3838792a6c30b049b053f58e7a1e1a46ec6e911b94fce39a8764a7e30cbc3b253ef8cf61dfa9f6c22b05314fae11586a88adb13ec2b653e987fa18a29f3c1cf05f54f963db8db8a7c71f143bf53e186a61c829b2c73f26c94f7e270845b274b1b8c9d253d78e5a1af49eb53dd810a00ba0bac15d02e94e1e3969386a7b7051c09853d983ba09f29ebc3870efd4f56309874911b54f4e22c845719e94f463eb88eca79f01e403a8562a79b1a9c1364d4b89fa13ec6a553cb857e0d1a9e4c14d02694f1e076849ea78b20ec38753c3842207d29e0c68f0f354ae60b6816b06b24ae29dfc1570ac601cc0d353bd85860bda9ddc35102e5098e13186a8a773052409853b78d8a18da9dac3672767089c1a453b18dd61aa29d7c22f06b5) (ReplayFast.packedGroup 6 0x1d7c2128d3f8d321a8426186171c9e38ac71f8e4d1c86390431084a90de234fa67accf513ae11bca9287110ec2185c30c860b2abf285c9bb554f9c82148c7125539918621241a555258726275caaa846f27061c449c595652a4954de038806f0681549630b861b081e39147278e2b1c7e1d3c3108bde9b8b09dc7114db180ee01e41a04da19e761bd47724cf79e8e05fc7424cf58d920e4c6d0924f13ad2bbe67a87ab19ed275e23787110d92275c57785fd0f0934262ff878495df2bbc4eb846f07261c44364938b1ad239146b48da11c9a34247128dab8292067a6d0c0672a49342638887650e36048429985210ea6185c30d840f1a9a360c51b8d089adb159c7314d69829e047a673c347031e20044254c978c2e18646b68c959ac6194c6b44af7824a4bbc2a44aef93ae11bc30b861b0e221b243c2938b0bfa17fc20787651dee3bccaaf8f032aa21bc46b68dc507fa34824ebc9d71d260e4c577953704ba37cc0bd8e731c722bc6082811c95df185c30c8aef0cd64dfc6df4aef8e223c0c3b18ae995e21ee457749d7992a2bdc23783910726185c30e861b0e221b243a8878527161d8c2d4840f13ae047c08e8075020a07541f286171d123a64734862119ce2ba40ae8da0992b2bdc1f28ea68fb71f6c0ce4af79b7e01dc1c9811f13af0f94714446f8c2e1864237874d1b62275c57b81a31d263a9c64a867108a61d4c74f4c959b62275c57b81a31d4e0874a9c4af793ae36c4aa7846f07261b243288c951d262bdca9293152aa1325630b8619192e19541968c94992f0cb464b49d79b62553c237874d0726185c30c86c913ae555475395611b55559e22494a6aac336c4364839313ae11bc3a695551d4e553cab055558c2e186410f867100ee0d026d8d54f08de185c6d89554aacb185c30e9546aac3185cab25555aace558423783930d9255a4aaa874d0436513472755698d46185c30e826b2a8e3bf2ab3d5612a9e11bc12e956707ce3ba2ab3c6171b631864ab28dab9b56196c6d855658caa19646d6556389e220caab0c46f0e9a557e30b86190cd5557601180aeaab712ec21155598c423a62aabc13b024955561f28f029a9301140208e5c9a8f185c30c8d490caa351aaa9c71b0a655546aa8874f0ea23be2aa8cf030ea63d12aa7c7bb08dd2bbe30b861915de1954573554d8336299aaa5d54b0be617b47a0554b9e7617a479c549faa62527aa99c34b0d1615baa95c6170c3a08640ea534f843209aa94cd2990a292b2e35b83fd269d28de1fe8e3e88df11bc1c986170c3a1b2451b807300e2019ca928dbf03aa36ec56594a72a6654f4aa4952b0bee3c92aa4c5f71e7d54ae30b952aaa7b17dc75b55338c2e3a9c7448e992a571ef43108ae6a94f185c30d840c959736ec0cd8aca9b77019c03880f101ee23c2565c0672a4a54ca51bc6c9072611bca958dbb294e28dc6df8a1708a62b2c0cd949f9d3a17c474f4acb9b7e0e4c5654dbf8c2e18649bb92c12a752b2e34c94390f361ef4a94871b00f24dfc40b8a1708a60ce417e853511ba2b2c55f94990a7a527c74f4a37a94e28dc6df54398f7a50e2a4fc3e70bee3b826dfc6990f7a1eb461e8afa946f1c443b087630d46066c3de87ad2a7a3a341e88e97146e01e4031806b1512527ca994a379d4e1c443b1876102b21a8c30b86190c3a075498f8e8904d60c4c01b8e8b1b7e01ec0268a370c7a3a6a6dfc6170c32205c2258e9b1d3218f43108dbeaa7b3a9c38887630ec2056430b825904363a2415a931f11ba28fc6e48a410c4201ec2258e98aa673a742f08ea4a94f2bdca5355318bea17dc79c52bd8e920e9c98981dd257954b62458449081536ee2378dbb1bb71ef46ed552b8e221b243c2552386063942a8fc0392a552bde033806903512bc630b861915d22bdc3298af0a707054408f4d6b8c2e18646b28d710ca635aa6dac6170c320194031866e88df36d42379522a5a3391c0c48de29dfb3c0c1f08ee89bef3a8477e83e11dc92b7e56f865315c1275ea99815500ce06a2238cf4902fe54b2237c3930d9254c4237847113ae09741d28edb07c60f9c77895331d2d29e679f86f71dd1275ea98846f0d920e4c4eb8df726fd275e237953107261b2496889d714f14b4623886170c321c4403888f125821d8c6fbc4711bee1eac5704a79a70654c4237847107261a8c36494a714f22a241d28e9707ca3bc2544c15900f6086c9684a7988e2186430e871126721d9410f91db03e20e946fb8ec515be29e40ee8a889bef0e946fb54a78e2254cc98a8764a70711bca9883930e3a185c30c87110d92529c15492c1263e4c742389382a94f1a64351861704d649b414a53838c2e186415591db25824b4a238c3a508e14b4610b826a8fa307c418f446f873e54c41c986990d42275ca9e807300ee01e49bf81a905fa0ce417f83130fa211bc40b8a1709861b54aa18e6585120ad250bc71108a24b4240bc711270511be34c86a108de132422184cc8fa31c6c2a8853288df185c30e807903aa01cc03b81a90856186430d84290daa3a9475e8e651da23884a53846f006604ec0d581fb03c6034c40b87c28dab2edc2e58b9688df1b5430b861d00f207540398077035210ac1b1823d1d4a3af4aa18e651da2388479a94a70066097409d81ab03f6034c31e8e050f861f4c3e88f4b00fe1f843ee881508a2))) (q (q (ReplayFast.packedGroup 6 0x4240b181611f36038409d802100521f843f58123024a0bfc28e9603084245b42539261233e03947f54163885610f4138919282c305ec040803101c204ec02087c30faa1f3cb0087eb0fee202c96b8123024a058c0b0819d2b0a028427e9309109a4d4a138ced71db210d413842f1a0c60424083802100563b5c76c814f05e2462c20395bf15423e6c26c843d086a09c48c944d981ce3fac06784d89af3467c092887b894e147421044d98062040c85d8041020a438c08481070c963b5c76c9191095a467c3f287d3027a45ecaca8720880f1364203918d08a6464c43d875122f521ee8318109020e3b5c76c95ab1ad113660399063029e06a4203918d088a4624229919300e60bc48c59063020642ec010801925da15348c885251b1d101e21582f12316418c08190bb080e462422391932be2136242bc50d231d136608190bb027e03ec09287f5112646442ed9608880f418c08190bb027e0bc48c580fb28f6215c8c3844d2326040c85d8523082604fc29d842b00e6010408290e30212192c011887b111652bc7cd80af2be6464429b857508da101c8c784a90bb6159c26c854b0cb635e242bc1032176148c215807300460fac42b88612bd2105a42bc035020642ec09f80410c963b5c76c95d285e3418c0a781032176008400c947f01ea4b3c8c6807b230e04fc21584510886464c8c4852307d6579c42b82f10a1a4c0c8c755e7a0c6040c85d80fb005221843f5841b024e100e17f95e685e3418c084810700523b5c76c84030c3e18848b381d505e21c82b08c46d2bc1583e04087db8fb60282b06c4bb018d582e22184bb0841579e31c863d2bcd58263a7854aac0f03ecb02d5f10249580607085e3008257de3ea880b033955de0789576aba71f0ca5780d72ba551fe22795f68227044ca3f55ff82b25712315c5fd02ae158a138d187081a18ac390426784ce1a5c13855e9894e12acaf455d3aba63e6aafbc15701ea56faa3dc7eb04a14a9e2929190a4eb049c265841a8c97192c8bd820b2326080ca3d9166a4334864091464ba0c6192c1638ed71db20424ad54d8f8de2363a8b8c0232471192eb0092a72bee00a4325875b0675192e0fc9193040245c40f992750c954a9e0fc8029254e57fc8c9820522ce580439b873903a957fe9538ed71db257fab01c64903e54a9e9539601a0c63b5c76c9268a54f57dc19d87131dae3b64170873f22ce07ec1029171254e464aaffc75b2bfb49a483155fb889a1032afcc447084957de76c8ed7059a57dc390959520c557de0849062aa270744a8981d489bf1bc426f55f5833a177c8c855f3892e02baaf8c521232151ee76b8ed928f6418a967c0210032112496755ef81da02baaf6c10320c557ae0769238abd3031c7f555e783e645c2af2c3ed08821022af1c44b0ab5578604080a0a5b304ec96c8124abbf087c03d55dd889601eaaedc07f2bb3034405d55d7a98604caaeac3190e41574ea608feaaba3021407280aeab9f123405755cd894e12ec8c495cb87d6149420b55c9820604caae3c30f0e41255e4ab895500f5571610f8340ab87021c47155c1820a567aadfc019004201eaadec017003e01eaad9d5b302310bae934811885c30bac1708720ab7701bc0398562ab7301bc038830f05be0ce2adbc44f01ea13b2adac11b2b67499493455b1892e1022ad7c2e103a956b610f8670ab570bb439044e589ca4bb2929c2e724a50226044808b0d5156a625680baa8df1134a37550b841a542aad3c4ab017552161f5863d08314b9e12f82aea5c70534a05526d94b2297c2e48a6c99f7039491c4aa1806e03b403d44b7896e12f435448d786ca0e8c46b458d87265212260c4c125c64b9c2ca859919f5130667e92e2897f2a8425f84c10b46167c54d44c1897e2adc2d28cfa897f16442c4858d152d0a3625f84c10d510a0e141828d0d51094629181248493092433d82508c5b18b493655a5903e078aad1c07300e2103401681d4ab43042c403559f82a60462464c0731191070e0fd81ab0385567643287d5000e105a915c0f72455566e01a84370fa956662249466ab2f020c05c559585da4e0aac9cf5302fa3d7aac8c73d0e760752237c6c90e2211bc3c35589ab12061c0be8de6ab1f09a413780ef015d55ee2918e668c4b189445588baa4bb497446a831d03e50f5e1eb8ed707c23bb21ebc3d707b63b52abac08d24b138e61fe8f2c95bf2b7c56e4d6781a651626b0c32f2ac93486abd8e389a3b034c70d4d1b8cb2358264bc6191a36325c1fe8d210ca6347268dc65b0caa346c1fe8d66a5fb55d497e8ebeab1b050c722558b81ca021406255899cea05ec6fa5587807600dc137558581b2020404f545f8c2e1874a2f558382a6158aac0c0e301aa386a6c4c6170c32363c6c48d82aaff051c0818118aafb053c0d4557b9c760b54715557980ea072c08f5577892202baabac20504023aa2965c1ab259555ce31e8f06aae338ec0be8e26aadf03640708dfcaadb125c207556b9a8e35324ebc9d71c7555a618993ecaac3007c02f80aeaaab2ba4743552585d2559267acf3f0be63d12544c0850191275e0c38de288df275c67a81590726559423786990d421a8c30b86190c361c443648785271617eca1b840f2a4a55546d895370682018c0358a89015e021426484231a7d5496ab286170c36103c30c85550a9e) (ReplayFast.packedGroup 6 0x54408f82ed05d5070620481c10819573607880b2a8b30d94a2c55b18a4603f409355ab8dd60312acec51f0952105aa2bd4572b3a000c3f88126ab4f01e4acdc073056d566639b8632ab2b1a5426455858a9e14daa2ac44d28a954660778582a40f481c26d54d58d3e1a9c26654d181e21244a3654af8c025352a50c23d056d51fe10e8ad981ee0ada55bc40315a22adc2ca8ad8a4570874915547b812a024c354546b8c8a12e42115467858a00baa2cc2bd11ae4f46ab182d8a75b06940b5802ea6e31de49d6535388aa11ea967c73527154a9e9c382bb27a1486629b93110a6147be30d86190e3614c48c9c443084546265e08ba30b8a2f328c3c14f033d45b68cf80fd24310a6e03994a085270a6c34f82928e031c0c380868ca2cf117c36385730e261e3285dc6c12a314036933873d0d2e1e32249c7770926021c95a80888bdb17b424d4ed9838e06da6c7c2c926e135e635694d09abf039c9ac4d51829e0464a3981090af12a26013802b0a0a05bc2bc487b8e2a0c7242bc0ed0b07021c91c4403880615fc2c28583158120365688d510b46366a404c0a90ff708c404b464ba01a47dc25591ee8bdb1b2c91c849c8bd31c4c3b044d9837a459a201c40315c6162455c44038b22162c6af43ff82960c5409841618faa223c2a5400d8ace2b12003c0072bda42ea003c1611dae3b64afe800d0a3a001c03c807507fe46342af81210e261c5439c811f02290ffeaf8800c83df01fc0f742f1894e031a0f7c0d10141070636186328027004c0e0400d801a4464003816380ea01c40cf400d801a438c0b0c10520c5003609d804101f6555c3f8886502c23fac0b181ef23160ffc02d84d9094e12ec20191912312461c20b82f1001a51ac8c744d9800e01c426c44e58356077a26cc023018d1226a4180ae880757348c843ff83de462c020813b01f6555c3f8816302c23fac003864b25b217441ff9187006a1f542169189097652421ffc2f1231e17648c842f1800e01e4015946683df010409d80fb2aae1fc40b187ed25ae001c03c864b0056038496c85ed231e07bc8c395b11f36584420441ef806a10d43ea4163800e01c43258023005605ec0bf90631f36463c0838109080602bc8c38491006a462c070816282c303ecaab87f10276010400380710c96008c01580d302c205ec0bf90631f36463c0838109080602bc8c38491006a462c0b1c1630fa9058607d84892321001e32580fb0056418c082810321c642ec02082f1223204ec003918b03de3fac069808302c2463413880f11f3600c40bd83ff23124a9caab87fb25b21fb43f892d70faa02842168581230e56648c743ff85e24464831810521c6001c8c58161231a09c40788f9b02f6054c1ff81ef1fd6040c85d80fb004200640159191091214742af842109ca156a244c08301a604eca2c87fb0b764b620b0c3ff05e244640f78feb01a6001c8c59063020642ec09d810521c6010432580fb005605848c48489231e56648c38035086e566c3e187f10fc235e2244c0d3027603ec015817f0bd2067496c88050a3a1f8421084a7233d0586178911903de3fac06980072316418c08190bb0276010432580fb04a210c43f887d52b3600c48c38f9b01e205821ffc2f1223207bc7f580d3000e462c8318103217604ec020864b01f6110c2278449231246348c382512b361fc20f7c0072316418c76b8ed901d605848c38271231a07bc7cd84d90fda2164244918907d6574421b846d0922215c1ff448981d6008c0158443097657442118a8909121b94a49923889b3418c003918b01d609c48c6810321760bc488c813b2c0d07be8318007231609c48c6810321760bc488c813b020a438c06c817b03de57d2138c0210032054c227807a83df05848c3803520c6040c85d82f1223204ec020864b1012202c3e9959b085646340a995be82c3001c8c59063020642ec1789119027604148718023005656642248271231e46340bf85e90812573c2368f9b01b2583a003c2f12232418c08190bb020a438c08481070c9603ec011802b01c2058c0b08f9b03de00d48c3800701ca09c48c685f3080657c496c440382fe57cc8c74271804200640a995dc800f07bc0038271232600ac83181070212058c178911901c2040c85d813b020a438c07d80291fd613648c4840709561f9442a87ef0832100c09144d983de00d48c3802b088210240f78035230e110407d864b20c60414871810321760bc488c802b020e04240b181611f36038409d846d092e463c0bf85ed101a21ec96c41ef8056418c083810902c60bc488c80e1020642ec09d810521c6010432580fb00523b5c76c87c30fc21fac091812505fe147426c91891b1e3fac8cf9597094e09cc21081ef00ee45b4ad9833e9b1f418c08190bb05e2446409d80410056041c084816301c2192c3e184d9231203ec08290e302c23e6c010801901ca363c8c6815322f7111403d4d8f81f6192c831810321760bc488c802b020e04240b1813b008203843e187eb2c0913668318103217603ec178911902761fac9538124880f020cad342718056418c083810902c60bc488c80e1020642ec09d80410c9603ec76b8ed9080e1f0c3f58271024a462428e8251231a054c22994c90abd101e01580350066461ca37916684e3111c07d864b20c60414871810321760bc488c802b020e)) (q (ReplayFast.packedGroup 6 0x83610681f0addb185c39d93feadd716ac92056e98f7236e2b73c36b06ca3262b72cbd9178617245cb56e380fe034405142378a6614dc38c871b0a0614040268236986b0dac1b38c34a5431dd437492a0adc316ac9a596df8e2615cab6ec16d02d64962a44c07329115b6e1da8798adb31b1c9fa434d8b160d32b4cc38306fa2a02b2dd65b06c108de11b86a8acff1124208567d86d2162c0ae84fb0e4a0af4b3f967c98030a9c1528c00869b1dc43a183a1057e0d34b4c56d79056227aa70c74329c14de62bf9378a7d71b2423793eaadab112c20847cb8f964d4ab69c73b0d8218dab68c03d007618da9bcc5bb25654d9e27d93669b6336c49bc566f89f259ba931c3a3166933a693181e9251d32c63288cb1290e33a2b67c87108f557de09785030229151e112829f2ca915162a285472bed5b362cf85891a215b2e16296c98d421c82b59c2bf0e565acab2dc22f07394a46b2d834a858b0b1494856c782ba15bab62c4f92ce15b0e343870b06895ace27c96b2a407171490156c18e720cbc3b356bf8c421002b0bc5892c2d5af639b9606ad7716242d18adaad731c4c2bc56b787fa4d4ab5acc390ca630ea94bc6bb0dbe4a5ab59c74b0ced5ac60ae96668c9f012c026864ead5f1a9c13556ad83be207640e87f0ad570e9c59756a996320a7c597566789f6599ab53c73f26e123360ee88cca5b74b6c0ce47db810203640bd87daad4b00d428c56a38d8618d2b50c19305b620d43ff56718c2659c2b3ac3cb031d557663a833b2cea41ec0ad8d69023e04747d6806f2ab949a6934811cac070b2cb01569f88ca15dab4ec885107108de11b8233005d5a6e1d18229069159f6196967ca76b0da4113965506d202749da83cf03215a661d093caad2f047483154e5a9ca5a22b4ac369074608a4b4756938a22221440756918c261b5c461568f82ba59ecb46c84d06915a2e27f8720ad13161ca0b5687912a5912b42c02d080a581ab41c2cd005d5a060ad834aacff54cc419468b8d160d2ab3ec2bd05b159ee0ae9644acf307b418f5533912a13c4a99567781c24b62a0ac07700ea19d2342d645282a064a1a6c34d108e15bc34288daaceb43c4578907aace705745e656718e8e236ab37c53f0a2959b6373964a869b1dc444c889f11b64afc343834cacd7112c20456458b0e591283ad07520f559a627d858b2ccf11642b7564b88b6592ab30c03b006e099a319d4a92cc218ca53ac36906ce29d2b32c027005605bab31c3f12cc31134204565f89c2116c250565d805605e29f3c73f27cd596e38588c2acb3161cb1f53f78e864fdab2bd537249d595604e86bf0499120e22a8482aca72fbc1528b32a0eb41d42869078a21f0c0c887565182a251cab27c37b169d593611782c3071a0d7ab25c4e109915926a80928d06bd591e309874903ba20f2b1fc72f07fa58fcb22c4fb2c813eb6878912f02f63eb29a0d2f510e24d02b21c1871ed9590622b856eab1f563c043826eac7f539c314563d81de02ca1f7c3ef081d58ee225840cac731b1c955563786fe1f1ab1ac37f06f6303a77fceff20d9363e1d98d8e9f373e6c88c560fac0e583c2045289804e4a229d5d3ab06b958ce86881811f053e6e7cd817b21c558c6039962f80ee067ab16cbf5065a2d42b15d091208606247b04effa04a05fc81e4c059dfe301461f4c7598ea32b41938cce89b30de426c5629842207c2b13c0f10b0558963298dd8ac4719b4b10c0f3033d52f60f694bcac3f087415b4eff854e0a7c6344efb9dfe3bec3eb561d8cb2370ab0dc11302e158662d0858b1a2131d6196832b18e9585e27d856eac2b162c85956138b1641ea602c2a5180923be3bc83610e42044c0b688eea4c70a5495b829c900f498c4038538ac2307a4149560fac0e01e422681d10c655826013850891b31dbc27d88d8ac0f18dca8381d0ac0b0b24a0c84ff02da141447381e9005d1a3622b868d11864afc44d88e89083021c0584831858620c4082921d28ba0bda418c2c329ae074c03a821702320bda185c30b04fa20c44205603846607a40db52918e3e0b1c948857aac0314142348572a46713a49194269845e09a2a5bd5e9296d54e611486d90ee254e2afec6c9184557d61bc829f2be3089499955d3a80a1a7cae955ed89fe4cbaaf4c025005205c246fc78b0d2a237a989c2a1044a53a412652b18d9208bc95846258d5a194c3129312ab9f20ac47c53138ca64c4aa6cc2bd06da536268dc65b1a35515e0209456a5731de495c533d8ef24cf299fc04d267d4b6607e92d89147034445154c780d2531a2b0c4530ac14d9e3979366a47f01dc91f48f18d2223c2ad8c13f2b615676218959ca2cf16ac8b344938922124a203c0d7080d56a606b95a8a90b10e4a424251827e0942544c469151152ce10094b2a7cb162c52746158f6a4f920d6c615035951e607795cea8d7111ca35500d871e4032404c21928f111862308808ab5f085cad755c9828e5722adbc6012b6d51060fd94409b771a446dd431b865e0c6a470c6d711c150d61c89434817b034405e54218b465082a1fc215287d235610788d4915f086c4574cfb810a33eaaf3c14f28e554462209510abbb112ca53539188824e42939c1af24e549be220926ea4bf00ec92f55d3876a53aaa33c2c728cd227610d889cab9f085412d82b6907b236441e830a85db) (ReplayFast.packedGroup 6 0xf9c8cb83e523820f7c61891ca99c3530c0984c938e6a1e1263dc75d0a561c82618c21b1e3e3c74849815105ce2396ada944c91b30974a8c47db97ee1ed45f84117829e045a3ecc0b101662104b1e9431004601bc08d8efe8e8703bc15b4511804e0094b0742d9a47a0ff4a724107820e239215cc09d0d7e4832083c2bb0c56041c1b1872505fe1d3419d832b2d261d0c3dd87b92df61f6c28887d9270a0ae45498aed07224c2c53b42b986c60b6441988d9057213ec2c58efa85730d8c63d930b18620e4415c8cde98f73694af68d86986330b4af68c3091b30d8caae85a119aa34641c8930b18391f6615d83630b5a16a457d82d91066369c3b784fb0fb21f5c6b4811f023a2bc47388e9100de008c0bd80af1be11446083862b0f765bec15d83630e4a0cac328874f0a2215f42d685a905b220e444285150a3613ec1fc8d1126ba0ff46d24757ae3220e2288d693020e18ac3dc8511072233b2288c7b9187e18ac9c2874f020e1f6c3dd96fb0f720aec1b1832b0e865d2c6c98dc9245e3494af687570ede162c288480f9f4e2bea3edc2bb020e0d8c392832b0fb6236416c47db8f7218ac57d858b0b42203caa047d989f61dbc7d38e37278918ae3d89748857357b4670410785720bfc3a6833b06565a4c3d88cf1195e2c041bd9073023a2bc408393aa85735a4c7758c7b0fb611b417f874d06760cac543862b05721eecb7d87d9181e08ec1bf97508c573bac3ed8a872d2631ec17f874d06760cac3a1862b06fe303cba687d9845e1b242369745245a50d43c58ca102b6563c2d486b7037258fc649462b88da5d1454391bb1dde18acb7d85a9245a324c65084fb0fb118ae3a685d10a86066c8dc9129262a01cc3154fa786f60b62775c2bb0fb611b439282ff0e9a0cec195922d2e960dec7778eeb05b241cc41994371ad2047c08e8af129c246e4894807700de008c876850b02f610440578faa8fb71f6c3dd96fb108a2a8a3edc2ff0e9a0cecbaa87db19022114ba647db8e4a0cac1bd82bb23763bbc8398eeb05b250dc6b4811f023a2bc441991b9225201bc09c802321da53842a187db0a163e9caf991b4aeab165cb7d88452a815d4e1c787cc847702c4420823b06bd3e9e7d3817d1f094ec611a93b0a54b13f42e292a4a82f163ca0b5751813a3e9aba7c36906ce29dab49c7a711b65a4a9a6c7732699151e1bf8546ad7f10e4b5f56858d865a1253ac36b14e9531e03094c6ad4f185cb5353e98e5e4fa291ec72f24794fe635c93f8a5630e4495855af836656ba953c72d254d5a4e3dc8d70acdf01c433a530b8d724fe40de930aa38719546e448db8f620d3246cd69d2cdd0d3646d834c8d0f16a43ca92f12dbd0d361a686870f4e1d0c15f87712e925504ba587bb0b425bec2d493852c02103cb4983fd0fb213e446c873d0f0a1a5492087b91b2523663a682ff06560cec8e1434d869a1ee45e3434d869a2362ba5c7b915f55a4e3dc8dc8acfb1ee46c847d98e4a1844b4983fd0d6e1f62aa0c7b91a4923963dc8ca88d0f236c34348d98f72299a343c7b10d0e5d2c3d3880fadc21d5e3dc8da68a2313ec392861111b2203c3eb88e5110a20cc3ab95410a211a1e34387a70f7259f457d46878d0e236c3d38b508d0f5d343d8868711b70d0c17f96f88d0f1e9cba08bf68697226444f88db257e1a1c1a5574d8f765beaba5c7a72e931ee46ee57478f722fbaba2ca870b423202566cd7d0b162b32ba1c73d26b536a6580858b1b51519603b9464ae831cf49c5573f8d825b423e5c4550f955cf6328935cae7708a41a24c8f991e30bab9cc60b0a6e110c992573786d20dac5804c8fae02323a16bc36505ad4f2e1b493caae6b0da41b28a8487db0fb42054af7827e2bdab99c69d09454fae3b993ea91ff23fc3c948df8b52237ab98c6eb27d94f2e0ae93caac8305749cfc58f2c811f663ec874f273d5ac62c596b0a6af15d42bb871326ad5cbe7d3912902f643b29d3c22b052d212e9d3884aae5b5994211572b8a76182ab49c61107fa5a4ab94c385044a0a84b2a433d867a30f2b93c09d1f5d4aee11492baa7d71bac9f5572582ba2f0ab6fd6df0f094aee1a292bb0efd59be392966eae470b0c17d810529ad107620e83f6ab5b1144ad65721807a00dc251571f805205bab8ed4c3026d5c6e27f857b02ce117c2db56b38b460ddcb5946df84521b7ab75c45f2dd55c664428514a4cf0e3c933869727e94a461b982270d664a42b8bd25f063d5c5604395eeae270e5491648b3837a4fe445982daa59b0af411381bd0696558c16d5055837a0e1482a47418e824b32b88c4ff27fd5c3ea3d816ea59b1c9427c853f0fae4b32b86c8db113215aa3e6c73d0f111b7e36f84550f995c2e34f826c880b10141fb57099b1e52fc1ce57078b8e2edab82c45f248154e63099538ae07039c063568385965a0ab80c73d0d920e4c3c356ff87fa451ab7ec799187a0d4419ec69d06795bee3dc8bd2a88b51142e656f98f325bde92a8c3cadeb2a741fe8adca52b184c36b9294ade70b8c39056f18892130a9ecc225053e4f62b77d2f124815b9e386851891f723ec41056cbad960cf29a6c73d29b533963ca878698ef027457888411ed1318e39e934c98033004619829f18c530d6b738c7706fa3392609cc3518254ace2e492b2869b0da439284fb02ba0d32b70c45f2dc1)))) (q (q (q (ReplayFast.packedGroup 6 0x1a446528ebf1e5a292c11e82a7037a3ba464582b72a0a0ff46404a4ba672577479686a10d22347c5258a491aea310c97683fd1b765dbc6944d1f88de4b3c61383fd1839329630c86531ad632946ec846f259e5ad468f922f15e938e6bb38bf11a4f5d9430b861b0e221ee46ef8dcd271635cc2078e391a4d5dbea828a78aed73cfc77082a72d695d9e5f887bd07ae186430b97670cd635841979769043e2fc46d78c9b0f6a36f4237965b056e0a9c0de8eaaaecf0f5c5f886170c323c746d78db30ca61ed43dc8dbd17aa11bc1978d612cb6326c0de8ebe9e3b1ef45f843d797e2185c30c871107ae19aca9497672ed21d942298f1d034e36fa78ec6190c36185c33587110eca153cafc84532ede5dac34c86a10e3615cc26191891e395dbe30b86190cd61c443b284530c0236fabb6c7b51a515dae2fe8dbeaed3185c30c974980e65d2294cc6190c364a62bb3c6190c2e0f5c33587112ea90f5e5f8871107ae1d8cbb28f032ece19b41f296211d4d5d9630c9764aecf3c0c1f18ee8ad6b185c30c96b4aecb587432d86531bad587630b86192c395d2eba58ddeac3b58746e643d78e221d8c2378dde87ab0f5c74a8e9307aa3a32bb1c6170c3a0964bb0c21503a536866d08f48aebf17f40d1575d837a30fabadd671108d5d6675d86211e515d5e250840ea89b086c30b8dc90c32374c3358bed289a195472757558eca114c9605575821655d2ba8c4530cdd5d2e3888762ae9301c43374dc59b8a3b4aba3c7b515f55d16add96eb889e13cab74d6e917a95b263d38bd4ad07066c536565b8f7a30daa6bc451260147d6a6b85f70bea47d2acac7bb0f7a2fb2a6bd1590be2454a9f1c54f281d4d6e3da8d709bbf4c2cba48ddea6171ed4b9c462ba6161e9c315530ba6161ed45f6530b9bbe2ade3d58bec9207113c481482da616100c55b85971ab1208e411882ca51f37243de8dae9b7b36f43de8ddc86bb596c1ae41eb805a07ac211521f8d1e56528f8c7b5147d39c62cb8e70a2ef0ad413550bb853e0a9c4bf4c1f8b0a307a807c2e706714036b4187209b6f1c4c4ee4c77a3f2403c25591f091531384262483d89fe27723d2c4652d911c1e373845b099917e645485f88c9f1b8432742cf8e6a4d6a11dc445089e130a0b3c83d16e64f8c0b38bf117de0b3c8b392c514ce535c5c493490b522eb4389871f0a0a42ec3c6840f0d9208ec58c8bdd06fe1c1a167d4d70b520e3cb70935706a22bc45c48a67175a16848bb416782ce2fc2083c1071ae1059e27f877702ce31dc902816b02da36dc5f7920502d6251c0b6894924b213fc3bb82cf0f4936de50c8a1b1b6e4964b7d8bed059f1cd49ff82cf0e4131de0b38bd30b862e7211cc7a717d9059e5f785a90472059c92083510d2a1e2a11cd5ed0b5240340b392411292251c5338b89175a4a3c2d08239072231dc58c49dd8092013429c480793ba276c01742cf900e0134167921f100d535e5dd85c117a54f8e41e928ca58b2eec2e58b9ca51b1e845f851778f22424289ac2cb0e411e963d28bec907b2dcc47e8799107a2e744a4894717de1a1c5e981a314ce5d14aa684ff2dd62e24275859b09a2454c74e917706a20d5c89a954106f61ce45a55177ac924a343c0968a907b1e645ce83b5076e2cbc41e833d1292251cb24836316ba5d145dd8bd32a062e2435d93a1187a2f9434e81dd0aee4a045d6857d11761cac9f1483d876e2cbc1da839f06a20d5c962883d1775071692c87770e721c8428281c5005d20f65ae874b14ce0e0c4a4816d128e05ac92c876b0eee2eb49d084f90e7a168c30981dd107a2d2c39c94d70e4248d42b89176a58b05ac1da9739258a1edc5e952c5a74213fc96283ff247e04c2ba2c5bf17755ce63d88becae4f04ec81053db82064f6a8bdc04d22f55c8635386972e415c665e485bd17e95b2e364878c90970dcc04e884b27670dcc9d952eba5d64a0241ec2bb0e660c9c41e427d8db209f27d3c7331f4d1af635e838b0efd5b2637384ccad27110c21252818e8e4a02b45c7772d9215ea33cc7390eee13fcb6544858e121bec381870b0ced11f6242867908f94c0630c86170ce10eb647a92f527f109f61d6927b03ba4c0413e563f8432074a940c6d72501577e04e81bd1f2550ce08e8af128654f9e0d19040a6cb0e34b2682c327ce59449b2555d810e00ba3c9c6dd07561e4aaa0c7772d155396b9b8a93070633c2a70c739007600e417c549b854e2c0a9f7c38f24591cf69d08be48e731ce43d887390e7a5d1a985c59d156d4b2e3d78baca533111c21152978db218fa36fc7710dbd483e22f85a709350b6604e82d8a41b2e9c2e38ba4a397093c06d824aa31f15f495245438a865bea7fcd18f1ff209dc8bb490182e651b4117826c918703bca3647cb87fa1f2a3b6c4fb07fa161c28c470787fa5c9a36dc76d0db61154461884912021c1c1a251b587fa53949f451298ca62f9a7d5c65311c11ce639e87391f562fca876c5a5252d424e07b84ee9f571ed439c8bec8b3f167c91e92f30efd0d2690787c527de0d2278fc45f0af5371e2c48ad29a371e8c6e34c959a36325278ecee70dee3cf277dc4c31ddf11142124eeb8d2a15ca0bcc08d02f13a4622895de9ce34de427d92989c6f153c47e973883f707ec9654df18fde206ca4d4da58e42044c2b881769b0f1e8457c4c3187a6) (ReplayFast.packedGroup 6 0x1c443c2832706560afc3888cad26fe4b4c3b2975f1b7d28ce30c861d042607ca1adc35b057e3bb419383d7057e2d4438e8eed0c321c4417a82f7246a28ca624c3d7077d0d6e1ad8c4908de58d4543837914ed31266248caf06f62c02624c38306fa2a1a4c3ce551cce18f472e435b87ae186438882bf0e3a0bd491a8a370d321a8c30b861d06b601940318047130e074c14b846f25825d2a1adc71d146e1a8c1ad835f18920dac3da8cec98931c743518a3706b60d7c1eb86190e220afc17a92350d3232946248cf108de5d8465fc3bf05290d6ebba835b194b5d3c237973686b71c741eb86a3194a0d6c6244ca5857e1c74a70871105ee041492c808d07ae186417a92350d321a8c14b976108de2fda56cd5231d1528ce9ed8a3294970c9c0de8eac946f186430e83d704e607dc51b83c31d8928de30c81dd17d528ce72c83031d850cfe03b807906710ba630b861b0e224e2c20742bf85d2529c17483d7057e1c4403b807908961d8419f480f901e3cba387c70f1d3510febb286170c322fb48e18dd2887b28cc21f843d1e7128cea258f44902f185c30d952c901f3cfc31e8eca8e1f3a2c31e8ea68cef0544807460f8c321874a87444d88463c8a1a6cf230c423ad2174c2bf07ae1c7438b86170c321874388834d246a559417282e9042e074c2378ddf2f164ce42aa854f267e393c30c860f089a55cc761460f9ba61ed46ec444d889a183c1c18ddc8c1f1ed4307444d889a2bea307c6170c32292a287c21b15b1142e1739382869b0afc285834d0436183c33b870f1e22143ca26470f8c2e37245208a3f0c32374c1eb861d03e61a8438e87170d221c446dd86550c7a2fb499c92ed0aaa153c07b80ef2a0a4cfc68f8d248cef183c6dc86171b920d3415f9595267205649359439033619c2307c34d04360afc35086170d221864388860f0f6a1ef49478dbd1b6611bc3c38653056e596c45795051c0e2b9404e8d168c1f1c74388834d057e349c99c85550e2e18642a7933f02b20f5c30e821b03e6185c3da850f0de2183c7658eb71e5e3c9431e86211b85183e30b86910c321c4407b85fb14661e14b12450f857e0f5c388834d04364c7c2858f1105ce393a1a6c2bf07ae1a44388850f0ec20cec6ef8ddb27ea1decb748d27199a2fb4676834d1ae1143e30782bf0cee0f9c28586a10e36185c348850f1b9219c43878ddd0c2a17f4300849b0ae635d49ad96cd2eb11c3e34887112ebe1e12287c6910e221bdc3de850f054e5dac3c285fb186d19de30b86910e223ba47548dc9251e58743da86f12672373c77085fb0f09183e15f861708de377c99c860f1dd23aa46528dc88c1f05642378ddf0d461a4413582bf064a185c1f3850f148237246ee86150aaa153c6ba8d9309f2183c6548335154219c66408ea68c1f11bc6ee876b0c2e372439483d7199a18646e987490c1e0aec387883b101d143e1f387b50dee1bcc6de8f3f0c023a9a285c2bf07ae1c7438883630a160bec19d9339263e0564038821b033e0f741ef8e8c8a171c4434883630f0e142c031821b0422143c3518699052e0a5401c83630d321a84351871d0d2253941af8105257250b2287c7110d220d8c3c383d70d461c74a72835b87860d6a285c3d70e220d8c38e815106721a443c386a329ca5c8c1af42bf8d461c7434887111a521e1c51b82bf2ca25de215fc21f0ce21d7c6da97692a524aa430b861926ee205c1eb8d29146e5e3c7858f050a1a143c2858f070e221a443c3871b0d461c74b28957f06be14d472c85231b1a337c65f8d970e920afc1d08676af1f1c4434887871ae95db6bb68d24a4870a5c1e14a378e221a446948787043e0f5ca9486170c324ddc2288db52ed24aa438e92431aea28dc71d97758f6a0e0c57d4a378e221a443c38ddd146e51e469f4a378c2e373c3508691093e28da694c21f07ae54a419c86170c324ddc2288db52ed24aa432886a10d220d8c173978f056e22bc237849f1aea34a49adcdc91bba349439797749a531ed430b8dcf146f28dc6944d75a6b635d2bc7c21f2a520f5c19c82e72f1d34fe69f8e42af1f38c41f38e292f1b5da4927575d9b925d74654578b8c2a36f2bc4c6170c325e1e22893768ce3186430b821f07ae19c403b833eaf0b56f491c57838f762bfabc0ce292eff05ec7135301843a4c02bb0c6170c3a5d82bbeceb71bd611d4759577b9bf211dc792577986be5392bbbcdf51e0a11d478457758d6a167abb9c1d305ca09b2bb8c21303e15dbe7448e9305aa3a52bb3c20f11895ad678083e51d49556638887649d533aac3108edc891b12342054e398c32186c29684249b773aa43108ec69ad71c7430c861d063a2354a304c81aab23a22525d6251b9d113630b861915ea194c57643d797e21ed45f883d70c32185c525866b2a520cbc9bb8451089a32043508691023e35ac6ba8caf1602390c71f837b0dee0ff471d8e311a5222bc24f4d6b87ae186430b8a4b0cd60cbc5f89529043e5da49bb8451023e11bc15b819f1a7e3a741f38ee09a7f1bdc7184d1f9e5e3c8c23a8dfa9903292c1eb86170c3219ac1979769043e54a45f88617190232963da8dce9903185c2378c39056e0a9c08f8e3094975d9c1eb8bf10c2e1a4430c861b0e2238e4198832f1ac21ed499c85550a9e57742128a4b1b9e1e142fd94371a7d292e99c95dd0d42)) (q (ReplayFast.packedGroup 6 0x38466592d902fa05ec7828df907ce02b476e4ac79b8638fa3f3c04727b91f8e71f818b03123c146fc88d924a63b741f08ef28bc7186430d851d0a4657e479145db892216da2eacbe7177a10545cf45d399fa34522cec4912b9902ee2cd859d1a1d026e348952080ff1a8438d8f2b01363ca42b9807f1cf2159c05d8df90306175c56840bb9e56026c794807f1cf2159c350871b0ae638fc01c86910c32187430d80bb008e021467d95d1005e11bc24d81031cb6332c2e985390886556a2e9cd77158a16746be40bb80fe39e471f86990d421c6c70b80bb094e132426680f103761474abf8e5b0a66359c0a985e2817738fcabf807f1cf23cac04d8f290ace1a8438d85730c32186c72d8ccb17862ed42ea85330a723c94227842280ff1a8438d809b0ae638fc03f8df9262e547a03fce3f1b2e026403f86a10d22026c2518e171e523cac34c8f2509925dec2ea84ad19e501fe71f8d971c2e034404d8f291e5601fc07a80f71d323b742ec818914961f8c3f092d7100a333c0ce81411de501fe71f85d302a6113c3508691013602642518d971c2e034403f8f291e561a6427684a7099a38e472d80bb0fc220142ed85e383523a622edc5d9031204ec0ce45d381363ca47958e3f0e363c9c61485d32bce55fc74c853303122b1a04dc09b0bb63cac71f85e30fce179474c47e782a6534a2f1c09b1e561774793409b9e56176c2f18f27185238fc38d871d0e22026c2b2968b29a237e46cb87e71c2d365e02384c69853147428f89fb83763c8a3f3cf2b0c32186c3f391ef1a5e10a42588f228fcf3cac2538a4b0fce17320ddc6190c365a4a04dc5e31e4e176c7958e3f0e36185c30e957f0b6636d472d842b0a6611bc6fc8041199604fc6cb89fb158e35fc614888f01361f540fc81bb03a63aca2f1c5db1c7e1c6c38e871102a65704b4585e329a63a622f1ce3f1b6a37e40a9844f0ab61474ae08e790bc6036496c8dbc9b6b12442d845e382f616c42488df88bb73cac71f871b0e3a1c4479285db03463a6407085e31cf25a2c6e58e5b0276332c6e692d90fea05ec0be88931bf23c146da8f272b3e16cc285802308de5424a9d4dcbaafe38fa2f1c1a31d32176c7928f2b1c7e00e408295c11e4e050c6c98db511161f842f180492aea496470b807d2b51178e38d8533176d176e7928f2b1c7e1c6c38e87110bc6176c74c8f272b825a2c6e54dcd81fa332c0924dcb8d421a44a5a85b30b62008c237849f278e48e26e1c13b1b7b55fc72d4db59e4a10ec6c98d978a92150c2a54d939e5638fc28e8ccb2b92396a6c6c61d0c3600dcaae4287841e0a1c4624d41aba237e2694c3e31db9349e76e83e31de5027e04080db013d347e1f28ef29a37185c30c81f904163cb4228866e999f03c40758df91c2e333c03f809e99e303d49274cdf85124e022a2c54502c13346076924e999f185c30e823d048651747594a33843e1d7ca6b442b88561c7438b86190e223c9c21895531465332e28e86190c3614842928f271dde3c8a660c1552c4103ce0798cc1033d331e3d682949983053c71f4cbf8c2e18649604cbb8e3a1c44bb182f728bd32ce12e82ae994b02140564a4b80fe186430d95a92bb23c9425384b123263c8a519d33f1e45268e0ff830303bd268678986991e561e6c3ddc79105291b3e06980df1c250f5e3d08d1b1b950d6e32a865317d90b6672b81031c610afe023804b05390a561ad82d9074e2cd415f82d9073e0f5c34c86a30d9e28cc14a46cf994a0afe1ad82d9057e167e1d08b78857f11bc16c839f0c2e187493381d716a20d6c15f859f14962c722cfc61717c50d6e1eb8b6285b30afc34887110d9e167ca9d89a30f0a0b644d0835b0eca5da498a435b93460f5c1ad82d919861eec66749a387ae0d6c66883d706b61ed466646cf87ae0d6c348871106c61e1c3678cd08b3f0d6c1eb86910e22167c668846f0f0a337c4d042d98d221c443c289a10ca20f5c30b835b198e11bc60886b90b524e2c6608cb319760b6454549a187ae0d6c30c8ccb0c2e331c15f87110ec6333c32a95511e061eec1f28cc30bfa3a9a2cfc3d706b60afc388859f0ec61ec4667459f87ae185c1ad8cc70e521ad44d089a3057e1a84348861b0e22194410e87b70f62330c667876525da32ecafd95050b3e32ca367c38315150d6e367835b194b0afc6ef8c6b8c2e186438897550ec5312630c861d041e07ca56ccad91d253106b418bd8946f039c8c34a33946628da61cc6a30d32186491a8cbe946f0afcba546cf86b60afcba597692a52067ca9d44c78072187430d808d020a00ba21fc351072d0ef6b398a6c86b70d6c1eb846f18720e3c21f83bd180a0abc76d443f887e0d6c61c838f057e0f5c26386cf14664b4a367c3d70d321a8c65f44c788de0afc66f92d2887f31241ad8c39071e11bc51b86990d42185c30c866b087e0cac7908c6b1b9a33bc6208dd717da1ae498487490d9e0a9c4248ee9117e22c4144863f0df2388c20984ab099e131c6a04c4986b630e415f8ef1071e312261ccca519e2347c23786171872186461d82bf0c3a075c75686910e225d743298f030cd61e14a9d87650bfa596a68fc46f0c2e30e430c8c3b057e18740eb8ead2eba194c66f8f0299e3329430b846f057e18740eb8ead2eba0a9c76a8cdf057e3c0c969976499bf5da4b0f4ca58d22) (ReplayFast.packedGroup 6 0x1dc23687e9118a01146a4957f1c81231602e880f90fa137a3f4ce4328e639f237ac6172a21195e174800d01e6205ca9840f3801a559c07942118d321a8c30c861d042207c40f99257062603dc9c9448d8c321874a9292fd1d6a07cc29183171ca511366f595251be503ce00686170c361a4407986a12ead07ee10582051dee549475b40f385d2003424680f301c2037c68e8f3b1dc202140568f0903161134721848d19f611bc1438f3b0d421c6c30b86191b2e15e4a88880f0bc503ce46280f303f6393a2f1caf3157a162456a420d9576371c57541fb918a332c00680f3294e01cc03286172a22231424682e9007a11c40fd8e4702fe389a0fdce452b1a1c6c21e954b0c2e186426385830a6a352423781fb0206178c2d18d851b16281432b865502c107eeaa78e4482071c446a387611a9903ce3f494730fd2047c07982e905ce040c0cecd6702fe05f478641038e3a1a8c07982e706be1a44388878d05a65494006848d118a10f417486190c3a040c7438e7f1cd639d4574814300665b0419a81f31cda010c0fd838106ce2a42081c0f32a4a003424688c505d2552c0cb86170c32040c3028ade82070034246843d05d200f430e861b1e8a35040a180490206067401780851c4503ce006848d118a10f4174954b007a185c30c861d0c361c443b3840701e63544574804902063a1c01780851c4634dc0ce8273287e3ba41068dc481e70ba4006848d118a03cc0bf85e281e70ba446287110ece00342468e871cfa3a0468f818b17da39d437a8e6f015a008c0794d679d02062c73a4d51aaaa2ba46a0c2e9001a18647338d2725b2147490547e98fd20032462c44d0019202e06f80d91bdd201602280431d91101e0a181411df1067601f82e9001a186469b819d04e6201440587e1233e129c93788c50faa00cc75b84071d6923160fc88c525f934de96d95969a3b038468e4d279d0e3cfc7338d272ced34a638e86190c3a07c40f982910639349e7a2957b1e6d347e73f8e870eaa39ca566cacd0b461624562442b80c206a2174c00d05d2559c2154d1b8de633ca68ac5671d49343e10f926099e71d445f642e9801a0ba42ae94a685d3003467995dd0d321a8438d86170c360ba461e8295089a4ce42079511265e14c4261835a99fb1bc453c45e3a6723cec7a485e31e8133ceab3800c86b7185c30c83d70f4234dc7a18f4b0e9e0d6c6ea4ccf8e9e2fb2665c7110ec22ba2614c4a70b865b92563c6990d42132254cc0f5033d292e30b86190e22180433593770ec927ee18b860e934313e428c477d8efa3a52446c0ed230d10aeaee844d08550ffe38d85351e660ffc7a047e980ee529a246c6170c36112424647e382ae48ea3cecc3d052917367a38f330a4a398a03fc07f1e7a12ac79a4545aa6a151428f85211cb9151679885251cc105260a4940a898f01240858d8c889b185c30d95fa88573a9c74f8e9d0e22223a1ffcf491cc61d3c2918d8883b70414079d4a700ee046203fc4ad09623cba006c00d00fe39e4ae08e3e80ff03cc38d86a102b615e41ff8e17001a3ca403f85d10d321a4430c861b0e223cac2b381db1d3210ac2278c3d0f0a0a5426384a709621132263c0d30d321a848cf87e9109e173428e87a10376133469b442b81e6076c304807e83b7003403f860103b50ffe795842b01e61a4435083ff0936011c71f84c71cf23ca40c18d40885703cc79480471c7e131c73c85670d221a841ff849b0e3615e4ae8977b15350ffe079871b0d42011c71f84c70af239e40068f2900fe1a643488711187a1e1479582950ace0ffc72d95c91796153c3ce8bc887ff01fc00686011d32011c71f84c71cf23cac0798f2902fe03ac22785d10072332c96c80df1dba227468f400d81e63ca471f842b0046041473c800d030606146fc8f050a1602b4693400d9e4e03cc38d8e3f2afe396c1ff85450d4210ac08285791cf23ca479585330019151628e852313f510ae079871b1c7e55fc1ff842b1cb63c9c794807f0ba21a84a5a811d1d32554c0dd8f230a46151473c857901fa05fc5628af70b0e162454c97411599151679380f31c7e55fc72d83ff0232554c0dd8f230a4605447798d1b296a3a64215813f00823ca403f85d11b2e1f8c70b8ab5122e034c2a243ff81e6076c306807e83b703cc34886a109363ca471f87111aa21e1425f40f39c7e223474c89a103b6040c1ff8ef301e634a20edc1db1cf201fc4468e990bfa3c9c2ff8f2508761a6461e82951e56174472d8ccb027e37343fa88930f4e152a0edc07f111a3a642fe8f270bfe3c9421d8e3f0d321a846cb8d931c2e132406b8a4b1cb604fc0ed4a4b829e1c6c30c861b2b9214c42118073033d223671f8c291cf257046cb8e17158e065c6798f2529a23cac6fc8a4b0fca2234abf8cce99e738fc6148e792b82133c0cb860b00fd223e3b085e38e9e33ca0edce3f1b2e385c2f1888b03b61fac00181248bc738fc2f196511de5076e01f86190c3a222c44787e10fd61f54094812503f20bfc00481f30172076c76345e39e4e3c9421d807f0ba238fc38883250ea61d942a5957f1cb6178c7968cf38de22fb2614ce3f2afe3cac6148ac7032e396c6e687f51126333e7958e5b19963c9c03f85d10c2e1864305842b0a961d343a9874f1de656b47964c2980fe174471f85fb2afe567c7928e5b0046))) (q (q (ReplayFast.packedGroup 6 0x383c31081bf038638740f1820313f61d9c70a875517bd080e70e8e190e36185c70585350a462ee20f1c0d301e6070c70e81bf1c32003403e81211c46187430b943f1c1e188430c87111c2218f40f187611b81078e090874f1c45070e06980f3037e3864006807d0242388c30e8617287e383c3108037019e186422781c31c16080c708863d144622746b58e15060633120e1c44f04a2003406980f3037e38641f5807d0242388c30e8617287e383c3108037019e01240a6889d00f638541078e110c7a070c42e96bf08da13ba0e1c1ab00b6016440f8815114a078c0e183290cb9094607981bf0d321a8426642038096312444e8d6a814b015c02d80a4837f003403e812101a603cc711861d0c2e50fc7078621019e01340dd8443037e034c079957f1c1106fe01b871b0c2e382c299889d1ad638546248e1106062d6a079c0f3025b12ec09640f380fa03cc00680472a3e1c6c26382870242187430b943f0c3214e47278e251c9a38ac7168e410c4218f42928d8082cb00341fc834d0c7a36ea079c08500fa03cc95b412d8c32186c8c940f3810a01f4090861d0c2e50fc06786990976059407981f30f361eec79040f38c3a01f430b943f010a129c25d80cf01e60a1c00686990d461c7430c8e6d1cd639eca4281ab03e618f4434879b06c239dc5b8881f052a0ec4a5940f38c3a01f430b943f0242021407984a70976059438e87110e365a2c1438059019e00341fc86990d4618640df81f30f360d8414a80c504e604b46dd8621069a5214758863d10d22dc440f83af03c904b625d8047006e021492c871b0c2e2f142e385bd17722f3c298812d09c2240c154942a83e70a2406241bf801a185c30c8e53130e55dc3108d6d1b3d059603e8287001a185c30c8ed11d7a3cd47a586210c7a2f6a090c451197d03ce03e8085008e00dc92c80ad0c3a185ca1f80fb2aee03cc143805700b6033c00681f30192129c25d81211da23b241f58525014b029409241218e361c74090811501f601f402b80cf02ca555c0918545060609c410d8f010a4a3bd20b2c07d00b601643f987ed0fe220543fc8865040605fc1288f351d6a3c1c2b381ab02ca0d9c1b281be84a3048400683eb082e521429285451e96113c65f4203801a3a14ae58e7a83f70fac20b41f380fa0214023803724b21c6c38e8121022a0a240f980fb00fa0a1c0238057019e555c091851d037607ec18283031e2a3bc4128821b02a2240c78c41fb81f63b14764830104a23b04766821b04e107ce03e828904e602140568047050e187430b943f00b21fcc40f81f303f63b141e38ec283f7187430b943f006e0164067830506063ac477881ab04365e240a881e100f63c84221863d1e2907ce40f81f3078e3ac42728ec483e73b0c2728eae81e701f4143805700b2033c75d8ecf035603cc064827305123c6c18281dbad5a048a079c12100ae016c00684a709761734799812507d602963f88865082d01f606f80e10d9e202c770808500fa55dc772407d81be1b3c40580e11dc201f40238037010a496407d80571c62547c73780a5094e12ec7738edf0bb2159c29294450249029640594630d9d01f60238037010a0b6492c400d801a577400686170c3657ec00680f30c2e186cab6807d03e608040ed8e2d05d2076c03e81f3040a02940fc8209040607ec4eb97631c55080e35186170d22187475597732ac907ee3078e2b1ac22ba20f9c1db1c9d07be0748cde83b701f4052800d01e6205c17486170c3655b4a9281512a224bf4a39860f062e07bc0f98cf51c0e076c69341f3aa4a4bf4307831700b207e410281fb1bd612347298e6b0be605ec96c41ef9e8a081475c407d814a00340798817087a0ba430b861b00fa3ce47a280e10cae07bcab68151081e37fca39846d1cfe113440787de83df391403ec00d01e6205c1748197293e003430b861b00fa11b4207407d801a03cc40b82e9040603cc0068817087a029403e81ef09b60bc41748143064a07cc20386f50f9e017496b887d089a137c72096511cf5137e40b880502a2137c3f448059c8612a472646f585e20ba40a18325080e017443e86f483e707cc00646f5801a205c26f8dfc89b70bc41748143064a003440b86170c36529c2078077092e55bc20387cf00ba4b5c43e84db1bfa1fa4226c17b2bc1101e0198031089a378a178c80513f63522101c0cf1a3a55bc04295f283df1bd4006407d801a185ca8882e9001a03cc40b8f3f01c233d40a1843d0c2e186c79b80450406381c01881db0f9e017496b887d294e103c039846d014207bc26d807d05e2388a101c00d01e607ce30b861b2ad9029600680f30c2e186c0f980a5040655b47034203801a03cc0f980a50e221d9c1748407102e10f430b861b081e544424b8dff1bfa37cc3aa85f301c2080cabf8de2840737ec0228dff0e3614d46f28523140605820f9c6a30e3a185c34886190c3a07e40f98209041608141008ed51d5a3b040e99763197655fc92e41f383f2186430e8f03040e07fc1018ee91da63afc0f98cbb2afe35aa052c2e9080e00340798817087a23140ed82e901b2003430b861b294e103ca88807300f211b479b8045014a528477e41db85d200340bd8e4f03b63a1a462c65705d21c443b38407001a03cc40b843d05d20364018800d0c2e2ba40bd9511102e185c30d94a7081e) (ReplayFast.packedGroup 6 0x185c04185a30b22354a041cea10c2e3454569404f8e361a8401195770af23a84734800d07f2185c30e943f024202b43388e95030a083200ac07d1cd2003c01b80cf001a0fe430b861d00ae383406a80831d1a50fc0908e890ce2013c00a804d0376110caa9889d1ad62b645ad404f8c3a185ca1f800d07f204843388e69006e1a6430d804b18925d9c017941916de298c1bb815d1d2a2f1412e84932b990056006807d1d360fac753804f00b200d4745870f035600543df886b1032521405b81e081e7003c03e800d07f2185c30c861d01e63a740828d8d00ae012c0268e0d01aa3a34a1f81210ce21c3c511410580fa0412079c07d01ae38346cb8e2880b7003c067805b0b0611bc03e80f3020b041471440f380fa18646c6805700ca012c0268a391c1a1c3c06a8cbf1d19016e007807d001a0fe430b86910c3a1c4402d80f300ae383406a8e8d287e0484338814708de57342488784828f185c5f040f380b601f4734800f019e00341fc86a10e361c740118115247255dc2378ea10af2051c0b2844f01e619c465f8a332a7505960068e9f2aa614340dd8d4f0a463a6a0a3c07d004655dc75080cf247211bc00682612af23a5413881851d3e143456040f38c2e34546d1405b80fa003c38d871d0c2e187474e80d701c638347468085050e015c67d943f194a045411e846f00b6029603e8e89050e3a2c0d580cf0e3a1c4416982f52882086c40881bf1cca3a5a02dd3831ad62b64bb78c7280af00dc30e861b0fcd003e05280f3001e036c03e8e8d019e55f406d8e30801f070c0a39553037603cc05280d100fa033c00683f90c2e18640908165001e0bfc62492371ca2383474f8ea71d161c3c74d83050a463a5c6c0828919024e04a9297811591003e0b280f3014a034403e80cf001e0a1c91b8e0c801f05940e18121028e554c0dd80f300fa015c02d8059019e00340f992371d3e3a2c3878e9b07d6148c20d927510d2003cad241f382ca03cc03e80cf246e39420b2c1c3028e03cc03e81651ad6048438887672aa606ecaa88545197905966b58c4915b249ac6b58c490242053caa98cbb0376059471287110ece07cc11d82511da60c0c78142518a8a55aa11dc00d0c2e38ac2a18e4f2a9e18846c141f39df20c0c7664165801a1c443b386170c320594715823b289207cc7a241658c2e186465a8cb702ca393a11dc5432a9e32f20e1c0f3014a037403e80cf1d3a069c0a78e42828f070c05280dd00fa051c74e41f38c4233120a3c0f3028d070e06780f3262a070a0a3c157028d070e22780a501b6034403e80cf001a0fe430b86191c1a3a34023812d02420a1c745870f0386227401d86711441070e7538e510c321c447498d6b0ec60c0c3a88cc881e7029406d80d101ba01f400683f90d421a4430c80f3038607cc30081bb0bf639447068e8d1d363a847528121050e149423c870f0946341a0f9c0db01a2037406786990d42386c7708047050e3cf461e82950f223c5c14480c524620f0c00b823b113a51820e1c00d07f21a8434881f3093e070a0f9c71b0c0238340968538838715342a7800d0d32185c34887111d3a3b842fe9301187a1e1479f8251052903ce38d8533014a036c068807d001a03cc0e182e905e207cc72885ff0a8a0b6473142f1801a186474f8e1d1dc617fc09082870a8a3d04a2484791a0d0ba600683f90d321a8434884a309c216b42ff85a71d1a30f4090829526720d6a0f9c5d101b6034403e805700b6003430b861903e638347468e9b02420a1c1f585230e1e106c6838d8110c20ff4445854883e7174400686990d421c6c2ff8545187a15cc14a82d91e8e387c0f98d971c8d07ce00681f3241a143474041c381e6174405280d101ba00341fc86990d421a4424f8e5f1c363ce479e84c303850b6623c850d19f1070e02d80cf03e64d6473e40f38ba2029406880dd00b600341fc86a10d2206ec24f8e5f1c363ce479e81f31cfa365c72140a580fa37a40528dfb01e6078c6fe80d7038637820f1c60103c5070e0528dfb01e6174403e8de900b600341fc86990d42185c34886190c361c44096849f1bfa038c6f781c3088a17f42128c3d0f0a153c14a93011c0e094664b83d6838700341fc86a10d2204b424f8e051bca1c6c6ff853303e6070c6f341f38a42003430b80fd15ee2ee41fe8b7e83c7554c0dd4147819e06a2079c0a51bf601f46f480cf0e3603cc98a853281e71c7438b86190e22157499f40a59bc637940f1800d07d637940798dfd01ae37846cb8de701fa381425480a481e703cc6f080d51bde38140908e071bc2104c34c86a10e36185c30c84b10a7213346988d330ca634d2079c07d1bd2053c00683eb08263794067871b0e3a1c446cb8de701fa02942538e050a725a2c981800d07f21a8434884a31c0256dc2b38dff0a1a350a03ec05b001a0364069807d01e655bc6f08121050e381c6f6812d1bf60fac31e81471bca070c6f380fd03e6106c101c4cb2aad07ce0968dfb03c7149470241c39b2e378a0a3c0f301b201f40698de1050e37b4ab781211c0e04b46fd863d008e003438d86170c32078c01c81472b9214c448182150385078e06c80f31bc5070e6f5862117b503ce03e80e1019e03cc68e8ca5010a3c240f983c71e2d06fe02c80cf060a52c2079c61d00fa185ca1f80d3001a1c4409080f31c46)) (q (ReplayFast.packedGroup 6 0x7cc49f87bd128d0bc60ee9280802b00548019005095240020f9c3ff060a4b3c0f981bf00ce0074035806d05e227dc4db89ef11fa4e844e984ef13d6108c33784d30ca64f8c8f6841513c50bc61ff8305259e06fc0d4806700d6105c4c289cd147e249c1ad897705620a84178435b837e105c21e85a9142628fc18294fb06b510f60df81a9082e261451f83ff060a4b3c4e6873500ce01ac3c286c912ee0ac415082f1124d105e18281f300320074035806d0d0e4e8433793e30a124b4c39a8773187a1e6434786990f0e101eae3872105be4c821ffc1f312810c1618281f3145607cc3dc8a26860b07cc0df81a900ce00e4035806d07fe26144c0868712fa19d420389790b5a105c4bd82b112b24f94182906c880f06a44bf897b0cb600e401e83fd21350ffe20381bf148e1a1c508892303e600e401e806b00da2fb433a86ad13e61cbc2c583ff082e271c1fe84570eda426c44186f12d9d105e36481a900ce00dc01d806b0b5a5c848bb43ff880e248c0df8a470d0e28445f689f30b1601ac03681f30cea06a4033803b007a0ac44b882a105e2271c2d683ff234218848b442f1806e00f417844078352019c03582b50e46101c152829f082d106e3b7868c882f00ec4b69701250e26544d6832d28b1101e0f981bf00d601b433a87b9147e0ffc32a8403a74228d21ffc03920e10fb62c592b287af11dc8ce43c78e7248721d8c7350f0d0d3601d803d2d450bd60d48067006e00ec03586cb045e45da16cc2bb05b10ba651389c30e6e00ec01e86c30c6d08fe11a83b3297906a60d487a10f5628f40d487ab0f5a0ba411f92cf14310a1e1f282dc847f07cc0d487ab069a0ba401c8019002e00f41d88a2713860ff411f896d05ea0a1c364891f192616a4506817702ba40b211fc34d03521eac4e183b100ce01ac11e82b7123e07cc51383fd006e00f491785a106fe02743e389951f5e3eec7cf838f0b520f4411f89ad2d1e28321a6c34d13dd0ec63d68a18869b1eac0d442e985d22adc0d442f5935a0a1c4b642e98f4e06a216cc61125b90916122916a83c71aac35a86af2da2289a0f0c36b2e6906a69a882d913ee0bd40f0834d12ee078c3648a3f07220d6c5098c93124e07cc518806900ce16a42d58a1d0352066c174435b9366249c0f98a310072006400b803d0aca05740bb902d07fa27343de92cf14390d364fb892703e628c44cc806900ce00e401d81bd245e27349678a1d0352066c81c4329870a05749664305807200dc01d8f6904864162180c6cb04d50bd64fb8067006e00f403581e103e65c045188977124e28fc15b87bd054e2874ba089cd05e30ff404e8f9e85d328fc50e8067007a01b44e684f507fa135c8a242d9a6a2291c3dc8a3e85473d7c820817b20510a7620a9278850f0e440f142718e5e2b2a128c4230a7108ee01d803d0d865b4431a87370ce508de3da8a48841b0ff490441f38e765cfa0f1c22b0d92561a0f0d1f11491070e4aa81bf8f56251a0ddc7ab047106ae02580470d4e1a7414e41a187d22144a0f41659276172c49b41478f46253202ec3eb00ba21aca3a84168027188400996be825b084c2239476820b11041f64103862a495461e83be81e723f49d08426818b50dc39c82ea814b1dcc3bc839680fb0b3408a405b80fa016c547407d8e6a2a443da8a8c80b71ee454640598d6e188a027c5b71e3e16ca00ac01523ca12ac8f14015896212b48f0400f801e01f400a81a31ca1003e03e80151ca2003c06786a10e3601640278e6700b6078c2ff86012aa615142b98e63159a040a02dc015019e003c03e8e5100b2013c733800d07f21a8434887111cbe035c70595d1093617f44478e6080b300341fc86a10d221c442378d09016616b424d404f80fa0054728800d07f21a8438d8691009e17f43008e63093615cc25f404f80fa0054728800f0d321a8438d86190c3602dc72f80d71c1614ccafc84c328c50056350871b0d221c4400a804f00b601640f18d090bfe18042b98545014a02de2288a4a814b1c4438d87650a6a55446a68acd07fd02162b98083905a100c406405b81060052027c015001e016c0278083819e493a02dc0cf001a0fe4350871b0d22126ca1895d128da11bc2bc84bf1e76035c70f404f802a003c06786a10e36013ca18946d08de015e2bd85b4809f013c00a800f0d321c7430b861d0e22015ca1f82f900b216b42fe8765187a0a5402d8d210f421e9c655405b84ba0e7202cc1a30029015e00a800f006e033c34c86a10e3a1c5c30c871100b2021402b9463018a016c0d0855d02ae531c99f84c280b71a6435086910c32186c2fe8237098658bc2124059ab02384c06b8ee0809f0054446800e802b003c03e871b0d461c7430b861d00b603cc00a8e9d01ae038c7068e8d010a0a1c02b8cfb287e329408a823d06be02949c18e951ad65dbc56c8c6f06ee29ea00ac07d01e639a407e805b0ef6003c067871b0e3a00540108023022a48e40278e8d016e020c2288d0f054601f4007805b01e639a407e80150e361c7408a80cf004648e43bd804f1d1a035470680b71d12008404181051d1606ac0968e9b047a01647498ad9134652c440f88110fe65104ad882d3286e3a7a041c07d001a0fe43388082820b114410992611a5102de01195771d4209843be408380fa003c38d86a1004655dc2bc8ea11cd2) (ReplayFast.packedGroup 6 0x28ba459d2cf137e1a1c47e8a0913b2134c293489d8a764b3c0188033006a4e14916857d0b520d8c01e888310e2209c12482a7006200d44e0891d14161afca0b46278d5a189a447c5a1006200d4a0b938d10c122363978d7888ff00c401a84550d62134c23f487d8e6e1d8243bc36304911896397862490d30af4434486b9322276415e96812d3d189e01980350ca6189a434c4fb0e665a94b4e82da8dff1ffc27d88812d491bf637f86fd006205740c995330ff9218627d96a4890700c401a848290bb00cc01a87298e5218a22e9c15111c9052e0a58068813f036c0fe92e9013d149e3a384150dae171422c84fd0a4e12ca108c5d30176366a00bc0170421215e00b89028cf3005c33c41c5802e0712428c01722f5213600b900c9063005cb24482d802e581240cc0172465205e00b88ee858b005c1624815802e519a408c0172759203e00b889c901b005ca80480b802e48aa238c01708e1202600b9442900f005c99d4805802e4cf23fcc01711e10fd600b83f48fe7005c8ed47ed802e4b523f4c01711a51f9e00b929c8fbf005c94541a5802e0692017c017005d01ee00b807a8f7f1de43bb817287af1efc1eb91ad08ea46821ebc47907ad1efe7d18fa108e63e7a3ddc061033d08c61368231045e05ba3d8c72910ed1e6e0fa93c304261da238cc71b0e321c4cb8e47978dd21b840f8478dab221e1a311c6d30c45069e0aa81a68027081400943298e620ca21b8c2bd06e11df635b96b68ef75aec6d4476d8ef24ec23aac4cf19f902ee2c280ba8e7f1e3c614459f8752167a396c61d22691bd6397876c8d9f1adc8da45d986da1762346c6b72cb11406075960c83f710b40fd441d8a021072342c5ad2c71195e16695f68cab1ce49de464b8e724dc231fc73929b90bee39c82fa85ef1ce417b463d8e72202231ac15102a61da2319c771252118b639c88308c471acc989460f8ed64a9a2f9c58f0d09176639892cc8af31acca7645678e4e4fda2aec73f0c6515362d193988a9318bc1f895fa8a8314c4324933e8a631ce4316438b84b654621c3c38b070e2a1a13fc38304fd146e1c78d8e8a27005c0b6869d08ca33a2272c0172dba4ad226fc7ad1435136639a878c89273e348a98475228d1236291864a8887432425590ca88834cbca81845f2bda4e449618443088a496c24e86050d96215a20bc4af29ce48f2201c1532b66560a17cc73905f1069ea9b81a6869b0d342a18bd50a7a2ef21a6cba9174a15045d742f5802e49c494f42e9894e30a4b7285bb17990ac600b8e9084ff0df41c08a6e84fb28ec364896a84f718fc45e84b284cf005c336922a8497297c5d385a3179508ee2e58bb4818b054c06241f3811a23aa0f1cd650e621ae415e836d11660db415e8d65037a1cc416d86b906da089c0de8837104e092c3798d70838720d416d41bf804e59720d4c6cb046202a413540c9802e1c7c4ee841d005d01ae5ec8b59075e2db2034c31505fa1ce46704067827e049201ec51b0dfa144a01dc6c904ce09b40d881d48073005c03d889d043a1d8a01bc01701ee48ac44e8762803b4f2c426939e80370c7446a831e80331cac2c492772c2d005e0d484df00d600f401c8037038623f49d0806b007a1ce40f1803b0ed6006400b801b003a08a41b583a300ce0a944cf8807146a09fc93d406780d60dac0e18417088100ee0e1806b007a0e0414f87b50f6200dc5f692ff133e09f4201403780d61ed44d6803d00d600dc01cd2ff12961ebc4a34037807a1ce401c803b243a0e3401b81a900ce42ec4ac4067806e00f439c8039007648741c682a5053e25b201bc03d00ce01a439c8039007648740cf81a9071a4bec483903d007a06a439c8039007648741c692fb006e24ac49883a71eb605ec8328351204901b67e7905b04f64192035c1f312a100f60f98951056200f43da89c2807b032401e87b512d900f63da80c9007a19441a681a900ce01ac15a848d03e600ec51390bb073a136201ec2b1091a07cc272803d147a270c064896d10860ba4b9c403d89ca00f403582b1091a07cc03687b5139203244b98843145a08ec3308492819306a4033806b056a07cc17a83972cc100f601e81f30f6a254201ec03d073e06a4033806b056a0ac424681f3006e00ec51e89c3069a289c35a884312da0bd4365826b135a5c8415e857d06e100f60d481f30a62006c03581a903861e5c0f8803d00ce0ad400b81bf019215241528ff5233209ec8b945498352019c03582b50562070c24680370076270c513884312da1e6c36592f8807b00ec01e93c10c690dc6396837125750ac60df82b113b607cc3da89de8a63260c3da897e85630ac4272c1a909bf25fc0f981a90f6a260a158c1f309be0ac44b687b512e50ac603381a900d6137c158806d037e11b427781c3002e032400e803d044a4e84211801509ca14c414f91af0a6b12c48d34531806e00ec7a88fe904863fc2272c6bf08aa12340f984d308e628f451a876b0e5a0e1c94a877e89bf070c20bcc3d0d1e105a26dc6a7093d132e32886f8846f0a84af841bf837e23f451f81f3046d124e3dc8a42891b26540f987b5132d11361da92f685af0af446b956305ad11060d4895912ba09f44b4443da97216c220bc1a900ce00dc01d806b0d3e45da1ffc7850d920e521adc7950f0909f6114827c860b1ee4aca8bd483e7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1864a6d46438fbe190a433c391108921860aa80f505611b1611586170d8a1aa242dc7392de5215e09f85230a951066023885684fb112c3ae95af04fa1c82146c3eb10aa216ca47841884a7094c12f828c8407148c101959c90bb530ca7c483f82ae156a0d9c6170c6e5af401481b328a120e60de9333260a4fa2414c5a926ad207e0de90589003451423c8f8a8fff437c2fb90fc8fef17842f290d88fd705745b947c7877a2de23bfc17f21611cfe11486b124f91ca687d85f721b51c360bd90428b732984b928b6c848b16e41228bd88ddf3dac81a818321610c86024804b064118ce04e86b3044e115cb3d815d1136227c4388827257e1204b2a86ef0c651c16025821300f51c063a493c4820b0414b7884108c4f174431346ff8e6a1e2437ed3450b611b560c3904e8d9f1a5434792e4848f1cbc3998ca0848b5c1c5e142419f66091412082471f4909161228f948d77171c2e48aa68d0717dc2fa91f68d03135c2688aac8cfb2b8454e84d31555019e29080668cf719ec37b86f321fd19ee87286f121d5145e1b9851683c7322c61381e319b917060de8b4a8b7317045e685b9178117062e085bd17690afe34b868f057d197e36a85c30b822e4a320c6410bea17dc8ee4641a27a17c489d46278e7e16f45ca407980f201d42ad4517844e1afc20d428f851e4cdc35445138e6639c218dc31b24be105a244c4ff248d120e39c832f0ec511fe39a934488fb01bc19c441785820cbc17c43458ca64fe2186c09d0b423da215cc219043e0be2061c0c305564e9a143d44f193e1ccc6b1422d845a3b6213ec3f1081909260448488846b0104ad8843126bd019e09f854b25de019a0efc6810cfa5c320edc2a7053e31320e2c23528320ecc0d58512832b185c39b87208327089422b85470d7e20ac380416bacea3e9a05cc417273a4d9a005c1fd1be21f9405c80090016076a0b4c4570b1e15aa02ac7370ec5014eb469666806702c4059802327f9000612480010f6a014c512891d00660e0c2c88054806700cc01a86b50e51015697987b080a7014c1c1891c80a724742c88031006627b4395862704fa21844d5896b110e4d94401883b13260a1c0ca4051810e05ba001c21706710006124800106c60e0c48c890507020dac1be890b121e2434b26816d058605ac0e240018492000400187b51239000e2d180028003092400089151232014448988fd0f422492028c72b006a014448895ed122e24744d086af272d014635d8483242e1dfa000c24912860004001c7b513d900062e880030002014402a8031006a1cac15c847d11ea23cc47688f725ea22fc440883f09e22004b52803d1342064c0ca87050e1a152c448888b103e22943f587f7024a05a4002805500a61ed41f283d3061a5cec1a281df0cf61a0c320885d0cbd11f6395877f0f6a1aec4e042b980620ae40c9815b2a061ed450542b98e561ffc44096a509ee1ed49978a0a84fb1cac2c48861272a4d8a124c943129e09f44f88943129e09f415c8a0f049225bc018803308fe27142c386cf14521cec916940d06c611f223fc84506c60e4449089af0b16189a124c2b9141e00c4019803517da0a9c3598249138a1b3cb448a2910ea48b44158876849300c401980350b5a21149c2836314520924982888c88fb248431389ae85731a1c55b8a4484fb0ae428b92cf006200cc23e86c90d8209f44b089670d9e2594343847e88fb4b3c39a8c930f0e15f42d4836308fa258448589650c4e257c1c7895b0e66223c358896a88fb1cd43c38363192616a42be92cf006200cc01a970129f61bf44dd898f123226a439982bd05b620dc41c88711002221423e8195007a133c0cb972a8dfb0d8c01986fd121e21a448646fd86c6189c4d289890e66223c35889aa8c4f00c40ae86fd0dfe064a28bc2b90e6a00c401989630d925c04a7d8c930f0e26344d3857d0b520d8c15e891513ca057437e96a088ff1eac4ba42b9857211fc1bf891488ff0ae428b87c713da00c401982a70492209441488a710e6189c23f47c785724b3c9c2857d0b52219a23fc47f13b223f445e4517a59e26d215cc517259e00c4019803505722704153886b04921f1c41289bb114e16a44469385137d21ae967837f12211f1e9678031006600d41248825114e220444689bf0d824e142be886112221ccc37e898b27ea269215cc031006600d435f82b90b0e1b3cb44886f10ea220441588610e661f1c1b18249049e0a9c11389ab071e264a3e3c031006648b4512891b054e0dfc12442b98e6a00cc15c922d0f1216a4504963712310ae6018803306c621ac15c93e90f8e22dc4158249054e247215cc2b919264e14512879511790ae61b18033006a15f42d4891913520ae41c78881106a263c39996e705b521ae1b186bf047a00c40198343044e093c41288211052229c278887327d24c2443593850b520e549f8899a90d72824512899d0b5211fc9f8886a90cf00c40198035136a24544f286bf282e21d4401882b032a0f9c12445178a9e145c4f089ed259e26d435f8031006600d4153886713d24e1491685a906c624544f282492526505a433c627115a1eac43389f51f5623f44e845178a9e14ec9678033006a227439786b90c5222d443988850a2e00f427b84f909f615f44dc89f92422280423f89d4913b22742a7853b13fe289445988bd8f56) (ReplayFast.packedGroup 6 0x186430b97511365274e1f389d0937726ec85349d187c644b24e6c735263d272637891b2938f46b437991fa938b039c98a49c381d200e24e0cdbf136526de33e89b7134a41848879012879f0e3c2e983ce937f0abc2ac8398936b0e741cc96a70c960b0c30c89b4916722cc82649bb82fe40ba4dcc7bd14c126de4d28fcf216e45b486849b593660ae433749b394f21d543798ee0935f0f4c1f2917c923b492c48e418b831605fc81442e385c64e6a4d6d03d1eb6061c83149abac024a224cdc13d13351f460e487d0879f0eec20b82c12e2d0f2eaee89a087930f241e783ca89b70a64a8a84da92f73ff425591d292f325e44bd8fb102f643d20c6c185031a3dca4bcc17d031625e24b2c965216526a61c1837f182d269e81e906d03123d6a4d2d02502f63d6a4d1ca5909a6295a29ac5351fe1268634886a10935267e34886a1094508461a88398817702ec10885a50b22342a4cec06500c2156a4a7c4d7129e134c5cb499b8606002a142c2850569240e02089028fa323743e84999abd205cc1c681d4932f01cc037855e932b114c33980750abd264ea44941b0abd264622583f10381263e0d78796931b29843d98a6a93175bac24f425f84be4c32459d03302f63da2451c14d12d90a8e45982a3114640824c4c36907062dda4c3c19b16d92616b21908a9307061c7b2498182f63db24bfc68f0d3e1a6442d826a92fb5e044be8de8902b1c8412a81a9102925f6bbf8de292f706240bf8f7892f3061c7be49779f1a060486e49758f6a29aa4b9cea11d2a061473449719eca0624853496f8d221a8c137496d8eea575a2f6c5ed015d25ae34a93cc92d31a3cb85495192a241047aa818d209925464a8818703163da24a8d08703123d7a490c17f206d19f64908950888b19f434084d51529098e222842684ab095413143e182a64daa1e7c3e1079e46fa4b3c6cb094125960c48f6c92c703e4ade41b18362075a2cfc59f16a60e945b149618d2a5aba16ac2d52105257e8aa8fe50962452a16ad07705aa415a4aecc83194632442938c8c92b7314462d8c650a4e31824acc259055d25563609606928300d40188f6281c7544ca3e894081bb03740714903808a240a4a8d013027a40fa4a7c4d71705037606f80dc81c7037407180db1f15252e3dc8bd48dcf131422286e6928f251c5ef865917b5251e32d912892870a94a4d46e78dce109626484c508c61092141c283055d10ce21991a5085a46aa219c4390866466a4a0c61d0e4124fe025820f00f5231685e8475217d1a0e2f28682917f450c46287cf03ff22fc0ff49319f161bc47c84915a05e1bc481b42f3842a086c17940e18c7e5be206ec0dd01b203847d040dd9f06037489040d1922a3f8c0688f8281a7034c49f893089af135c26a8b7a927f037406b8f4c92633e2c0688fe481a7036407080d31ea10f2e8bf83cb232924ae7f286f11fcd249e3de89258f6a2f5a491d0490de24142490c1410276405a48fc04701ca01ea48ed1210de2449a48dd0710de241aa48cc21504360be248bd06f1f9e12c4834491581b2034c7a749138f7a2f52488c2a7054a2ffa349c6930d4a1282487c2a517f124361ee916492171eacbc549078ce6193c03d490591ba4f22481c03f1fb523de06a80db1e9909e613a82791f9923c637b90aa91df1cdc90d48e58d9257bc13548d582ae578a469c6910d42127a462c043007e3f820a5c14b0ef21dd41df48bf8402082c88841ffa22a07fc89948b38546061cac948a5805a581a1b3d43d14fa0d9c53748a383023d52448c3e321a5002e13b800a8fff14acaea47f78fee1ffa447ca610f7a299a175c6990e6a0e3c2e992550ec6105c2a4934c85af0f941f3906083fb40fc1f1903c82071cd4079938b034503ce47e93510f3250bc39a877303fa1d940aa8c3d0d320bac3b0821f0d1e1e1c19288bf116603cc08185d3114a0ce40dc96db1f9e1bdc16b40f383fa03ca2e9c32f26f903ce39a87650ec2087c0aa80f3047a30f43cc868f0f0e223c19788d281e71cd40d1877311221d940aa8c3d0d320bac3478787274203cc3cc9351064a22fc45987610d0e040c0cf93bb2e9256e446a889d27e2500c31b81b905ae1bdc2e942d796962cbc5b982d70e662eb2448c7350bfa0d6a2e9d06920ce3d6c81284ab08ea228a081c10303fb5d7c462410382061cd43b081fd0cc203ce39a8761088e1d9410f953f0ee623f43cc80f302964c920fec7350ec2111c3b293a126ed040e45f87351122339439a87650ec2087c3b982e52aca040cad781d50e4200b401481fd05fa1e620fec1a30d0e5614284410391de0e4439a876502aa1d8410f82e50672237417f95650ee6174c47288b30cc218bc0e381f1034617fc3cc924f0206033c0739097214a42a482f906b1faa427480e84370a4212c40fe813f28ad23be39a876505ca05543b0821f111e1e62472c785270a1e2436482e529c522fe07688be912322cc44848d58e6a1d943b081552a5e3394469c38f2df1231639a835a917f1cd445ed24f0ec922ce39a8cc10ec9229639a876502aa1d8410f8339249e30f49d096db2e921a3c34f826b2e252276b31872091231cd43b28761043e055461e87990d1e1a7c3c3826b111e0cbc9fa9254911f0ce41da839491170be41ca48878fca576a43bc2a717f521ce2a7860a90d71ccc28c48698e72)) (q (ReplayFast.packedGroup 6 0x112c0df93512836156c967879907f203a429d843f2a060dc42458a231166092c3da8a2086e323f40df8799000230f40f7844b26a2506c2ad92cf072e5b6c9d0843f2a060fe4074853b06e2194421787b516c110be3da8b4f17d24af4599437194462a9c5234055ac7651bc02a41bf800230f434f868f037e09b423f88fd01d24d444ba81ff928626b20dfc8fd187a00040f79351037e07fc9a3949483ff4d4447e879903fe0dc446492cf072d0dc647e9351019507fe3ba834f0196033446480270046169c4db963a83df1a743478a0b093e17ec0ff41bf91fa30f400080e90d3a1a3c3cc9351274214ec1fc81bf099e122c649843f03dd034647b80d086cf18bc99a41ff91925baa0f7c5771446256c77f41bf83fe000461e9495037e07ba0ffc775029a04cc015810f021a28d20dfcc3d0d321e643ba8351072e5b8439a8a45037e2ad4b1d41ef987a0004a4a844b0d3e1a3c9d081ef072e0e542d6826b0ab623c4317952683df23f461e800101d21a6434f868f0f321dd4a01834f01ba4b3c1ce88f104d61524a6440dd889630f434f868f274223f4131935100f2223c2ad81f511e20564a93862f01ba09ac4a140e98d3a1a3c06988c911aa262a069c5fd0c025252000c0e906ce23f455b935125c64e8413194892836156c9d0874d00024d443cc88fd13a615f41cf87c301a605cc34383711496420c4c4897481a730f434f9351055e1a3c1378215131e1dd43cc8699291210bc11e941b03de23f44e98a032db60d5ca7d93730b6a15c4a64867d1206034c0ff89748f8710fc34393ba885f4e8cb6a966b085e0654b32834f2b1d10bea2a89ee83ff261437889832105034e0698931085e07fc45f87c325ae1f8449595db2dc6134c4af4ab786ce4d4447e89ed1407055cb1049eda912506c84986090ab5274e2fd84ea907f29ec4af4367907e1e640748c3d0d321a7c34793a10eea280c229875f0eb227b41b3878706a20e5413582190cde2ad4522868711fa13ac4a789d320d52ad608981951b4a15c4b04436793da280c41f879901d230f434c869f0d1e4d443ba836687b30f648b243678ebe10fc2da826d0ae253241ab8367135a300c13f916493db30f43478c9313d927be22596d50e6e27bc3b14a8d91fa13ac4784a0381d230f434c869f0d1e1e643ba8a8d0e6a324c3c392d302260d441ca826b042e280c556c57128212a364f685b70bf623c24f6c79901d210fc41f895112e920fe5468453107e17f40748c3d0d321dd43ac811311fa040c3cc868f26a256dc21f8231135659ac4a183d713d92a3647e8a6fab6e23c2079c5b5097e29ba074c0e90e6a30f434e87130af603cc2da84bf116625d2079cc3d0d3a03a438987350af61d640ab962101e529e6258900881e723f4adb80f30bfa12fc4e34a4b89a627b21b8cb7b164e2cf45b38ba10d620dc2524c4b11fe1256e3da82a512b527be3af93a32daa571c99a40e99492292c2fe80e9054630f4347878712e903a653c8a4901d2292c2d493a111fa14ec4f74a7b8dee40f2074ca791492292c2fd85fd187a1a649d088fd04c64d443cc8a4714f60abc5009435019e03a445183bb151a1d7c553c923122a1bc44c04a8d85fe2a3454ac3e5151f409c0bd8f5c951b19f47e59013204242848b64a7b9492292c2fd85fd14e129e65248a4b0bf617f42aa8c3d0d3a16d42bd93a3274230f43479351072e0e74a018a7914e225d253cc55726e6096450087630c6e5d22538ca470dee2692500c5570aaa2802525cc3d0d1e324c34e8577097e23f49d0853b149629be45989ee949730f43478c930d3a15dc25f8a490aae23f4adb9621141d292647e84eb017616dc081894f111e291e817904902f63d9205dc8c9187a1a74347857719264c5405d4a4586ae05ca521c1a3017702ec4c64a3fa69e01ea51ec559055d28ee23b84731f1128b6010875f0eba28b251ac1952c7528cea3684bf01de271a4f2c9e513c20f5a518c7112a521d8a517d3bb2459280e3b182e1140528b608989f71365101e203876294571ed44a94a299256453c2559156944f1b0cb4281b2937f09744df44a1893a1b1c9c284a108ba1032512cacd1569288e5358a5f14b6297452c872b240613ec2c492a2870329d45388381152128862c58bb0943b1b2c12b86a8934b269481e4a1b88a61d8a50cc5b3143126de284819481bb03748358fcf136e2694255911e92cf1274a5686cb12ce09ac649845d28de286604189c6942722cc0bf81891ea528467e5948d1ea923de06f88f6941f429c37b906c941b1b2c1364a0b8d1e5cca504d43d06fe301a4e4c261276d002e06a800a8b5f1cd4a0040f3907e03cc22985af139127861f389e0940b0b545a74a038ec6571c98f43d987be0f6488b403981de49fc0318038940300e403182b493ff1cd43c44289851248c24fdc7b90f6a2bf24fcceff0dee26ea1b3c36722c925de4bc8977226d27de077803893eb05f484549f393e63e040c4910693e705ec0bf8fc893e31ee45c540bb817622ca4f1c9e322a5246e3dc87b517e523c648d86f311e127be52c89a314be29742938a6493db1ed45c649eb9dca1bcc7a449e98e720b9c3b149e58dee0f5a4e4c4c1138f27244e349e38dee448a4f0c91d22421d7c4e849bb937641224efc25d2c79272637b89c893b7113c27a49d98e421d8c16f931e93ab) (ReplayFast.packedGroup 6 0x437c0c18f8e85e70a941538bfc831703e451f418585e60614826817d206506160c5818520410bce820818b210d0bae827877f20690b8667b8ea485ab3f1c882817b22bd0b16786817d1d010ace2388ea6853722cc509902103063d5212dc9712091088623387fa839736bc61b8cc31b66231c64d41bf81d64e02087c7950f15033622780cc81d329e48f440dd82a656ca000cc3d00021a6402dc7750189000647e80dd120a00044c980e88073174418240018072000406e814d058a04cc086810f004600a497182e1274201243ba853b187a065434e8699034a532c45187390e6a1d749e496db11e202b4a1f822100b606fc0f081ca844306fc1b341cba2720f948de41bf8de2088206ec1bf26a2264c0008039039612640df93510f3232cc1d88c3d0d324e84248958b0dce098c07782c50eea0a6ca8c82d504b60ad4179821b05d60acc51480dd07ca471a159c6f10f6a281214dc001037e0a6c0008039039612640df935119660ec449341cb837e0acc0e54367924627d448a42b3837e0004077946d053630f43478001007206fc4ef83b10b6d00e647e80392742265413183c6807300040df82b3089e23f4a8d8557039a133c61e868f19264d449d0853b00721c4c99783668537155c9a880ef055e0ad412e821b05350ace0009351037e03bc162860900f20ad20dfc8fd01d300040df82e101d24e844ca88f0837f03a41628001274206fc1b8844f079e098c25c84bb11d602bcb3682b2879f23f407493a1132a0f1e9d0891b0f724e142ea894721450dc607482c5274218242b088f086cf0bac3da8bbf17d2149c5e542d5810e1d64089805102e20d5c2b894c881d3000461e869901d223f417082d5010e0d9c1e3837105d50f1e3ba87350d0e586a1b8c00111fa03a417093a104c6518c16a87750f320d9c2aa8557010e0b141b885a702e24eec51681f686e3292c4af83e7234e29248d743678f322324a36892708fe5b849dd42e18922274a16ac8fd0002518c9d0826326a20b545328a5d14b2293c20a82a51fde46a425691a685ab0b8447e800128c60b1461e868f2742098c9a8809911e21d6416a92cf0d0e1e1c1b1836716f62e545c88b2717361dbc22b96950c26188c5b394fb16190d9e41f83e7122d0b5616293a105c223f4000946304c64d4429d82eb06ce540c52582d486cf0bac48b86f712b50bae3da8ba085c3232403c800101d230f434c869d0d1e4e843ba88f108a61d643378927245a0b84b70857b0166598c4e442e18b62125c31b8261248a289c01380230a12216a16ac9e120d509a63de8b968497092c2c58591176103a661e868f19261a7447e80010f320b1416a85570aaa182407484ef05c2160c17585730a0e1c4c02888b904d20d9c3af81f686cf1d8c10b8a2b10310bae2c18087187a1a3c3cc817102e64eecadf8269042e07da170c2c505aa182447e84cf187a1a3c649869d27424d4429d85770f6a256c77f8a6a85ab30f43478c93124d0b163f1800085374d4461e855514021a7c49f8715063e0d7cb7c427d87320e5c13082f884430b543da895c81bb03744bd421183fe34b42c58d3a83ff2a945588589155103a607488c883ef24341ec41bf853603a60788608800303a400081ca81d303a400093a1132a06fc0e488f10bf6269c37981ef92ca41420e7d1631fce12c48a741cd889e424a0e5d351132507263dc8a68837f000415940e98002055c4cb819e819b03ac27740bb87fe0e5a000c77511fa4d4461e869f0d3a1a64000873901764d8406696f90c960f1c161835f022606fc07481ef03960fc413e82af03fe14240e49221121220420dfc001187a1a643ba80bb26c20334b7c935111fa0f1c0dc875f0d1e4e840df88ef039a0abc53781ff149e299452d8a530c4a298a0e6cc3d0d1e1dd434c80010e7202ec9b096f90d3e0b0c1af811326a223f4325826d14062ab44f641cba2de073c13e41bf8ebe112c9d196d505c2566206ec6f107be28a2066c0bb00024d843cc86552ded032e42d83f100a902ee47e8c3d0f321a6400080bb03de112c0749351274206fc15780cb0aae4b3c1cc82112db6192c161950307e21424b1d80290042008c0fb80cd01ba206407c95be81bb0ae419a81cd0441032e9a881bf055e23f461e87990d32000439c88a3017607bc07488c92dd6032c175839904225b6c06e41bf91fa30f43cc8001017607bc225869f0d1e4e849a8838d037e256420b83ba817700049a88799017625641578417071a0eea079c6f713c102ee61e869900021ce405d855712da03cc9d0868f0d3e15540df839911fa324c4e9842f0e721d8c61e96f9082e0b0418f8219131d06fe39c826b05ca072c0e7866f0ec502ee0798001187a1a6434780bb037e324c631857101c106fe03c80f3000230f434f868f27420e64546826b08a64dd205dc079133a03cc0008739187a1a649a88799274202ec2db85b12e020b1445185d32df20f3c3e882f881e7000461e869d274223f49a887990a760d441c7838d037e0d9c079857713a60dc2217c75f11e10dc65388943134641aa1b3cc3d0d3a23f4adb85fd0aee12fc50741bf80020e3c3cc83510b6e02ea000c1bf11fa30f400081ef08960fe4074869f0d1e4d4429d941b055e156c967837122de085415a84e92b4652541b385a72ba605cc1518a2286e3000447e8c3d03de))) (q (q (ReplayFast.packedGroup 6 0x1c4031875900ba121c24784532a8a11b43af92050b661dcc04780a301a226e44d2932b054e2842047c52d07ee023ca6a8096811f12dc04783f6814f002402d805d0ebe0b5c079903c80bb03742b0805c811b00243ac875f0aa6114c02d86690cc21b0c046852b0a5a02f420280a7017e122c20c863701821efc065847710b603e69a58396814f154c024807b123e029c06480c0811b1b0c00486690eb2016c046848b0c6e03e43df80c9004e0094a3d946b008a16ac517817324ce4ac40e840f981f21dcc062805b0012023422995450ebe26e44d283e703f903e6008805a811b1b0c00486690eb21d7c2a9845300b6023424b891f0c6e0984bc280a7019200443b985ab018a0b8c390852908f203e481e8a7b13a103e607c935104d2250c48b40f985d20f9c837408d801219a43ac855308a6016c04680110ee6031453889b8818314ac2a9804f0ee6170c24e844b08c20e5205fc553009201ec295808d01f2013c3b9844b018202fa046c0c9011a258a064c7bf022605c40b783532a8102fe295855302623384225872d017e023c37682f4817b05343cc40a3897a122c190848f08b648142d98773096e024404794bf0eda08cc403802f072a0b1c08a405d8eee16ca004c0090609011629c84ff0b6500260d18008802353bc2d940098aa2016c28e80090a5614b4008891d008a117c48e954508da123c243848b11de017481e84990de6453c8a48fe7039e07ec431885525ae1f94b7182a10179017648e847f097a129c2318e8f224e447c88e84b707d607ec43188592d7e442c42d825503610046004852d0a56016c2bf8011008b276c275807101d6119c2db873525a651c44ec401188be0f9c838805b08be002429685510afe551423683e720d2122c219848f090e00447ad9067122e3f3c1468886802314b421989410aa6154428e847f0832129c0fc805d008a050471a801120c101767cf8fa5051a179445087ab0b9d011602280d900ba419a008c4b70eba31ec04794c3036a0322004c45f0a4e15fc02d845d0ba6123c24588ef08da1544aa2845f0afa14ec28e85bd07ce002406c8f5a801341c409d804112823d6c833843904021f543f88129024a0024008810101fe028a100c201040a082c82d905325924182051c4391c5e38cc02087d310be1f3c3ee885901465afc200823d20a61cbc92f851520b621fc18487d68ba713ac2d885b70eee13fc39a87830a72044c23b84b92e1d16f622f83e7202915fe22f88f088bb117c22e852788c640f224cc6f31f21118e379905088bb016c22f855111e2551422e445f93d250da22ec9b9134a117c22e86f31301117e0bd86f3206d11763798f8087ef14ac29683f70895016e02d8304829b1dd40a68131a9861ffc09842e985d25b943138ba2850b065c509420f841e0a120a5c315029511062188856885f169c220423b8b9208ea20fc37b284910763af95fe880b117420243ff907a19e2190c46308390bd619082f4806f113c01b43f1a71613ba1e4c3b3105909ee36b827a83430d940d042719a7a134c68b426594be29b42de8a60819711dc0b9405b924e032c02d857f085d032e02d875d059e324c34a868f01361dcc3af855109ea01c4065872113b20b7c9ff80ba83971ef43d58bd8819714a4a66405b834654ec065805b019615fc485411182fe05ec70040cb87e2032c138808703962104a36826500e2324c4ea845f1082099464995610f7e021c51981112bd2201ca6441cb8f7e0b3cb8281cb0eb22862138c0cb07e21f8c4fc89b883970f2cb82961a8197032c22f80cb09fe3bac64941798f56072a065c0cb02f2290c24c817282f3032c1f887730136324c9698735270a1a3c34a83c9083e4e9426189c52e9214a4138811308ee05e21e4c3f101960ffc0d1817306a20f221ffcc930d1e30f49c281a313f20ffa1e4c94f0791032eb8280ca893b4ffc67040cb859e0fc424e8693079615444b389b5073a1c7c06582f888bf5bbc48543f18ba615442ea85d307e21ce41cb839d045e1cdc2a994d30aa21644279949109d61b2c13595a30946117c4cc852687e3174c2a883f10bab1644a4e43f18ba61644275855329a6174c1f8855109e6017c2ea852709330d4424c45d5873202ec2ea877709fe117c544897f102917560b985268ba7154416784f509d603ac20f444b8aa60124670852b10990226044844a8b871dcc2a98ce10a564d322c8c8fd121515fe04d85618ee60312233c69b0d4a13321f8d5dd133d09c629d829b08ce271c32883f115722b4454e8add09f609c21f8c9e30bca0fc2293c29b1319142610c81b689331e6448544938f7a11c65ea87a72dd1107e969938519260b3c347869509921334a55841f2e910ffe23883fe88ff03acb754479898a2b1c98344778ef24f82238c47108ee2acc2de8aa888ef16ec2e18ada88e32b9455585c915a1119e041938519261b1c36496d50166279454b8a9d0afe2a6a225ca1d247108469c2844b09425b520ffc1ff0422168c2c88d2a87ff5b541b887ab15450fc68d886f723f10f7e25484ad1fa50dc61b891f91f8e11d48f343d987b21aec55485cb15890f665678adb0b8a2aca1e7d4632b16574467d845b27d50f1e30d86190d421a6477d436786ce124a1b8c3711f7a11cc7e1437188ee11e48f243679476200216ac2d506ce05fc0c48f7e86cf) (ReplayFast.packedGroup 6 0x125ea74854682d7227c95f8803113220d41b7816a89271ee4656448f8f7235ca245c3730c65106639a8418838f071cb0140538b16014a243d72925261f22242c6110f950d2e37d834a803b057400e447f8f5635ba23cd41b101511de84686f12129119e63687ab18cd118e39c8462803b0e8400e41e783ce1994326410587de0412231c0f30ec911863a384f908090d2e38487030e160d2c2b744058ee20af4399922886ef0ddc2d2840488bf59f46ca445da3a2473c29090c0874713c41d196c30dbd112e1d096b2885b0e9c216443dadf62f5206bc0d7240e467a21cd629064510ce32d93f8885b151c41193d880b31cbc02c441b8b961b6a13dc41504f50d2e3b8834a883302ec4ff441789f25202203ca8f207d101624290ec88035a4442443f7864e0aec1d3964687d70aec193964682d70af40b5941e875f0e44b6543ab8f2623ec2a34393a0561c347b0434f869e42221c0c3e326590d3e36a8f6a81ab03544cd4337866e47041f19196866f0f441e69182866b475c3a891ba86434d44a4c431f801a0fe44694319865a0c9c5af403180623d7a0e8c21703a10c2603b806f09e5087610e87668127135c049428d851a0c220d9c8a5036504de2fa8136851b1a0c14643098d06456c2f09150860b11249d14145827e051480b42f5817e0f02171c501004e582a13bd1911ff609dc8bc42d781ee52aa163c75b0e410a362f885dd22a904de2f890d8821b043418c813685171abc30742839f0e060c86a428181e257349d49482829b11140a6425584aa2fc213ccb01070e29da138c6eb0d8909a6078946c84bf01ccb37425596ba0ebc5b942518a121292119c697052d086639a93fe84171eac5dd4205874a2dca0fec1fd23e9073eb4c8ae306f632620dac1b5039d03ce19b80f284030e0453a89a8839f073c2ee85e522b107f62f585ef0bce45420dac5d70369073e8ff85f522bd032648580c8836b179c2f7915a836306c42ca859919fd06c669185931add06a667d80b12b9a022c26441799d4605ec701414d8d022a7a09dcd170b1e367206dc0db209d037e13c905d04ee3f4206dd03502f63daa06cc0d92246036c7c640d981be03647d14131801a10e42168f368253279c50a83fd137902f600480bd17a504566d683fd1a2504063af953a81ff3cec2fb8ea0817b02f434c80dd987a331a060c047009a131205ec101017a03041c880ff055e15640048130818302f406096fd0251030605e877901fe0024060825d018a55342d9808329fe04a406e829b2776545c08a915e81bb1edc57c40c1817a03fc51e812880a7057402940bd81ba154409d88fd0e6a02f406084ff067a14e49d0972c8183037409d800911fa14ec0a683930181053607f8141a6a20aba09dc0dd0eea03fc00480c529fe0e5c1cc825d027613fc070413b8b6605cc14d8a6682631eb45f841298f5a5e2a07fc0ff020300245e940ff81ba040407f96fd071e23f4004853b018303045d64115978e16ec5ce4101820200245d6410181ba03fc39a88fd0aa2040427f833d274202f4b3282508203037407f8009020623f49a896f916e62f1c5ce85bb26f2040444f832f257e2cbc46b8b4a820348548c183e5224903fe3db800917dd03e61d283ab164503ce19a807a81bb037400487ad17a503760048bf081a31d5c20f40c98c2a501a060ca6716962e742898bc681470094b8f4093971213445ce400980121a6461e80930011017617c839c8013017400440958452106a046c28b07810026004808d01924d44249408d8182028c004808d26a24b9c649408d81461dcc06280c1001253fc04a80d113be023c046825a81a30b3c05140c18012030406493510182124a064d41b2912158a060c0a30f021dcc04a800901824b4c457821b03964d4461e879912b2101c27f8991087903062a880a30f061e0400480c10b6255040e5935127421e6419e895925820d3c31b966508110306051878126961d7c00485530aa2029c3b980c529fe02540e59351187a4e843cc8cb3297249bc9dd888f04d2291c54a9046814f011c4e140a3814613fcb8d890b0f320d44070843e814716cc004809512161dd461e8799137e03149dd94951485025e2f09152812b002422794a32a36116c04a87730d8e025c25e825f0505025e004844f2a36528c22d8095014e03dc060844f012e028c2b140c180c6013491282b4817f0a0414586a8814f19b49f5941a8147154c01b40978e6a158a04ac009089e1644a8d400980121a6461e80938f560a52046c7ab0f7a09c2004c1a30011016e926839480130024182404587ce26ba008c8c51edd0026004875900b6004402287bf019216c42db8027012a024c3c186a9011a02f40e5408f8f7a1eac572408d89fe114c29c86450846017647e81ca808b004402d85b1067a072a008c0090eb21d7c2a9845300b60234053848f011e19bc04b80110f7e0324a3d8645008a14acad0849d019621a407c4045808a16ac9dd93a101460ba46189124802300242298553014e0234047866f012e016c02e954508a619bc3af80110b5626e44d280a3a7420ba490a4097a536138c382408f80b600243ac805d014e123c046875f0aa60864a4888fd011e1efc06481a928f612e404b852b2b42127420b8394812f084c10c86650a721c7c15c831f0f7a05e2047c05b014e122ca488009094e)) (q (ReplayFast.packedGroup 6 0xc00683f90d421c6c34880b70ae6128c64984d6826303d445e40b78d3200dc2a785fb187a0f1c14a8e4d016e16a43d58590816f000c01b85fd1c9a1a6461e82950a9e17ec1e3800d07f21a84348849f12fa10e42aa87110b6a059402e80b70ec64b144d9880f072e0e643c882ab065e0f1423b40b78aaa155c3af8c6b0bf617f4351871d0c2e1a4430c97690cde4d6415c818b07350176350861d0c3605b4408403780261c443b2978d0ec1004e30586170c321c443b0955f0ec9003e3fc839c800700341fc86a1016e155c00181190046003c00980ed0c0217b2009c00f016e155c001811900461c44ae086db286e186430d854f1dde15541708013079603c401b80f30bae37da009c2e10e3a1c4438d968b2afe1a6435095d1006602bc266846f01e2092c07485cd1725003e38e87110e3602dc00195c12d16186430d854f1dde1a642fd8c3d078e0a54007938b28c61b9c5d0879f1739003e019846f0b69000e02e80b70e061bec36b846f047a186430d854f1dde131c6a4800f010e1a8438d85730aaa155c3a6800d006a1a643518711187a182414a80f104d24c5c236881903f236fc3b181310566005c07987f3042e000c21f8705002623043e7838903321c3a009c81310b2004a382cebd0f223ac2381c6a10e3601742b980b7001a0fe434886011926268426b46fb9c8e0bac2ebc6a10e3615cc2a7800d07f21a643488c3d19260a5425f823b255607fa02ec6190c3602dc2a78eef0aaa155c34c871b0e2217f42fd8c3d078e0a5402e85d7265e4c5ca3186e713ee27045ce45d7816e153c02e8699187a0a542fd83c70bfa51b4461807113aa4b14aa1405d816e1a6461e82950a9e17ec1e385fd0c32186c777871b0e3a1c44b4586ed28c6390c373805d0ec622bc3aa8b9c80bb02dc38885d7271617f4376875f00b91b9e03f823b1c410176a9d825d00b9175e05b85fd0dda1c74388871b2d161a6461e82950a9e17ec1e385b513be1b9c718807113aa16441f38ea4816f175c043800d07f21a8438886fb0e0603b42f680b70ec11c0e30386fb8e221bec07688bc8df7175ca68860a80bb1c7430b861d2c7e01722ebc7110eca3344388871d0e365a2c30585d701e2124437385b4856b5da415a46f18d465da447146edaae238a2373d2cf08de02ca2ebc6170c321c443b0860d2f0e1d920c1d5890bae37a40c08e68822304446f48ea1030639a236fc7112b8259443b244d7897e391a1b9c37309ad13d6032805f09e91b6e0108061023104460888e810312379a340c9432d51024e04986808db305ec7cb46d7801a0fe4420962713411b5695a86548a5714ac7cd431986322cdc1958b4c82fb05f4b97443993ae38a218ec43906391b1628483cd0a2a4ab42b046c3a5a238a209bc1370e511aee3798cce8d670f041e8962a8d5f5ae43c24693892213aa1c3c38722b11a0e7af818320511a064a78bd28cf319e45ba467d8012000233cc15d179119560418e468c4723c45f686550ea6188a2f0c5e1224919a60dd8c048ccb0e54151403ba45a00ea32ec5ad0d8e597a32dd1850e9e460232ad0790e9e41f2083cbed020e33320fbc2b503ed19361a883948c6f153c9f946338e6a0ec405e87648c5f1eb463a4471ab2a11c22a5c7530a9517962f280da8507545414145f58bea412a313c54f2651189605e93288be3291c2f885f72095188e3a890ae8bcb17942ee904a870f05ec7e2413b870e04ea124c11f023a01bc8b8418781e209220bec17d0c463e120bec17d030e3dda311c18121a5185609e90188bdf17bc81d460f8a6e013440445eb895a462a2e1c7130a6516ae2d585c31911161683d902703063d72141c22b0bd609aa10ec25d115e08743a1418d92ee25e40c68282895312a42cb85851aa912a66ae858b1b3103a607484a9095a401a2facf6702f640c22f7cf5902f6408a2f5d3ed24e60a4a26dd4b909b5083e25684a91fdd06dea3c820f036d179e14f8c2e80831984477403f808200fc7ec427f84fe3032001d3730006238a2ebd5891d2903568db90c3231603547fb45bd88de16f206ac0d522e916961bd85a48bab047c08e9437298d174e1b48a088b870cac63845bd845e1b244b4896b0d51148e8ea8523218d11f6038847c829f053cada45bb8b760e4a0acc1590ab516ee1e889a4880f0f8c20345ab864e0cb465c45a586d20e0c63c430b8e920c2a215c05f08550c2e36c830a893b12746aa429d8e8e0a722ccc4550d6254e21c4c6210cb90e1e2cd85851a2102563698094870b0e141c38389181d165628f85252189123e2478d708b27047c9c18a3124d116462c885c90b8e34d22c8cd390b9635ea0bfc5910b2606240bf8f748b27439c0bd8fa28b23434489181831f0514b67d6852d031205fc7bb452d8a5a434a2bfd03f20f605fc8134561a0f640fc0c48f5c8a5b060c7c2452bac6605f40c38f748a53076c60d452787a6449228bc29f185514564d383d10a11144e4888c5e8a130a6c1a8962a892f1afc30982250db2125a185c1dd074e0aec193830a85b31d2c16c45018f56348a0d9c737036513fe3d5816689a313440b44385995e0e1462144d7844e5954410889509e223a2268d6d70a8d12e60cb884a894b115c28b83730695122e2c5848a893b1eac6ad44999176133c44b918f0c050a863dc8cee849b1acc15082250499) (ReplayFast.packedGroup 6 0x3c3888787000630f402e400f806a004c007800d07f21c4402183cb133e0484457876280f301e415b40858d421c6c2b984bf07b23d1a021c013001e1a44649809b0006010c000805c806b003c01a844f010a026c388809f02b21d8a01ac0a70d22027c009800d07f226840428c93136600d2053c09f010a004c6d080131e9200341fc86170e221d8c07f80e32eb236b201ac1b1006a357204fc101001d0216388809f014e003c0428699187a004c3488c93013e570495a86190c36026c77780030ebe02dc6fb40bd8f42140204fc00f0026026c00186990d22324c0428c3d0202027a05bc619097e178c51284e107b24c3c0ff409f8d421c6c2b9809f09c20f64726409f808612fc4f540858026003c2aa8003001a0fe44d089c10087003430b8abf15ce0ff454f4013801e026c388801302a6142cae08085001e1a64350871b0bf630f41e3857b0085026e2a780bc810b286c2ad4035801a185c08a4013806a004c635404380060f64b5a4035aa76004e0078035001e1d7c07180030c2e010c00b808500262b9a042c00d07f219c4a9e86212a91010e00786990006153c61e83c7052a39341ec85a9006d00d62fd80bd089e056200bc00315c2004e33e808e801f5564078815128e603c40a8800f142e005ca9287110ec2048400180e5006a004c348878712de1a8c38e809a806b0544173811b00421c443b097690561004e00680351e1639d40428df51d5e3b5c76184370486010c04f400f81e259440018013016e527c00786a30e3a0d7c34887110f0e03c4a92896f001a0fe43508691093e2a746099776801f527c00683f90d421a4405b849f01e2549400980030c2e0b9c5408a9d15ba5df40de8a7308de003a05bc0f10026527c00180b715c2000c4c640e3801a0fe438d87170c2e1c4410b82e501c503c6078949f01e6004c088814300061c74094831f0716546417d846f039e38ea0a1ce291c620f6c71d40f3a93e03cc0098003001a0fe435086a30e3a185c348861d02220d7c1d88e3b186a0beca1f849f02510446079801300060444094c00d0c2e5bd455c41118e22087418f40f3a93e004c0018d3f15c103c630b86190e22557c3b040e5a67203c40a886db0561026e1af8200810b3a540a18f0a80d70ec4001803680bb00dc14a404f92ea299a01bc7ab1b0d000e01b8003034500de035805d010a04a4042805d009e01ac00180372b8206744b9408580d601740a9804f089e000c03fc0bd0ab5017602780030d421c6c348805d08721bb4a6884d9010a391a02ec05d0136000c02e865500d6000c027844f017a01740ac871d0d862674272827c80bb01ac00180bd009e113c34c807f12fa393402e8c3d052a11bc34c86a10e3a185c30c861d0c36091432f81f3133a01e40ac881103a6222a02ec07f1c9a25f40358003017a013c34c8c3d048a1a6461e82950c32186c0358003017a3bbc22786a10e3a1c44971865f099a011c0df80eb00ba0e5c079876305f2048415c8c391a525182041d6ab16b901fe0018037009f01ac001800d07f21a44041807f017a570402789a109b24ad4088404f80d6000c03f80bd010657040c18153023e013c3888763016e0ffc2d9407f810601ac03f80e5025357040c1411192e6130416240e58e22020c02780a78a161d8a041c06b00061c6c35186190c36020c05e85510aa610e437684c70a72108c563958b01ca33ec48f82a92b86085c1ea408380d6000c34c83c71c9a197c3ce407f80d6000c34c8c3d00fe0a52027c06b00061d7c229808302a6156c03580030e361c7434887110c6602f436f968b009e0442041c06b0d3230f414a8003010610e472680bd078e197a041c06b0d3230f414a84530ebe000c38d871d0e2201fc05e89dd0aa61bb417b89f7010e54ac378407f8c32186c77783c728c6197c7108ea51e7a01fc2fb8b9680d71c443b280a70e221d94035965101061c6c38e87112d1605b40c1806b00061a643888c3d0eca0b9c2ea8244810701ac04186db2a3d020e3888765010601ac38d8003016e013a041c06b00061a4495a850b12e6136404182c4801f1c443b0821f0cee0b9c00792c728320ad2088c083058a25ca07dc49101e2558415840b78d221c44237824905ce1e1a035c7110eca01ac053c0a700e654fc99c40a7800648da035c0030d421c6c053806b0ae61b0c36b846f0ca901ae30b87110ec218643b2955f016e10e40538003001a0fe434c86a10c2e1a44a4f849f0b6e16c4094846f00ba30f41ca93f100d60efc71e40b7814e000c38d86190c3600dc2638533016e57e499c40b78e36131c299949f001a1a6435086171c52130c2a294631afe27f46a28d2f07f6363403f80fb1c36388470c8e0b04063872053c0030e361c74388897d2d16029c01b85b3293e11bc67d8761158e382494c807f172d029e72286c30006003438892b51c8e1bb436a850d08de08742548e31054e307c61040378bb611bc2ce4003801a0fe434c86a10e361c7434887110ba2000c05b80370a9e155cae081192d16008c05385fd0c02128c61e8c93078e0a5425f97031c023d1c79d8e810476387c21a847501ad029e38e87110e3602dc01b95c12d1615542ab854f00061a64088818302da17ec61e850b078e0a54a9d823b014e05942e38b9482db3a94742817b1c09059630d8619158e10a43738b92816f)))) (q (q (q (ReplayFast.packedGroup 6 0x3ec5b7426788ae1dbc9d08b71092e4d44591409588ae2eb45b486b102ba0da41a59351012a2ca2126c2a706e5087602780830b5216b40b68559043a293cb6d813314ce29345288a531286089418593a114c908762d496db0b5a05b4099821d174e2e045888b4316ae107c41b88270ab2151c595421d8b5216b40b681330afa0874133837f060a2e2459d82a7063e2094417885311320c840ad855928062c945aa824d074e0c9c0bd83e8864359a45bd93a10ab25b6ca8b8b87164a2d541cf88cc863f20d420f96db16a90c161bf8457013a1afc18285f302b61564a01860b099e12044378875106a20ac2a3841f16410c1622b876f274215645a48497163d099e27d876f02da04cc582873327421564b6d8799162e2c0c583839f07d508765d68b7d161e2cfc47e85591722121c59441ff8f7234020e7c7b91849050e3d38ad6816f4a24af4960e8107013c04181cf0316073c2d480b7039e06ec2be85ad039e050c27d81ff17121fac5b99641003a05ac5ae93f1169507fe3d581cf94da16a42d68b8f0afa2f345d98bf116f21f1c245967b163a05acb808b5082d30af467340838106062c0b441b98f562a7a0c5c7ab14cd060e3dc8afe82d329b4041c04f010616b40b48b8e82db0e440b641698b5a04d63d58b8882670e3ca5b8132810704d402785a9010602de3d58bc6810704d402780b70376013c1c8838f06c616b40a187ab16962c6404e85f302b605a42e3860b1776020c9f185d504ce3d541f389a482d313ec0b484d111322cbc41a9419083e2d7205bc0b7037505b6a5b86c9045e50d4ac7878d00e208544804133a45a04ca05bd22d0b5253ec05b81430f562f745a5922f1631050e3d58bac826b013c2d48bcd0afa182c09a813f97ea1ee45f84135899e115ca7d8bb309f62fc458e86b1013a1204437886d10ea20d444a882b0ade151c0ad942901fe2d4420f8b62826718b4a1440fb87f206e4b6940b7a7e2054a041d4d1286a573203ac15d16d1013e027860b01ca0e6c03a85a7010602dc2d3946501c21dd461e81ff2df21a749f8857b072e1c4c99382a301f61d8205bd6db016e20c2090c5f50796036a05bd465016e03860998142816f4e8461e868f0d3a15ec3899327060a1d84a5288cb2a5e52a49bb408380ea169c1cd860b01ca4e84a68857101060e2c8c980e1016d043622e85950a4502dea78857129a25194a398121131202dc3cc81cf087e0d3c8429019123604d205bc0b702da246c0c540e1a9e21dd461e879926a20c7ca3280e103fe10fc2d2834f135a42144b48121078e4062041c13f2db615641a1946528e64a0ca298143021a05b40c1853f043a0d4484787af010508761a7891b02cd04fe2ac83430eea30f43cc9465043a1a3c34f843f03fe0d3c0b3831f0f6a04fa18fc0f7064102de5bb8bf31762236c5b04075816e050c2da860b01ca30f434f868f26a21e6405b93a10eea13a427384910642118c03a813f2776594c4d2413f84da04fa05bc0b72615060e48d8bec821b0e645de40b78c1603949d087750f3230f405b817324aa4fc41cb85b509ce124403a82a2816f182c1cd80e526a230f434f879927421dd4b6d879b0b6a13a427384910642118c03a80b71c6e0c7c2f787b5078902de213810d016e0f242fa80db03060f2e290851f203501d62c9811f0e6e01d4337863487934eec5788a0d069e26b480c9085078f250c09ac5211775043638c94f3026a04343b481952a4d0f165ae8b2f03ba2f921cdc8fd01c90e663d78bba87175994016438984762e5218fc10b25064dec91f418782ba2dda001c003030d053e001814e858f000c16342fb8006575217ac00305e90a0600182808433000c10c40bf800602fa044c0030111032e00180ca85f3000caeb42f780060f82070c00301c10bb6001864285c3000c44e414b8006052a147c003051d0b16001885c8587000c24442538006094a034c00300d10ad6001876c8567000c20140c580060312158c00310990aae0018ce08553000c934429580065c4213ec0032541092e0018816846b000ca5f421d8006192a10bc003096d080e00195b48227000c08942018006571a0ffc0032b6507e6001852e83e7000ca6141e7800653020efc0032989074e0019492839f000c31f41bf8006533a0d8c00327fd02460018090834b000c354419d80061c820ccca7727ae2a1a0c5cb7316ba112c5dd41838f6a2eea0b6d2cb175d059646e940528060ed416486e12bd2239cb1497710ed10566097860e82a70b0c9d594b70c59054600187792e11050e48d8bee827f300c4d6413392365ce2094c15d094903963ed87ab01c900b6013802d08d2069208ac11d023e00ac08a4121821653c4099411580ee1022088cbbf0b8e2f2a080cb9117322c349178b3c81ff500ca0c8b3481e718d408f40f186562fb2072d28d17dd038e00182ec806f00dcba38b0081bb1c543b240bd8f6a2c0205bc3832c9d00561fe8014814f1e8423f409f817a5db2042c6270c4901ae31b863280bb1b940f340438d4e239201ac67f03bd005e09f82348027111c2a0400f889e0fc2006c5070791000e34c8c3d052a06ec34c8c3d052a000c348806a8007003c00194af0025000e009809b00061a6400785fd01ba005a001c691192600341fc89a100061a6461e83c70109004e99c87110eca5e34007c6990d22) (ReplayFast.packedGroup 6 0x7c0b78351262e017c026804700ca025427787a5079502564a491671455003e1a3842908860254030802102360464007411b9292242402f801f00c6163491c82b712520a9c0bf40958ee6110c484806100be008400f806300ca046c0c28949072a1b24007829b015a095c0018eff24aa0a9449683b90f56255a007c949030a018402f806300ca1e043d587bd12ae08f447e800f0129061648482a3030a1244ab0444380c2017c01080630886046c2148453286a0ada229d4351292242402f801f247224a415389a488872524484805f003e018cb26923912520adc153852b071e28aa21cc06100be018c03289570f562522200c40109be2902202c061009a012403285630a6d0d7e1c8835e876f181c02f841f080a1e14367800e83570edc0d5442994562522202c06100ca101220fc05f00ca324c96786cf09dd0aee35b82ba88031ef43d58a1e857f018402f806300ca255c3cf895284fb0ed420041ab83560afc13e44059b6e157a200c2c926390f1e24691ea8753013402391f3202212ac8fe436b809a011c8f684b120150cf619e91a8868f017c3dd41f3862a07cc9bd40e981d231da19ecff3095646ba0f0c51718b1016632980588293011c02680c10e0e13d2079c1490b4e07840798c3d067a1e64366815b073e2ddc47e935127420d1c15e8be917422e345f7859916650d1e3b88ca318fe320c6538c4706d6184c22a873e81e72efc0a4839703c20d1c5bb93a111fa0ea40798b4e87530134016842881e70af43b8857d17622fa45d087330c2610541d48741210219440798bf2868f056c5788405274205241cb85a703c223f43cc9351073e0f1c1a389b119ae334c02784d30bfe420a1a3c771068e320c6518c4718fe0dac22a82290d6210021a3c57d057a0d1c423841f14722bcc027819702d1107e15e8771083e34b4681859918ad107e39996c4878f33ac6538dd1078e35ba202d3a103c200043cc935119d6329c6e88d6f073e0f1e633861308c105261be815b274223f4b0096ef085207845bb83c7187a1e6434e839f0ae60dac27b88470292281c6c880010c0e180c99388610bd105263b893a1029200046538dd11ade0af43999670878f2ddc1be93a111fa5804b77842903c2117c0a48001194e37443098747187a1e6434e86e9073e15cc6338d6f09ee10120a4c1490c0d0df69788576829305241cb810c86d70d1ca0f969b078d07860f0836b0b4a2a421b5c36b06fa169453e426384c6525c3b043c7a5be237462342bb89f6115c9c740ff963a04fc07f8be3078e072a07fc6c10e762c745a88a6d17e2072c9c58785245a2e3c2d48bb3016e0e545e6873309f61dbc22b843917d6184c24b80ff16c6107c15d870088731cec9c586c10082198c33093a32dda4cd21e3cb5114da1ee45fa92cf171e48bc5d943578f5a5b2217bd57f05ee14ca188d3c10f090b0e188853284031cd43cc82c3067a0d5c100430b801a0862094c58f025108f65e9894b047a2c4c1e394fb06150f1e5e981cb16da5be41e38bb711ba2cb45d48771047a2c4c5e984f90f6a2f5cb808b4527420af446b87332eb62f421e3c8dd165a2f4cb7d8bd5175210e45a283c7124910e611e8b130e665164192830b0d9201aa185c43917ad08f65e9830b047a1eacb7c8bd8847b2f4c221823d1295110e0e58bd2847b0c2c5e9823d124e0f1c61e8395085b1a3c1d8430b97a6072c185855916590c2e21c8bd70f320ed45ac830b27422f42185cbd30da608941538a61085a0c2c5c196d9168910e63da8bd2886b042c9dc41f983f20c8a20bc76524024862201c4431fb900661be801887ff17247eb43f1974600545f143eb8a9e0f2219bc3c3066d0fa6961857487c3153c00043db809e181a17cd32305f10f561c8884502d90f2e46f80e48793012499842018e3e1c543ba8c3d0f325be4347820100d50f1e19793f1187a0004347806a82a753ec28d93f5071e1b044ff85a902a50f16027860c8753184c3a3841711c10e9e015855c808b01141d383cd07a2445a1d3c04522350e8e18f8bf0874354dc1f1857e87370f9429640f181e22d721ccc1bb1a49075e0eb802501610e2623387a10f6a31a21b2d26f09c257921a7cb35054a2fc21a5c8a92b564d52193c5c716810c865dd8bc70b8a2e7218fcbbb0b8e2f1a065d413019508ee8c48389231208ec2e38b92860b493499242dd9222179c289421d8f562a0a01ac73307520aec27d803511fd06ce3b986c1036506e60dc8aa283b7076c487852881f70a9443b40838376123a027c04f0106087404ac5a9012a297c04a85a90b5a2e0404a85a90afa2f1c5b58ba70d620da4b7c88fd11ba2e5459586d108aa134c15283a310da233c23d877d0df20fe4b9e8bc4812b16b404a8a57012a299c52a86b12df223f446e8a59149e1b4426982a501f629441b287b9074629a4467873509961d8207dd3f1039102562d6857d012a2d945be815d01f62cec0b596b111fa2dea07dcb892e022c2c11389f106d223f49f88b7b16aa0e8402940958afa025427d80fb02ba5a54b3d801d1136227c0b5882710064afc9da82672e022c7c46e8b3684cf2c1c46e8b0281f715f404a84fb16e6099c584970116720decb7c88fd11ba2d9c59186d109a60a9407d87b916e903ee39986b10e6a1d843b28651064a1be446888a7110220d491e886b05ba)) (q (ReplayFast.packedGroup 6 0x11b422284cf15621ee455780bd0f562aca05ec10307c2003a033c0fd00cd0286576801915b501762ff804e80332fc43da8bf702be04fc9678007014202f40448ced1b722bec117839103360deca1993e6800f04fc00c800701921cd43b98c05055e0aa40d18c412079001e09f815f259e2c7400c80bd176615943bd805d070a0abc602839d000e5a5a02eca4f15f62c0413c81992b9e08da00cc13f02be006402e8735259e1b1c15a85650ee60ba462081a30552413a02ec5650f8e0284676815f00321b1c3b980bd1766187c12380891832017466c845b0dd6069411181bd06f215e441288a7106a0d149fc945b19610176050815f176602f400c8ced0112306402e889b2cd22a4a02ed2f5068a10cc9fc8b7119de1944a43805d139900660508b79017a2ecc0a88bf70d6a006401b815b2832162435a938711e6509c5b140199746116400c415197ee054405e8bb309f6187c123815f0ede16240d693d7075623d4479865125ea070c1a293d51999070e5b18beb05b24fec5e041ad8b120ad43558779046a13ec30f82470ede30fc60881ad11e60b649ea8c2d18764f7c3d98c36835b4e1c0cc415182a2057a05ecca902be1ef464d81ad259e124a050cbb302be02f42c5815d16a22fc415e836f0652028458e88ed0f6202245fb40bd82be2bec1a580bc835b1ed465740a1912a13c434580a082bf2ecc040cb8f0b0e0ff427d8b510aca020443587c72d0e21fa040c081171e161c22b84fb16a208bc1fe86b7031621ac2a6888317ee0e443649340814313ec2c596c681030cfc5a887310c3e18443b783bd03c613ec15f89cf1396307466a86b9037a0af41b682270652070c99991cb049e082404080a10fba0b6c2ec881b106e20cc0af92f509e21f5c31494d907f61f040d6830704ea0eb20e1c36d057a06f439881c310490eb631d81e4810302042ec42bf8c3e0ef40f18b51075a0afc10643ad877a2d4430f81e3075a29da1decb510e620ef45618aa314ee06f4106868d116e056c415883b06f257d4a2d8a4f28322a2a1decb51171e2ecc1d6d22f16390cfe5c7833f17650eae1d693d6867f48f415fc8b5110a1bd215dc5870c0e182429d84cf0575064e36e8193075509f69a184fd174903ee5d6803980720e44364878b00720e440b685ad04fa2ea201cc133077a00e419280fb2db616aa07dc16527e61bfc04d800080730ef419f8039057e1ee46b14039877a1cec360938507b600e45d4938b078a02dca01833b0ab20abc07d906087b70ef415fc165057d0ef63d58bb2867f1eac5d987bd175204cc0b285590c3e1ee46128c551912210c9d08c9482cb4b3c47e810306160f84027816527e6503c19f83bc856b116c15a43c996962f7482a8b18878f1c94393872319090f16a1b8d69009d0ef623e952f09de055430643b78b02161c5d443a98f560eda1c5c36f26dd0a861d28b74811311b43d5808906960ea4b7082a105d20e2c0d1898702e61f1c86f42a187524b3c43382a087731ee45a643a981120ea41dbc7b917e90ea696781a30e6a31049a5834305d205cc1de90de8697060c967808e81130d1c044801e81570f04a0440a9a1224abc821408981124b3c0dd40898d921dcc32e845b0156211404486e3015202b41c884e10b5a4b3c1a587c702e619ec9c2866a86971a149b4920b06950e2ea7d847081871bac061436b82aa493cb1080e72ad24e9a1a3c7ab171d0bb602593ea80371c54b3c801a834f4efc0d391c884fb16bcaca41ff99fe07fc3d58d0483ff33fc0ff827d19fe00041768d0302061ef40d58ba884fb09f45d48cff05da340c0ff830b987a1a3c2a78103009e324a176c7b519fd09f63de8cfe83a712746aa81d304f90afe3de8ba884fb1ed46ac41d383a6355c3dc8d5483a7355408181d304fa2ea20e9c7bd1aa9024634f869701d60242080c18b02022dea0c5c2b1031629b2024c04903a50ac653389b912ea1ee4534828b820609f61f081aa801f003c1e2424b801e0c2a0d5c00f07b50616007838a809f003c027402d801e00b20bbc00f10c105260078478828f003c1764121801e0ac208dc00f10610036007800c8183003c1254095801e2a8203dc00f10190196007880480c7003c1fa4061801e1fca02fc00f0fd9013600787e88097003c3f34049801e1f7a017c00f005d011e007807a804306d421e401f8f7a08f2007c047009a003c26289370872007c007806100be008411e894900024e22010c439003e01242df894900020082024c01f12750086007804d008e012426a83c70805007e02680490a6e0184031805f00ca00844ab8949003e153c0a340219292007c007806100be0134023806300ca193c1f58907018225144a689370cb21b6c1d483df06d5007e04a8909080a1b6c215806100be012c010801f00c601944a4823d1272165c41e8171127a13ec200864f035609f44a2892d1266184c3a481dd0bde5e14a7d964d12a60a2c49740958042007c484883d02ee10ac11e893d126a05743fb800f8236003c04a8121076e17ec1e44121801e18041e4400f812a018402f806300ca003c4a489570236048420f81468243046c49d809512120134010801f009217fcabb85fb0b5205c436d812082370184031805f00ca003c4ab89490f5208f204ac00f057e2522007c79900be019400784f302921002007c00f0042) (ReplayFast.packedGroup 6 0xd9c208821b2b3501ce08a85a108da04149c2817b021257340598249016226ec039802708e6102c8224109820a06341ca829b0ee64e0c08e8c090a5a0b44084832d033a1cd4612417b8b1e16840bbc1a303a61a1c613817b0f5657f4649411588da04149c28177013a2c5408a96311ad2104498d8c2303021eac0818c268303073c611417b984a1e9c6134115822a0414578904c822b05dc04c846d020a0a6c08a8177013a4e1458a96ff161d05de236810502f605dc7c695cd0fb21bdc8a94177a70a50c4b1181a302c658c47d186f30dee3f247e086750c0205dc9f9417b88da04149c2817b163217045ee417b82f650c40b181d91f2505ee7c681d7221904163e6838f02a62dcc082818b02f60e940d4815d0f1e15940a987cd071e5d0c2c6938502e6061c0dd818119fe162c87c41a982f60e943c7818b020a05742b281530f9a0e3cba1858d270a306c2c7817321f206040dd418782ba02742c783731efa02cc07683e721b90416082817b82a61ce43c2879517e104160a997431712054c39c87850d2a04149208bc6820b0e943c7815303161f341c797430b1a0b4c9c28105191e2c54b00840f184616841fe81bb03024762082c153270a2f743088227031602743e683a502a61ce43c286ab0d1e0d8cba1858d270a2eec20d8bad173a16841fe810503523eea0a9c7ab0e721e142c681530f2a2c720a9c7390f0a054c3dc818682a70a9c0bd818b0e721e143e68363071e16349c287730f2a06040a98b79044e59544108b6309e24c220c3c79517e905ee0bd9743068d04ee3d5813a83031dcc1df83c105820cbc24193f1018a4dfc0df82b92cf219ba0bdc73906b505e618782c72b89054e9f880c5063504f617981e081e71a1c07940a7814e35d201dd701007504e62848950824f5a7c1f441258ef216f2091c3c7050d01762fd805c82170b34014810b063903ae07781b681b300645f140c78ae2504a01ec683210d0016002803d03ce0f3c3bc87750eee019e3e387a1024500f60028e8303cd00160338a370009005e37b8254800b0014033818d002e0b9c87883e521b9005e0338005286e441486e91010bbe181c11e400580ce04e40c6850b027206bc00281b50479001609c852d007a182409c8181051205fc10380d900ce55fc0a9813d01fa03ac9a380c704e60a440138187060604941c3800502f60b8c8c9851d0c72049c40e81e4800b005cad880052d59049603380eb018e008cacf403d827214b403381792afe054c09e80fd0ba2129c01e851d05aa04943fa884f0b9e072425d9585037507260628604807b019c09c852d039255fc0a9813d0d56182403381392afe077cb4f84a702a603f42e884cf097613840bd82d50a4a2dfc5e08bb5024a2eec2b487f10fea219444981fb08f621bc44087a3088200f45d241df894e04e40a980fd0ba21e3c30482d5097605ec2929447024905ee8a6817b1f7d072609c852d039204e40c082890701072609c8179030206bc048860c835f04e40bc80c500cd024625e828f0122085a0d6c7eb178d0666584815d162106060c080671f7205ec51b913e830f1b6488941818272019c0c683cd0a1614b20a9cf7102f642e20a8c09b0ec905263bb81de827328dc0334123830e2f2a033c6ef0536039c0cf8157215a068c2e8924f0b0a04e48198149203e03f40918521024a019c3fa90a71126152c2188437213e426417195e506ca105c2e1938b274218aa033c29b033e055c856843b0346174492785850656019a091c29b01ce067c09c8dab2066407c07e812320663da40c090870536039c0a890911b56407c724924f0b0a067c0ab90ad0ea6068c2e881630fea224c220909f02960ab4129828882a30a6c0a88155079a16120a8d4bb0535052e1f1906c8293039c6d5413f829e595a066c6fd0b6501c60a58071249d03260a4947f05ae08d4a8e4013835e084c0f8871f03aa542c223801307e6108c281804b04e102f622884e3008d01a648c82b680b308f40cd818a806f0d5cbc14007800e00dc00389fb08da001c03485b726a2293c61e868f019217fc1f080bd02a215f406693a10eea11543da8af3054a04fc02c8aea827f1cdc318876503be013483540cd8f6a2b02034c7b50f72001c2368afd00d20f8405ac6030c0e023ea328a9880d32634003c1c90e6a001c3c2800702a202f4236857d027e033404785a924da1cd43b984550da21ac43d58ac315b612bc44d887110f222c49a9877d096a12cc1fc8aed016a104c9ae95070082194457a86f9082a0f8c1e883e7159e47147ff91552b0a0554034408f827e023a00ac1030191001e3478c3d002a054405e808f0afa1b242d48199035a1dbc36086c90da21ac43d58aed1586001c2428227044a2a4c0a98a4e819b13ac4e9805c802b1cd42368015019a56dc07a84ef08a21d82066c9b9002a11b43ca87350f121b0436481e30136155406681cd2cfe06b40a887ab054e2bb4561872f07fa0aec8d18fed033212c4b0084212335078e30389b88387194c13d40159372005408183e10c1906b63d58a76802b1b2436089b90c1211b4a1886030e6a1e240a8846d01361554b6a837107b21eac9ab960115da2b0c6af8421002906663d58ada82a31ed455887b9155e1cd43d58ab306b61ee455787b515621eac559813f82061ef453080c987c2013a05ec7b509a6))) (q (q (ReplayFast.packedGroup 6 0x301403640838c06026c3ae80ac80e7027cb108163068202fc0cf80e701ea068c08b80a306aa0d4c1a880730f320392039c1a30f3258c40cb873529f6086496785a90496030414a85050106324c9c2807311ce487c0ed8b7f15de07ac045906e814705cc0638396813f02fcb108163068258c404a819f01ea038c04f81730146045c3df815b0346065c06380ed014e23c40bc841d0ae2180a076c96906d630f41e040a7864a074405388dd01c9031e2d48418814f174c1cf83c101e6029c6058c151846168c0b440a78482059c1ba92bf11f250846438c53053e068204fc0bf2c42058c1a09631012a067c07380f501c6045c0d18d8f076a027c32880b3014e03945978b4b163248b44218bdc814f03941d8922d259e1a3c34a84c9014e0dfc1bd87ab181d029e84480a7128617ac08040a79fd61bdc7fb409f81ea045c47880e701ea038c1ac83b51b1e0d0c1898071022e068cb1880c7013e283413f8389014e153c3ae827702ce02b2053c389014e1d8439b80ed0b4e3fe42d18c0320c503b6944840d2972592c13b85c30475027e1da8d8f0686039c0d180c7013e02cc13f409f814e0e2404f85a11ff216d40b38276818f08644ff93e3018d038e3cc80e30e6a0392071c1a30f32038c3b0975f13fe0392071c41d0c061d6c3cc80e3079605ca071c7bf022653ac0d8857128d102fe0b18338802f418c83f8017210502ce059812501c9022e2e5808a816b059c1d140b392d230f2057c2e901b502b60b994130361025e0888bf6811f057c68c4081979a02045f1408b97660fc45c74083acd61024224860280ef12bc13e407587a2149a02fc02300520562022c045043a2a1a022ca830772017c54188fd000e29fc167804480bf2a0c47e800714fe26e42d680458f6a2a1200dc00b020a4e143b988670036011414d80e3018a047c08e852d00ee19b4a0a802b081a05fc68d89f322c24524286915c808b006c082886704921b1c3c58045004e02b491c83a11dfd011600d810510ce09243b986c70f0a1c549c2804506c2017c34e808b1dfe023c04180750cd61b84334408fa8321b9419d866b0afe346c03a408b817e0aba041cd1b0afe0ceca0c94030cd101d6859892120a1017e433877305021822022c6c7270a1dcc34f86a70502126cb1d80b480371b1c3c58867020a0d4400d88d90b0654dc022401b820a2bc443381050d8e1b143c5400b800607fcb708105000607fc363878b01f60e54082800303fe0b3c0e980fb00ea05cc363878b270a002cb2b8d6902ee58c40b1858504ba1f8c87090ef0cea1aec879400b820a03ec0e9807502e6000c0ff82cf0ee6006c02f800b01c62242005c0fb03a601d40b987730536079c7ef83e307a2434c86b833b06260c5417f90cf216a5c9c005405f820a000c0ff82cf03a603ec03a86c70f160d8c9c2812300bd006e082800303fe0b3c0e980fb00ea1b1c3c58363270a048c02f8105000607fc16781d301f601d40b986c70f0a1e2c3b990d104ba0a6c91380e3023e0474869941b0052006c2d5405f87a60f9459f8b69057a4f441c5400388da020c364878b0722045402f808f00065c5407680af01161abc0e9858f00ea40ca001c0b301061b246498003021210f42cd809722bd04263048003811e020c364878b00be095c059839108da1dcc13480030d3a1abc0e9858f00ea4372047c11501661684047904c816b1834010408f8b42020c364878b00be097408a8c9308da04149c296312cae1f8c208814b20e9017e04186c919261e1438980b30f160e4409c817308da4e14b32840f00be11b40d1802106ce15cc22795bb08ca13b202fc10501061b243c583910272028c0b9811519261e149c2868700be023c4d386b304560424135408f816611b404186c9270a1e2c1c881392cca103c05a836680bf020c36487850e261e2c1c8813902e64d2423680a302c658c4ac8808f0c0615cc02f896082734e1408280830d92324c08a829b2cae16142369631082204e498d8177967e0cb45d7413997be0cb45a3411581061b2464981050ee635a40628607004102ce23681050ee6065c05980e315e2047c08e806f004602bc1cd40b38166020c36481971926045412d85f70c1210f208ac0b3050a065c04186c9192611b408a80f7016a276c01040b581061b243c5846d072205cc3c287132692073405a4115832e0f9c4d341098c7a551c0f78d1b0ac102ce04186c9192602cc0cd843c8167020c364878b04ba065c236810904d202ca084c1970c1102ce1f38efe810711b4082807301060f9c3ec408380e6065c041846d020a4e141f2856129fa02cc08481152cfe5b540fe860d047904561869319162904265878b3f2bbe2eaa059c5a103122c3c59f8bab037a3d5a041c08300e6065c08293830735020e0828af080e704542d0859b00e602cc5d48607022a16842cd858f1752074c34381090e6a020a084c1150b42166c2c78073013a02cc5d481d3020a1e241ca94370d0e042409c8f8f0f222eca084c46d0b1e16840e9884126ad03fe3d580fe816702742c785a103a64d5c2d081a30b1e074c34380b3020a1934b18938508da1044a18962302123ed47ce847307c63edc6788fa882130f441e683d719e23e62059c9ff010501ce08a858f0b4205dc039810515e211b40398841020a4e144a88395027214541e685610a1e) (ReplayFast.packedGroup 6 0x4c4417d406d8f5a1f1a033c33d041e14d2032cb7311b62eb2002d36d000900e6b1881630ce500763dc80671226246c34380650da22f2422c93a1056201b42d68baf171613ec038803916ea2d340949695003a5c041334071a7422f9c3438bc90ede0f542ac8b1b092e2cc2036c153270a015c33589472c2a2eba032c06500cf1eac5fa406591fa2e7a031c3d50265016e85990af0a1a426a02bd437078a35a43034043a45e2ee2020c7130e764d24050403f96f22f3458e848b176500f60a68a608073162c2b2867916ea00be0b59644804b18dc2a7938500ba4fbc007801182aa004200bc199054e06b2009c0112c4258c40b1819f012a039c07a8013002e047c01280392ebe00f401786230ce600fc1d481bb020d00fe0f6823f00b500666d380191b9100f601d922d03b2097c47883c8807303d4b1884a1270a000c12f88f1073100be00980172c42004408f802f037658b2018d3bb02e64ac405b402fa0c206ec1a74025802618ac00bc025023e005a012c0132c42067c07a963102c64e843398011023e188a00bc1632c62067c07a962100264e84339809503460044baf88f117da005c34384a1000607fc63e8d0d065a584a00bd631033e03d4b10801302c64e8433980952ebe23c45f681a30022157c3cc93512dde30f40698025097e005c1cb843f089a0c642c2401780860cd2009c19f2c62058c04a81a30022588400b8103023e00b4baf8c3d0f32034c009843f00860102009c37d002500969d0879703ea009401496db02de00f2016c7650ed21cdc9d09748802f047c01c802f033e03d407380cf2c62058c04a80112c4200b400b93f30085005e06e8017007e00c4839820720c500fe30a8145237100c60d180dd002e189c018876900ae00fc21d8431239a494406a4017886a4eac1df8016807f1d342e8803f02c24224290901880af46341f191b8808709fc05985a4805b068c0cf80f50072180c0088039264e1da4b10963102c6067c04a802f005a4fcc3b28737066e0e5c1ce822f01ce0a0c21f9749249a14c4180896100ad00b601c8011005a010c9f98011007200bc0cf80f501ce58c40b180952c420e5c1a18063012e1ed405a4063872e0e74117876901ba05449949219082e1cdc21a812d0b6a52e4921835c8087068c01685a900862fdc1cb83430f6a059a021c397068613fa016c02d0073067c07a80e72c62058c04a9621023e00e2020d07307c6418a01cc0e50346153cbaf9631259e08449c289ff0832324c00194fb0d1e1a5c90f8b7f15de00e44d5835108420a6404581db20dd00e603186ee805f067c07a80e703460044b1080e50ee61cd49678637029e1d94162975f13fe10640019423076653ec0ed835100c641ba016c19f01ea180c0d140138b0a12fc0a54011ac4258c40d18163033e0d0405f8095008200b4baf93830026004441480e4802758c446e8799280630f447e8103274201c4347869f072e1694992842704da418c086813c8023068cbaf80f501ce033cb18802f0cae00e4008806d0026019c3b98735259e4f8c02182e100ca41943c88073a4c62de2033c3970b4a019c8714013819e039c07a80110346004c2d683970b4a019c81440138b6a5d7c07380f5005e01b406780110072195c0d196310ee61cd49f1804305c20194009406d8e3e0b0a009c7350ee6067400981f901be13141a78b270b922caa009d3e30e6a1dcc18b9585025a543400996d280cb1cd414981ed2c220c5c992974905da2552021c73501ce58c403883130782010c3c3839501860c12021c68f0465004601c802f0a3a068cbaf82ff0ba21de4a0c82c901ca1cd496794fb27c60194170836100e21a047e7906b09ba4094256919f01ae1f9400887ef01fa04aa01cc1a320de42a437b8043283203942be92cf29f6086407d82dd03b613dc9a1889911023dac23a809d10d6302a017c1a32ebe00bc83790a90dee00e4021c1ad206900e637b877928320b240728735259e53ec3b082e101f60b740ed81b301722f72017c1a32c620e8c11d88f1098a1d6c017877905924cfc33086452c960e8c3d587b5012e020401c402f874623c43ad823b243e15f40cb802f0f0e0d8c1ca822100861bac3d58b510f8e2de4931816880871d6c3b982c503464b3c2629631099210941b580430cc219241e095af064500be3da8096805b01040cf80f501ce58c40b18095017e0d04b10802d027e49942ea81490ee61de434d86a50eea02942d284c904763c3a016c1a32c621bbc031803d06860b241ae831300da01ec08d802d0aee15d40938167073a1a742358507005e08b412888f080db068c3778063007a500c3778603083a153c47883a280c7040c4ff88291926180c90f809b047500f61cb85a5007901060b18341013e01cc036819f01ea58c404a962100c60102036c09b0eba032a031d2890346028c1a983550f7e58c43018409081a16b424a8737032a0e7413585490ec1010603995e9013e068c0b1834101460d441aa81172c42067c07a80bf01ce58c404a819701065d7c03185ad09b652e41ce81470d960c04085804103a9018e2be83510f3257a41aa83630f7e056c2da873502da086407d89550f061d8403181a52e921b8c37286470c8a01b4053818f0ffa2254b228c4f07da0402053cbff189631149178c5c80db029c05682dd00d902b61ff8100814f)) (q (ReplayFast.packedGroup 6 0x643b98037078208d4174803d807e437a01bc039007a012402280270006068c36480190ee611c439a83b100d6067404d8333066217a401b8235017a005405586410b7100de00181a300320ba403a80368093011401380030346006402440578e6a067201ec039008a009c00181a3003200f4024c3bf0b3e08f403690d6808b08bc1af403d80725c0400181a3023a1b2400c8773011250d401e808d05ea0f0402486a72c0603ac12c82a30dfe003a01ed435004e000c0d180190ee600f411a8043802a02ac01fc7c70f5a16e201ec037040a2fc201cc6c9003205ccaf4946902e20e44043823104de08543c640378032000c0d182e900b2450201ac8c900f100ce16f80dc806313ac175803d22a9006600c8003005e001ca7a820100625c04082857d0316016411e80930f7a2e7458c8bbb17122eb491185bf0a7a21c42fc4031805e001c00194f50032024c27581030e6a1dcc02c8593209100be001823d0f5a000c0e58bf0804f000c02c4025800608f200cc8fd00322fc400187ad0479006e3d68c00803323f400181ca802b03e4039400d801a0a845fa4013820600462f09120801f00dc530400d80065d32005c003034e44ba003c0032b2a10f2001c18b0006001c343800b178d000e001800b803a0a2c0034003801a001c00592cf020623f418593d3000615f40278d4b274214ec2b5889911122f945d68bbb053a2e72001c00b259e000a005c0110016004400780070d0e15f407d81ff19b60094611970100690046007800300ba2fb4392858b09f60034003868700225c0409981730fd643f42b688991102004c01985191efe11d45c44013800e1a1c0b993a10026036c86f941d21ee277c1f390e8802717f4b118039220641bc35d910880232fb400780031696001c9d087250b1613ec006876f0d0e0b4c1e2801102b61fac2ac940317ca2cbc1fb8b5c8023392c27d876f0ada40d444c81730ace5b6c5ae400380062e22007c00d000e1a1c2d6800b0b16003c0088173220900462d6800b2e82001c343801a801f16b40059741000e1a1c007400d800e1a1c00692cf2e8221142d6805700161e642c593bb003a40cc007c01b0fd500360078105002a003400c80070d0e004447e830b064100465f68b7300ca2e24b4a8b5d11ba2cba007c00d0032162c0038687006a003400e800f0831003600393a10d0e0f542ac8133055e015c006805d00221b04916873b00621444058801302ca29c401c88f08027001c34383d500221cec09986c10a2202c402b8559055e009c7ad809516310046003868707aa15640998057001a0abcb6d80190b1613ec0098b5d193a2d2c0138011009e14ec0684027800e1a1c1ea85590d01004e003868702ca0072008c0070022004c2fe8103282a00745f680f10cb5003615793850006076c3ec89a72c62058c208800c803300645d64025800e537c09440198016005600e800f802a001e0128027001e001c2b28018801f062c9678027000e0094007808f259e04d2007c027004a001c2b2800300ba00fc06c800f0f560e8a007c007259e009c0128735000600bc02e803f0b1e003c29d80d90086159402283d50f5600d2022cb1526ce2c3a021c565008a0c9c2e38043241901162c7807711364bd43d58b4b17ba08345d6403f80f621ca013d7412e02001c2b28063004e062c01f8b1d171e09345f8403f99da00fc66a40278316001c2b2810500c601742be97412e02009c1b483a502ba05d410581bb0f5621cc5c484b91631009e3d58b72800f001c5e387ab1799006e013801a8033007411c80188083050c56d4007800e5b840c585a9000604d2006c10500160044009815727e619d402d40078b52001c00196e1171d001e2d48afb000e2a8c1678182800f2bec0128aed0c2216a408280450e62001c909846526922b0c02088df159e5b7c27b836301761b2453b82a7041a20e44568689044a53dc527800d151500960c580250d824fd4b8093850b5216b4041808b007e2e3a045cbf101074e1401297010316020c3d586c127ea16a42d68173035a022c2fe943103764fc41df82551ef6025604e8b8881174e1402e802503161eac36093f50b52022c0b9809510e606ea04ac1ad07460f9c86f408ba70a00940c587ab245a1b049fa85a90b5a06ec0b981ad00ba477c439808b074643a44ef80da8117046417783a681070094b808b1d004a5c043d58b1880f7004431b402f8bfa00443b24025804a4e142d485ad0afa48b403d839103160d1c0418b7917662f345a887c7005d020e3d580248103071c176407b81fe009601293850b5216b42be818b006b06b45d68b8916e62d2c0178bc6804b2fc45a58239031648b41c893850b5203ec2d6857d0e761b040188025063e2c645dd8b89178e1d140c9803528762cba006c00d038a15ca013c01302ae35a400881632c62020403d83d5270a19d402d840d004e4a24af58585003a06ec07896db0031016e83a805b003a33ca040c07b020a1cd43bc82a900064b3c040858b1a1a05943d596188103041400194fb270a4b3c5858b3b17122e14153881f25c241b203dc07b087a165c0cd97530346413408e9383286e44bc8ac831900be0d3203dc1050e6a0ebc3bc81a300f615644ff831100060b3c15482af03b64eec3ec89a480f701640d187350ef2164c82684a9059e04ea038c1f305f2) (q (ReplayFast.packedGroup 6 0x2002c7b5175a001c3db823d000e00143d0800917e100160c5800f000200140068bbb000e2d7422588fd001613e4395873d16e6156459788fd1776001c011876b0c720bc420a83f703ba22ec5a580210f8a1ce45e386bd04c6059c012838d23a100160008799073e2eec0c580070046003c39596db11fa23745b9800b165e0ddc1148b8900a62f1c61e81850b4e540c99793a1085e00140ad87130a0e2f94074834900a21d1c20a84e709d222ec0068a0b252e01843b280550ca20702004c0090019003e00385a30315000e003801d0006007a005c0170f6a2e72001c009187a1b343479351274223f400c801b002e004400383e1000606ac0138015002600a400586530d5a3eac45d928511562344446923d0df20fe400784cf241d00a69d088fd10fa1cdc33394970eca04c40268066804f001c1f081ab11fa005c00480192742004420a85c5004e002c43e87370cce525c3b2804d2351009e2e284590e8e3eac24c81c2804b1ed458c40238706062a004c7990a9e0022010d2eb2549000e001942f009d002600481aa80030004072401b8002594a00cc001177d005e0008ba0802b00045e5401380022ec2008c00117d1003e0008b8c801700045f0400980124e8447e9351001e0eec00693f12c62058c005932505fa00b2007c009274223f4b6d963100164c9403792492771003600080e0801758c46d59324801300242a79739000d00262a7801c800f00045f74003a68e50bc30640018002003c0034001800e5b6400181a3003205cc00080070e72006400180cd02090006012800b0002000c157800926a211c2004c0110002000c005800d0cda01fc0048007031600042f8803301ee01a2008c00b002200040a040118016000c238800705ce0034001877305661da4064828c80170044005801900061ef401385b921a1004600580070e72062c00080190006004c0089119268a066c6898c3319c60dcc6cc40118016062c00c80030022338c6cc815d00b24342008c007020a002c0c58001033600544d2859d00210056aca80070ee60b9c06293f28027062c000941c8017002c003818b00020064082859d00261bdc1f3801721b1004e04c8007020a15f40c5800100320f741f383d1002e064400987fd09e24ecc5b9400b80060164000818b0032005c0038f730016005412190cd05de0b9420340158006007c009c0011631002e000818b0032005c1ee90d4800f001c00d80130006062c0d180010016005415183950ab2008400d80130006062c0d180010d022692005c00300321bfc00580158e6a1dcc2c9400b8316000400183950042006c00981a30032002c14d89a50f06005415a85b0802b000400180148043008400082af26a2008a010c0210002000c33682af0036004c0c581a30ee6506410186648047008439a8001000619b400d80130316068c00c877326e60aac0118245023e036a011c01b0026000c0c581a30baa021415140218002000c15792ad08e2000c0c5801b0026068c00088dd0ab20e5418c817c803700bc00380190f3230f49dd842c802b006c60240098e6a0004b1e80ef2c3e1b1c9a288af0ed201ac0044013804a001c0138001002a4d4461e82af0d1e324c2ce8681002500563d68f1c801f000c00c85b10209003600095a680130004001803480031b2400383b1000200641c881728003000c0d18001000e002400c800329f60914013803c8003006400397010316000c00488fd29f605cc0138419020616c40068001035a0c8486f400d800e5c0400194fb0832040c0068491051a08f2006c0070e6a0064b80818b000653ec0b987730b26040c06d85f50bba08f2004c18b00121c5400c800d281a05ca006c0090e2a5004b8080090e2a1c7c01080270006068c3648391001a08f400a800f11fa000c3b99595013601aca078137043e0c240648451008e56e42dd401580125c0401387150e3e008400686c90f0a0e4400788fd000608f40d186930fed003e001823d00321ef40d6400d8e2a1b243c283910006068c00c800d04ba003c174869321be44948aa86f70359003e00683cf0006068c00c800f2e62010a006c0030346002c00783930b3e003400a40218ee60bda007c3c1077e00369f582cb059a012a005c019000602ba004c00b001a000cb8081a3047a23f49a88009021e003c14694910d26522c01d400f80064f3c6d895bb03ed0026001818b2e020034005879911fa17540d1823d00320e449dd800f2e8a00240d687f6801f00842f286930519003600181a3001608f42d794fb0136503c47e87350ee65be43cc93a1051a01c422893248017000c0188503001a002c007400d8ee6015a005d701000600c42818023005200ac00c87730016017c09781210baa14e49e78db12b76214403e959110f605cc94393bb1b1e506a005c003087a009c0d180190ee60cec01b9131001a0ba4b8c8391275e03ec2a183c30b2e002c11a85b0806f000c317843c801b0cec1df800d225500c6b80811d0d9200640018039008a00dc2d880311926000c00c85b1004e068c006913f015200fa018c03700720114b808027023a0efc01883c0807f295c1db8040806308ac00180190b62068c36487730f1600c49f586eb01020bb41f7960303d2098412c8297053602441328371037100c600181a300320ba401840378072011401380030346) (ReplayFast.packedGroup 0 0x50006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30532 : (runProg 6 (evenMask 217) (s30532,get4 s30532 0) p30532).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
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
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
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
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h10 h15 h32 h64 h78 h79 h96 h106 h111 h120 h123
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30532 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3456,Z7009,(R u1 Z4 1)⟩,⟨(R u4 Z980 4),(R Z4605 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1735,Z5066,Z1735,Z1735⟩,⟨Z2498,Z6014,Z2498,Z2498⟩⟩,⟨⟨(R u1 Z180 1),Z3710,(R Z7130 u10 10),(R u1 Z180 1)⟩,⟨Z1157,(R Z4792 u78 78),Z1157,Z1157⟩,⟨Z1948,Z5362,Z1948,Z1948⟩,⟨(R u53 Z2728 53),Z6278,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z402 1),Z3884,Z7388,(R u1 Z402 1)⟩,⟨Z1347,(R Z4903 u78 78),Z1347,Z1347⟩,⟨(R u121 Z2123 121),(R Z5669 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2919 57),(R Z6522 u111 111),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z660,Z4242,Z7638,Z660⟩,⟨(R u32 Z1515 32),(R (R Z4994 u15 15) u79 79),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2350,Z5802,Z2350,Z2350⟩,⟨Z3203,Z6777,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3527,(R Z7053 u10 10),(R u65 Z25 65)⟩,⟨Z1018,Z4674,Z1018,Z1018⟩,⟨Z1813,(R Z5150 u106 106),Z1813,Z1813⟩,⟨Z2576,(R Z6090 u111 111),Z2576,Z2576⟩⟩,⟨⟨Z250,Z3753,(R (R Z7155 u10 10) u111 111),Z250⟩,⟨Z1186,(R Z4847 u78 78),Z1186,Z1186⟩,⟨Z1974,Z5407,Z1974,Z1974⟩,⟨(R u117 Z2747 117),Z6334,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z493,(R Z4037 u78 78),Z7428,Z493⟩,⟨(R Z1392 u123 123),(R (R Z4922 u15 15) u79 79),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2196,(R Z5702 u120 120),Z2196,Z2196⟩,⟨(R (R u121 Z2945 121) u123 123),Z6594,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4366,Z7663,(R (R Z806 u78 78) u79 79)⟩,⟨(R u32 Z1554 32),(R (R Z5010 u15 15) u79 79),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2366,Z5825,Z2366,Z2366⟩,⟨(R u64 (R u32 Z3268 32) 64),Z6823,(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3577,(R Z7072 u10 10),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1087,(R Z4720 u120 120),Z1087,Z1087⟩,⟨(R u68 Z1848 68),Z5191,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2635,(R Z6142 u10 10),Z2635,Z2635⟩⟩,⟨⟨Z311,Z3794,Z7250,Z311⟩,⟨(R u121 Z1265 121),(R (R Z4866 u78 78) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2022,Z5487,Z2022,Z2022⟩,⟨(R u117 Z2784 117),Z6406,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4098 u15 15) u79 79),(R Z7458 u111 111),(R u4 Z563 4)⟩,⟨(R Z1446 u96 96),(R (R Z4943 u15 15) u79 79),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2248,Z5751,Z2248,Z2248⟩,⟨(R u57 Z3002 57),Z6674,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z887,(R Z4497 u120 120),(R Z7702 u111 111),Z887⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5028 u15 15) u79 79),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2407,Z5854,Z2407,Z2407⟩,⟨Z3321,Z6870,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3642,(R Z7107 u10 10),(R u68 Z161 68)⟩,⟨Z1119,(R (R (R Z4744 u15 15) u78 78) u79 79),Z1119,Z1119⟩,⟨(R u117 Z1907 117),Z5290,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2694,Z6214,Z2694,Z2694⟩⟩,⟨⟨(R u4 Z352 4),Z3841,Z7332,(R u4 Z352 4)⟩,⟨Z1316,(R (R Z4885 u78 78) u120 120),Z1316,Z1316⟩,⟨Z2058,Z5565,Z2058,Z2058⟩,⟨(R u117 Z2843 117),Z6470,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z620 u15 15),Z4141,Z7484,(R Z620 u15 15)⟩,⟨Z1499,(R (R Z4964 u15 15) u79 79),Z1499,Z1499⟩,⟨Z2293,(R Z5774 u106 106),Z2293,Z2293⟩,⟨(R (R Z3099 u123 123) u128 128),(R Z6739 u10 10),(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨Z940,(R Z4553 u106 106),Z7797,Z940⟩,⟨(R u32 Z1623 32),(R (R Z5045 u15 15) u79 79),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u64 Z2462 64),Z5954,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3382,Z6933,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3471,Z7023,(R u1 Z12 1)⟩,⟨(R u4 Z989 4),Z4625,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1760 u106 106),(R Z5078 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2504 u111 111) u128 128),(R Z6030 u10 10),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z207 65),Z3719,(R (R Z7134 u10 10) u111 111),(R u65 Z207 65)⟩,⟨Z1163,(R Z4806 u78 78),Z1163,Z1163⟩,⟨Z1954,(R Z5379 u106 106),Z1954,Z1954⟩,⟨(R u53 Z2734 53),Z6294,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z3976 u15 15) u78 78) u79 79),(R Z7395 u111 111),(R u65 Z422 65)⟩,⟨Z1361,(R (R Z4907 u15 15) u79 79),Z1361,Z1361⟩,⟨(R Z2131 u106 106),Z5677,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2926 57),Z6546,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z667,Z4257,Z7645,Z667⟩,⟨Z1519,(R (R (R Z4998 u15 15) u79 79) u120 120),Z1519,Z1519⟩,⟨Z2354,Z5808,Z2354,Z2354⟩,⟨(R Z3207 u128 128),Z6785,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3533,(R Z7058 u10 10),(R u65 Z31 65)⟩,⟨(R u53 Z1038 53),Z4681,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1817,Z5158,Z1817,Z1817⟩,⟨Z2585,(R Z6110 u10 10),Z2585,Z2585⟩⟩,⟨⟨Z264,Z3761,(R (R Z7160 u10 10) u111 111),Z264⟩,⟨Z1209,(R Z4851 u78 78),Z1209,Z1209⟩,⟨Z1982,(R Z5414 u120 120),Z1982,Z1982⟩,⟨(R u117 Z2752 117),Z6350,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4052 u15 15) u79 79),Z7434,(R Z518 u15 15)⟩,⟨Z1398,(R (R (R Z4927 u15 15) u79 79) u106 106),Z1398,Z1398⟩,⟨Z2217,Z5707,Z2217,Z2217⟩,⟨(R u57 Z2951 57),Z6614,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4389,(R Z7670 u111 111),(R (R Z810 u78 78) u96 96)⟩,⟨(R u32 Z1560 32),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2377,Z5837,Z2377,Z2377⟩,⟨(R u64 Z3272 64),Z6830,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3594,(R Z7076 u10 10),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1097,Z4730,Z1097,Z1097⟩,⟨(R u68 Z1857 68),Z5234,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2649,(R Z6156 u10 10),Z2649,Z2649⟩⟩,⟨⟨Z330,Z3808,(R Z7275 u111 111),Z330⟩,⟨(R u121 Z1274 121),(R Z4871 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2027 u111 111),Z5500,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2788 117),Z6422,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4108 u15 15) u79 79) u120 120),Z7466,(R u68 Z577 68)⟩,⟨Z1471,(R (R Z4947 u15 15) u79 79),Z1471,Z1471⟩,⟨Z2264,(R Z5756 u106 106),Z2264,Z2264⟩,⟨(R u57 Z3014 57),Z6694,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z899,Z4506,Z7723,Z899⟩,⟨(R u32 Z1611 32),(R (R Z5033 u15 15) u79 79),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2415,(R Z5859 u120 120),Z2415,Z2415⟩,⟨Z3335,Z6879,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3649,(R Z7111 u10 10),(R u68 Z165 68)⟩,⟨Z1124,(R (R (R Z4748 u15 15) u78 78) u79 79),Z1124,Z1124⟩,⟨(R u117 Z1914 117),(R Z5309 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2707,Z6234,Z2707,Z2707⟩⟩,⟨⟨(R u68 Z366 68),Z3866,(R Z7340 u111 111),(R u68 Z366 68)⟩,⟨Z1328,(R Z4891 u78 78),Z1328,Z1328⟩,⟨Z2071,Z5580,Z2071,Z2071⟩,⟨(R u117 Z2847 117),Z6486,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z625 u15 15),Z4170,Z7508,(R Z625 u15 15)⟩,⟨(R u32 Z1503 32),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2310,(R Z5780 u106 106),Z2310,Z2310⟩,⟨(R (R Z3103 u123 123) u128 128),(R Z6744 u10 10),(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨Z954,(R Z4565 u106 106),Z7819,Z954⟩,⟨(R u32 Z1627 32),(R (R Z5049 u15 15) u79 79),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2467,Z5970,Z2467,Z2467⟩,⟨Z3390,Z6953,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3488,(R Z7034 u111 111),(R u1 Z16 1)⟩,⟨(R u68 Z1004 68),Z4638,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1764 u106 106),Z5101,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6050,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z214 65),Z3730,(R Z7141 u10 10),(R u65 Z214 65)⟩,⟨Z1172,(R Z4824 u78 78),Z1172,Z1172⟩,⟨Z1965,Z5395,Z1965,Z1965⟩,⟨(R u117 Z2738 117),Z6305,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4001 u78 78),Z7412,(R u65 Z430 65)⟩,⟨Z1370,(R (R Z4913 u15 15) u79 79),Z1370,Z1370⟩,⟨Z2157,Z5686,Z2157,Z2157⟩,⟨(R u121 Z2932 121),Z6562,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z676,Z4289,(R Z7649 u111 111),Z676⟩,⟨Z1535,(R (R (R Z5002 u15 15) u79 79) u106 106),Z1535,Z1535⟩,⟨Z2358,(R Z5812 u120 120),Z2358,Z2358⟩,⟨(R u64 Z3221 64),Z6791,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3540,(R Z7063 u10 10),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1059 117),Z4690,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1827 4),Z5171,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2607,(R Z6122 u10 10),Z2607,Z2607⟩⟩,⟨⟨(R Z279 u78 78),Z3778,(R (R Z7167 u10 10) u111 111),(R Z279 u78 78)⟩,⟨(R Z1231 u120 120),(R Z4857 u78 78),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z1995,Z5430,Z1995,Z1995⟩,⟨(R u53 Z2756 53),Z6366,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4062 u15 15) u79 79),(R Z7441 u111 111),(R Z540 u79 79)⟩,⟨Z1429,(R (R Z4934 u15 15) u79 79),Z1429,Z1429⟩,⟨(R (R Z2236 u111 111) u123 123),Z5719,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u57 Z2955 57),Z6634,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4416,(R Z7682 u111 111),(R u65 Z843 65)⟩,⟨Z1568,(R (R (R Z5019 u15 15) u79 79) u106 106),Z1568,Z1568⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z5843 u120 120),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u64 (R u32 Z3277 32) 64),Z6844,(R u64 (R u32 Z3277 32) 64),(R u64 (R u32 Z3277 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3614,(R Z7080 u10 10),(R u4 Z149 4)⟩,⟨Z1102,(R (R (R Z4735 u15 15) u78 78) u79 79),Z1102,Z1102⟩,⟨(R u68 Z1863 68),Z5266,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2666,Z6174,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z335 4),Z3828,Z7295,(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),(R Z4876 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2032,Z5508,Z2032,Z2032⟩,⟨(R u53 Z2809 53),(R Z6438 u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4114 u15 15) u79 79),Z7474,(R u68 Z586 68)⟩,⟨Z1476,(R (R Z4951 u15 15) u79 79),Z1476,Z1476⟩,⟨Z2276,(R Z5761 u106 106),Z2276,Z2276⟩,⟨(R u64 Z3070 64),Z6725,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z911,(R Z4513 u106 106),(R Z7751 u111 111),Z911⟩,⟨(R u64 (R u32 Z1615 32) 64),(R (R Z5037 u15 15) u79 79),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2454,(R Z5864 u120 120),Z2454,Z2454⟩,⟨Z3352,(R Z6892 u10 10),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3675,(R Z7116 u10 10),(R u68 Z169 68)⟩,⟨Z1128,(R Z4754 u78 78),Z1128,Z1128⟩,⟨Z1931,(R Z5317 u106 106),Z1931,Z1931⟩,⟨Z2716,Z6249,Z2716,Z2716⟩⟩,⟨⟨(R u68 Z373 68),Z3875,Z7349,(R u68 Z373 68)⟩,⟨Z1334,(R Z4895 u78 78),Z1334,Z1334⟩,⟨(R Z2080 u120 120),Z5586,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u64 Z2876 64),Z6498,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4178,Z7568,(R (R Z647 u78 78) u79 79)⟩,⟨Z1507,(R (R Z4974 u15 15) u79 79),Z1507,Z1507⟩,⟨Z2328,(R (R Z5785 u106 106) u120 120),Z2328,Z2328⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6760,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z966,(R Z4577 u106 106),(R Z7827 u111 111),Z966⟩,⟨(R u65 Z1694 65),(R (R (R Z5053 u15 15) u79 79) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 Z2471 64),Z5985,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3427,Z6976,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R Z7043 u10 10),(R u65 Z21 65)⟩,⟨(R u68 Z1012 68),(R Z4658 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1788,Z5114,Z1788,Z1788⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6074,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z228,Z3737,(R Z7148 u10 10),Z228⟩,⟨Z1179,(R Z4840 u78 78),Z1179,Z1179⟩,⟨Z1970,Z5401,Z1970,Z1970⟩,⟨(R u117 Z2742 117),Z6318,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4017 u78 78),Z7424,(R (R Z488 u78 78) u106 106)⟩,⟨Z1379,(R (R (R Z4917 u15 15) u79 79) u120 120),Z1379,Z1379⟩,⟨(R Z2161 u10 10),Z5697,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u121 Z2940 121),Z6582,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u32 Z770 32),Z4310,Z7658,(R u32 Z770 32)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5006 u15 15) u79 79),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2362,(R Z5819 u120 120),Z2362,Z2362⟩,⟨(R (R (R Z3260 u111 111) u123 123) u128 128),Z6818,(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3569,(R Z7068 u10 10),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1067 117),Z4704,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1834 4),Z5182,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2613,(R Z6126 u10 10),Z2613,Z2613⟩⟩,⟨⟨(R Z302 u15 15),Z3784,Z7198,(R Z302 u15 15)⟩,⟨Z1235,(R (R Z4861 u78 78) u106 106),Z1235,Z1235⟩,⟨Z2009,(R Z5470 u106 106),Z2009,Z2009⟩,⟨(R u53 Z2760 53),Z6382,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z546,(R (R (R Z4084 u15 15) u79 79) u106 106),Z7451,Z546⟩,⟨(R Z1441 u96 96),(R (R Z4938 u15 15) u79 79),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R Z2241 u111 111) u123 123),(R Z5728 u120 120),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u121 Z2976 121),Z6654,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z864,Z4477,Z7692,Z864⟩,⟨Z1597,(R (R Z5023 u15 15) u79 79),Z1597,Z1597⟩,⟨Z2402,(R Z5849 u120 120),Z2402,Z2402⟩,⟨(R u64 (R u32 Z3282 32) 64),Z6852,(R u64 (R u32 Z3282 32) 64),(R u64 (R u32 Z3282 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3633,(R Z7091 u10 10),(R u4 Z153 4)⟩,⟨Z1113,(R (R (R Z4740 u15 15) u78 78) u79 79),Z1113,Z1113⟩,⟨(R u53 Z1885 53),(R Z5281 u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2671,Z6194,Z2671,Z2671⟩⟩,⟨⟨(R u4 Z345 4),Z3835,Z7301,(R u4 Z345 4)⟩,⟨(R Z1311 u10 10),(R Z4881 u78 78),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2051,Z5541,Z2051,Z2051⟩,⟨(R u53 Z2819 53),Z6456,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z592 68),Z4122,Z7479,(R u68 Z592 68)⟩,⟨Z1487,(R (R Z4959 u15 15) u79 79),Z1487,Z1487⟩,⟨(R Z2289 u106 106),(R Z5766 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3092,(R Z6735 u10 10),Z3092,Z3092⟩⟩,⟨⟨Z916,Z4529,Z7772,Z916⟩,⟨(R u64 (R u32 Z1619 32) 64),(R (R Z5041 u15 15) u79 79),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨Z2458,Z5868,Z2458,Z2458⟩,⟨Z3359,Z6907,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3684,(R Z7123 u10 10),(R u68 Z173 68)⟩,⟨Z1137,(R Z4777 u78 78),Z1137,Z1137⟩,⟨Z1942,Z5338,Z1942,Z1942⟩,⟨(R u53 Z2724 53),Z6262,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z384,Z3879,Z7366,Z384⟩,⟨Z1338,(R (R Z4899 u78 78) u120 120),Z1338,Z1338⟩,⟨(R u57 Z2086 57),(R Z5663 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2882,Z6514,Z2882,Z2882⟩⟩,⟨⟨(R Z651 u79 79),Z4206,(R Z7594 u111 111),(R Z651 u79 79)⟩,⟨(R u32 Z1511 32),(R (R Z4978 u15 15) u79 79),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2346,Z5790,Z2346,Z2346⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6769,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z970,Z4589,(R Z7837 u111 111),Z970⟩,⟨Z1712,Z5061,Z1712,Z1712⟩,⟨Z2476,Z5998,Z2476,Z2476⟩,⟨Z3443,Z6997,Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3458,Z7010,(R u1 Z5 1)⟩,⟨(R u4 Z984 4),Z4609,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1736,Z5071,Z1736,Z1736⟩,⟨(R (R Z2501 u111 111) u128 128),Z6016,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩⟩,⟨⟨(R u1 Z186 1),Z3712,(R Z7131 u10 10),(R u1 Z186 1)⟩,⟨Z1158,(R (R Z4795 u78 78) u120 120),Z1158,Z1158⟩,⟨Z1949,Z5371,Z1949,Z1949⟩,⟨(R u53 Z2729 53),Z6280,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3885,(R Z7389 u111 111),(R u65 Z415 65)⟩,⟨Z1349,(R (R Z4904 u15 15) u79 79),Z1349,Z1349⟩,⟨(R u121 Z2125 121),(R Z5670 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2920 57),Z6526,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z661,Z4246,(R Z7640 u111 111),Z661⟩,⟨(R u32 Z1516 32),(R (R Z4995 u15 15) u79 79),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2351,Z5804,Z2351,Z2351⟩,⟨Z3204,Z6781,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3528,(R Z7055 u10 10),(R u65 Z28 65)⟩,⟨Z1023,Z4676,Z1023,Z1023⟩,⟨Z1814,(R (R Z5153 u106 106) u120 120),Z1814,Z1814⟩,⟨Z2581,Z6094,Z2581,Z2581⟩⟩,⟨⟨Z251,Z3754,(R Z7156 u10 10),Z251⟩,⟨(R u32 Z1190 32),(R Z4848 u78 78),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1975,Z5410,Z1975,Z1975⟩,⟨(R u117 Z2748 117),Z6336,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4038 u78 78),Z7430,(R Z514 u15 15)⟩,⟨(R Z1393 u123 123),(R (R Z4923 u15 15) u79 79),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2198,(R Z5703 u120 120),Z2198,Z2198⟩,⟨(R u57 Z2948 57),Z6602,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4368,(R Z7664 u111 111),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1555 32),(R (R Z5011 u15 15) u79 79),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2367,Z5826,Z2367,Z2367⟩,⟨(R u64 Z3269 64),Z6825,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3589,(R Z7073 u10 10),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1088,Z4722,Z1088,Z1088⟩,⟨(R u68 Z1851 68),Z5192,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2639,(R Z6146 u10 10),Z2639,Z2639⟩⟩,⟨⟨Z317,Z3799,Z7251,Z317⟩,⟨(R u121 Z1268 121),(R (R Z4867 u78 78) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2024 u111 111),Z5493,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2785 117),Z6410,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4101 u15 15) u79 79),Z7461,(R u4 Z564 4)⟩,⟨Z1447,(R (R Z4944 u15 15) u79 79),Z1447,Z1447⟩,⟨Z2254,(R Z5753 u106 106),Z2254,Z2254⟩,⟨(R u57 Z3003 57),(R Z6678 u111 111),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z888,(R Z4498 u120 120),Z7708,Z888⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5029 u15 15) u79 79),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2409,Z5856,Z2409,Z2409⟩,⟨Z3327,(R Z6871 u111 111),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3644,(R Z7108 u10 10),(R u68 Z162 68)⟩,⟨Z1120,(R (R (R Z4745 u15 15) u78 78) u79 79),Z1120,Z1120⟩,⟨(R u117 Z1909 117),(R Z5294 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2700,Z6218,Z2700,Z2700⟩⟩,⟨⟨(R u4 Z353 4),Z3854,Z7333,(R u4 Z353 4)⟩,⟨Z1319,(R Z4887 u78 78),Z1319,Z1319⟩,⟨Z2060,(R Z5568 u120 120),Z2060,Z2060⟩,⟨(R u117 Z2844 117),Z6474,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4149 u106 106),(R Z7486 u111 111),(R Z621 u15 15)⟩,⟨Z1500,(R (R Z4965 u15 15) u79 79),Z1500,Z1500⟩,⟨(R Z2294 u106 106),(R Z5776 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R Z3100 u123 123) u128 128),(R Z6740 u10 10),(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨Z941,(R Z4554 u106 106),(R Z7800 u111 111),Z941⟩,⟨(R u64 (R u32 Z1624 32) 64),(R (R Z5046 u15 15) u79 79),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨Z2463,(R Z5958 u10 10),Z2463,Z2463⟩,⟨Z3384,Z6934,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3472,Z7025,(R u1 Z13 1)⟩,⟨(R u4 Z990 4),(R Z4633 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1761,(R Z5084 u120 120),Z1761,Z1761⟩,⟨(R (R Z2505 u111 111) u128 128),Z6034,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z208 65),Z3725,(R Z7135 u10 10),(R u65 Z208 65)⟩,⟨Z1164,(R Z4812 u78 78),Z1164,Z1164⟩,⟨Z1961,(R Z5381 u106 106),Z1961,Z1961⟩,⟨(R u53 Z2735 53),Z6298,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3977 u78 78),Z7399,(R u65 Z424 65)⟩,⟨Z1363,(R (R Z4909 u15 15) u79 79),Z1363,Z1363⟩,⟨Z2138,Z5680,Z2138,Z2138⟩,⟨(R u57 Z2927 57),Z6550,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z668,Z4265,Z7646,Z668⟩,⟨Z1520,(R (R Z4999 u15 15) u79 79),Z1520,Z1520⟩,⟨Z2355,Z5809,Z2355,Z2355⟩,⟨(R Z3208 u128 128),Z6787,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3534,(R Z7059 u10 10),(R u65 Z32 65)⟩,⟨(R u117 Z1053 117),Z4682,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1818,(R Z5161 u120 120),Z1818,Z1818⟩,⟨Z2600,(R Z6114 u10 10),Z2600,Z2600⟩⟩,⟨⟨Z270,Z3763,(R Z7161 u10 10),Z270⟩,⟨Z1211,(R Z4852 u78 78),Z1211,Z1211⟩,⟨Z1984,Z5415,Z1984,Z1984⟩,⟨Z2753,Z6354,Z2753,Z2753⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4054 u15 15) u79 79),Z7435,(R Z519 u15 15)⟩,⟨(R u32 Z1401 32),(R (R Z4929 u15 15) u79 79),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2219,(R Z5709 u106 106),Z2219,Z2219⟩,⟨(R u57 Z2952 57),(R Z6618 u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4405 u120 120),Z7671,(R u1 Z814 1)⟩,⟨(R u32 Z1562 32),(R (R (R Z5015 u15 15) u79 79) u106 106),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2382,Z5838,Z2382,Z2382⟩,⟨(R u64 (R u32 Z3273 32) 64),Z6831,(R u64 (R u32 Z3273 32) 64),(R u64 (R u32 Z3273 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3595,(R Z7077 u10 10),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1098,Z4732,Z1098,Z1098⟩,⟨(R u68 Z1859 68),Z5250,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2660 u123 123),(R (R Z6157 u10 10) u111 111),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R Z332 u79 79),Z3809,(R Z7280 u111 111),(R Z332 u79 79)⟩,⟨(R u121 Z1276 121),(R (R Z4872 u78 78) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2028 u111 111),Z5502,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u117 Z2789 117),Z6426,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4110 u15 15) u79 79),Z7468,(R u68 Z580 68)⟩,⟨Z1472,(R (R (R Z4948 u15 15) u79 79) u120 120),Z1472,Z1472⟩,⟨Z2267,(R (R Z5757 u106 106) u120 120),Z2267,Z2267⟩,⟨(R u57 Z3015 57),(R Z6702 u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z901,Z4509,(R Z7738 u111 111),Z901⟩,⟨(R u32 Z1612 32),(R (R Z5034 u15 15) u79 79),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2418,Z5860,Z2418,Z2418⟩,⟨Z3337,(R Z6886 u10 10),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3651,(R Z7112 u10 10),(R u68 Z166 68)⟩,⟨Z1125,(R (R (R Z4749 u15 15) u78 78) u79 79),Z1125,Z1125⟩,⟨(R u117 Z1917 117),Z5311,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2713 u120 120),Z6238,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u68 Z367 68),Z3868,Z7341,(R u68 Z367 68)⟩,⟨Z1329,(R Z4892 u78 78),Z1329,Z1329⟩,⟨(R Z2077 u120 120),(R Z5582 u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u117 Z2848 117),Z6493,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z644,(R Z4173 u120 120),(R Z7509 u111 111),Z644⟩,⟨(R u32 Z1504 32),(R (R Z4971 u15 15) u79 79),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2316,(R Z5782 u106 106),Z2316,Z2316⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6745 u10 10) u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z958,(R Z4570 u106 106),(R Z7820 u111 111),Z958⟩,⟨(R u1 Z1663 1),(R (R Z5050 u15 15) u79 79),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2468 64),Z5974,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3422,Z6972,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3489,(R Z7038 u10 10),(R u1 Z17 1)⟩,⟨(R u68 Z1006 68),Z4646,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1765,Z5108,Z1765,Z1765⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6054,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z218 65),Z3732,(R (R Z7142 u10 10) u111 111),(R u65 Z218 65)⟩,⟨Z1176,(R Z4825 u78 78),Z1176,Z1176⟩,⟨Z1966,Z5396,Z1966,Z1966⟩,⟨(R u117 Z2739 117),Z6306,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4005 u78 78),Z7419,(R u65 Z431 65)⟩,⟨Z1372,(R (R Z4914 u15 15) u79 79),Z1372,Z1372⟩,⟨(R Z2158 u10 10),(R Z5689 u120 120),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u121 Z2933 121),Z6570,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z677 u10 10),(R Z4297 u120 120),Z7650,(R Z677 u10 10)⟩,⟨Z1544,(R (R Z5003 u15 15) u79 79),Z1544,Z1544⟩,⟨Z2359,(R Z5813 u120 120),Z2359,Z2359⟩,⟨Z3237,Z6802,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3563,(R Z7064 u10 10),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1062 117),Z4692,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1828 4),(R Z5174 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2608,(R Z6123 u10 10),Z2608,Z2608⟩⟩,⟨⟨(R Z280 u78 78),Z3780,(R Z7168 u10 10),(R Z280 u78 78)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z4858 u78 78),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z1998,Z5453,Z1998,Z1998⟩,⟨(R u53 Z2757 53),Z6370,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4064 u15 15) u79 79),Z7442,(R Z541 u79 79)⟩,⟨Z1430,(R (R Z4935 u15 15) u79 79),Z1430,Z1430⟩,⟨(R (R Z2238 u111 111) u123 123),Z5720,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u57 Z2956 57),Z6638,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4418,Z7683,(R u65 Z845 65)⟩,⟨Z1590,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1590,Z1590⟩,⟨(R (R Z2397 u78 78) u106 106),Z5846,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u64 Z3278 64),(R Z6845 u111 111),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3616,(R Z7083 u10 10),(R u4 Z150 4)⟩,⟨Z1104,(R (R (R Z4736 u15 15) u78 78) u79 79),Z1104,Z1104⟩,⟨(R u68 Z1864 68),(R (R Z5273 u106 106) u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2667,Z6178,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z339 4),Z3829,Z7296,(R u4 Z339 4)⟩,⟨Z1288,(R Z4877 u78 78),Z1288,Z1288⟩,⟨Z2033,Z5530,Z2033,Z2033⟩,⟨(R u53 Z2810 53),Z6442,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4116 u15 15) u79 79),Z7475,(R u68 Z587 68)⟩,⟨Z1479,(R (R Z4952 u15 15) u79 79),Z1479,Z1479⟩,⟨Z2278,(R Z5762 u106 106),Z2278,Z2278⟩,⟨(R u64 Z3071 64),(R Z6732 u10 10),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z913,(R Z4514 u106 106),Z7752,Z913⟩,⟨(R u64 (R u32 Z1616 32) 64),(R (R (R Z5038 u15 15) u79 79) u120 120),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨Z2455,(R Z5865 u120 120),Z2455,Z2455⟩,⟨Z3353,(R Z6894 u10 10),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3677,(R Z7118 u10 10),(R u68 Z170 68)⟩,⟨Z1129,(R Z4761 u78 78),Z1129,Z1129⟩,⟨Z1935,Z5325,Z1935,Z1935⟩,⟨(R Z2717 u120 120),Z6250,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u68 Z377 68),Z3876,Z7351,(R u68 Z377 68)⟩,⟨Z1335,(R Z4896 u78 78),Z1335,Z1335⟩,⟨(R Z2081 u120 120),Z5656,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u64 Z2877 64),Z6502,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4182,Z7576,(R (R Z648 u78 78) u79 79)⟩,⟨Z1508,(R (R (R Z4975 u15 15) u79 79) u120 120),Z1508,Z1508⟩,⟨(R Z2342 u111 111),(R Z5787 u106 106),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6764,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z967,(R Z4578 u106 106),(R Z7830 u111 111),Z967⟩,⟨(R u65 Z1700 65),(R (R Z5054 u15 15) u79 79),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2472,Z5986,Z2472,Z2472⟩,⟨Z3428,(R Z6979 u111 111),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,(R Z7046 u10 10),(R u65 Z22 65)⟩,⟨(R u68 Z1013 68),(R Z4660 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1789,(R Z5134 u120 120),Z1789,Z1789⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6078,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z242,Z3738,(R Z7150 u10 10),Z242⟩,⟨Z1180,(R Z4841 u78 78),Z1180,Z1180⟩,⟨Z1971,Z5402,Z1971,Z1971⟩,⟨(R u117 Z2743 117),Z6322,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4025 u78 78),Z7425,(R Z490 u106 106)⟩,⟨(R Z1389 u123 123),(R (R Z4918 u15 15) u79 79),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R Z2162 u10 10),(R Z5698 u120 120),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u121 Z2942 121),Z6586,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u32 Z774 32),Z4337,Z7660,(R u32 Z774 32)⟩,⟨(R Z1551 u78 78),(R (R Z5007 u15 15) u79 79),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2363,Z5821,Z2363,Z2363⟩,⟨(R (R Z3263 u111 111) u123 123),Z6819,(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3570,(R Z7069 u10 10),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4713 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1836 4),Z5186,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2622,(R Z6130 u10 10),Z2622,Z2622⟩⟩,⟨⟨(R Z303 u15 15),Z3786,Z7228,(R Z303 u15 15)⟩,⟨(R u57 Z1239 57),(R (R Z4862 u78 78) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2010,(R Z5472 u106 106),Z2010,Z2010⟩,⟨(R u53 Z2761 53),Z6386,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4088 u15 15) u79 79),Z7455,(R u4 Z551 4)⟩,⟨(R Z1442 u96 96),(R (R Z4940 u15 15) u79 79),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2242,Z5730,Z2242,Z2242⟩,⟨(R u121 Z2977 121),Z6658,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z877,Z4481,Z7693,Z877⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R (R Z5025 u15 15) u79 79) u120 120),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2403,Z5851,Z2403,Z2403⟩,⟨(R u64 (R u32 Z3283 32) 64),Z6859,(R u64 (R u32 Z3283 32) 64),(R u64 (R u32 Z3283 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3635,(R Z7095 u10 10),(R u4 Z154 4)⟩,⟨Z1114,(R (R (R (R Z4741 u15 15) u78 78) u79 79) u106 106),Z1114,Z1114⟩,⟨(R u117 Z1900 117),Z5283,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2677,Z6202,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z346 4),Z3837,Z7302,(R u4 Z346 4)⟩,⟨(R Z1313 u10 10),(R Z4882 u78 78),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2052,(R (R Z5547 u106 106) u120 120),Z2052,Z2052⟩,⟨(R u53 Z2820 53),Z6458,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z599,Z4125,(R Z7480 u111 111),Z599⟩,⟨Z1495,(R (R Z4960 u15 15) u79 79),Z1495,Z1495⟩,⟨(R Z2290 u106 106),(R Z5767 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3093,(R Z6736 u10 10),Z3093,Z3093⟩⟩,⟨⟨Z922,(R Z4538 u120 120),(R Z7779 u111 111),Z922⟩,⟨(R u32 Z1620 32),(R (R Z5042 u15 15) u79 79),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2459,(R Z5870 u120 120),Z2459,Z2459⟩,⟨Z3373,Z6910,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3689,(R Z7124 u10 10),(R u68 Z174 68)⟩,⟨Z1146,(R Z4784 u78 78),Z1146,Z1146⟩,⟨Z1945,Z5339,Z1945,Z1945⟩,⟨(R u53 Z2725 53),Z6266,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z387,Z3880,Z7383,Z387⟩,⟨Z1339,(R (R Z4900 u78 78) u120 120),Z1339,Z1339⟩,⟨(R u57 Z2089 57),(R Z5664 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2916 57),Z6517,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z654,(R Z4214 u106 106),Z7633,Z654⟩,⟨(R u32 Z1512 32),(R (R Z4991 u15 15) u79 79),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R Z2347 u111 111),(R Z5792 u120 120),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3158,Z6770,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z973 4),Z4593,Z7838,(R u4 Z973 4)⟩,⟨Z1720,(R Z5063 u106 106),Z1720,Z1720⟩,⟨Z2491,Z6002,Z2491,Z2491⟩,⟨Z3445,(R Z6998 u111 111),Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3469,(R Z7013 u111 111),(R u1 Z6 1)⟩,⟨(R u4 Z986 4),Z4613,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1744,Z5072,Z1744,Z1744⟩,⟨(R Z2502 u111 111),(R Z6018 u111 111),(R Z2502 u111 111),(R Z2502 u111 111)⟩⟩,⟨⟨(R u65 Z202 65),Z3713,(R Z7132 u10 10),(R u65 Z202 65)⟩,⟨Z1160,(R Z4797 u78 78),Z1160,Z1160⟩,⟨Z1950,(R Z5376 u106 106),Z1950,Z1950⟩,⟨(R u53 Z2731 53),(R Z6282 u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3894 u78 78),(R Z7392 u111 111),(R u65 Z418 65)⟩,⟨Z1358,(R (R Z4905 u15 15) u79 79),Z1358,Z1358⟩,⟨(R u121 Z2126 121),(R Z5671 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2921 57),Z6538,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z662,Z4250,Z7641,Z662⟩,⟨Z1517,(R (R Z4996 u15 15) u79 79),Z1517,Z1517⟩,⟨Z2352,Z5805,Z2352,Z2352⟩,⟨(R Z3205 u128 128),Z6782,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3530,(R Z7056 u10 10),(R u65 Z29 65)⟩,⟨(R u53 Z1027 53),(R Z4677 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1815,(R Z5154 u106 106),Z1815,Z1815⟩,⟨Z2582,(R Z6102 u10 10),Z2582,Z2582⟩⟩,⟨⟨Z254,Z3756,(R Z7158 u10 10),Z254⟩,⟨(R u32 Z1191 32),(R (R Z4849 u78 78) u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1976,Z5411,Z1976,Z1976⟩,⟨(R u117 Z2749 117),(R Z6338 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4045 u78 78),(R Z7431 u111 111),(R Z515 u15 15)⟩,⟨Z1394,(R (R Z4925 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2207,(R Z5704 u120 120),Z2207,Z2207⟩,⟨(R u57 Z2949 57),Z6606,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4373,Z7665,(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1557 32),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2368,Z5827,Z2368,Z2368⟩,⟨(R u64 Z3270 64),(R Z6826 u111 111),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3591,(R Z7074 u10 10),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1090,Z4725,Z1090,Z1090⟩,⟨(R u68 Z1853 68),Z5200,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2645,(R Z6150 u10 10),Z2645,Z2645⟩⟩,⟨⟨(R Z328 u79 79),Z3801,Z7252,(R Z328 u79 79)⟩,⟨(R u121 Z1270 121),(R Z4868 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2025 u111 111),Z5494,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2786 117),Z6414,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4104 u15 15) u79 79),Z7462,(R u4 Z566 4)⟩,⟨Z1469,(R (R Z4945 u15 15) u79 79),Z1469,Z1469⟩,⟨Z2256,(R Z5754 u106 106),Z2256,Z2256⟩,⟨(R u57 Z3011 57),Z6682,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z895,Z4501,(R Z7720 u111 111),Z895⟩,⟨(R Z1605 u79 79),(R (R Z5030 u15 15) u79 79),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2412,(R Z5857 u120 120),Z2412,Z2412⟩,⟨Z3331,Z6874,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3645,(R Z7109 u10 10),(R u68 Z163 68)⟩,⟨Z1122,(R (R (R Z4746 u15 15) u78 78) u79 79),Z1122,Z1122⟩,⟨(R u117 Z1911 117),Z5305,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2701,(R Z6222 u111 111),Z2701,Z2701⟩⟩,⟨⟨(R u68 Z361 68),Z3859,Z7337,(R u68 Z361 68)⟩,⟨Z1325,(R Z4888 u78 78),Z1325,Z1325⟩,⟨Z2065,Z5570,Z2065,Z2065⟩,⟨(R u117 Z2845 117),Z6478,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z622 u15 15),Z4157,Z7490,(R Z622 u15 15)⟩,⟨(R u32 Z1501 32),(R (R Z4967 u15 15) u79 79),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2295,(R Z5778 u106 106),Z2295,Z2295⟩,⟨(R (R Z3101 u123 123) u128 128),(R Z6742 u10 10),(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩,⟨⟨Z942,(R Z4557 u106 106),(R Z7805 u111 111),Z942⟩,⟨(R u64 (R u32 Z1625 32) 64),(R (R (R Z5047 u15 15) u79 79) u120 120),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R u64 Z2464 64),Z5962,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3385,Z6940,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3475,(R Z7028 u111 111),(R u1 Z14 1)⟩,⟨(R u68 Z999 68),(R Z4634 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1762 u106 106),Z5086,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2506 u128 128),Z6042,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u65 Z212 65),Z3727,(R Z7139 u10 10),(R u65 Z212 65)⟩,⟨Z1165,(R (R Z4822 u78 78) u120 120),Z1165,Z1165⟩,⟨Z1963,Z5388,Z1963,Z1963⟩,⟨(R u53 Z2736 53),Z6302,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3985 u78 78),Z7407,(R u65 Z427 65)⟩,⟨Z1364,(R (R Z4910 u15 15) u79 79),Z1364,Z1364⟩,⟨Z2147,(R Z5683 u120 120),Z2147,Z2147⟩,⟨(R u57 Z2928 57),Z6554,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z672,(R Z4273 u106 106),Z7647,Z672⟩,⟨Z1531,(R (R Z5000 u15 15) u79 79),Z1531,Z1531⟩,⟨Z2356,Z5810,Z2356,Z2356⟩,⟨Z3209,Z6789,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3538,(R Z7060 u10 10),(R u65 Z33 65)⟩,⟨(R u117 Z1056 117),Z4686,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1822 4),Z5164,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2601,(R Z6118 u10 10),Z2601,Z2601⟩⟩,⟨⟨(R Z275 u78 78),Z3775,(R Z7163 u10 10),(R Z275 u78 78)⟩,⟨(R Z1229 u96 96),(R (R Z4855 u78 78) u120 120),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z1986,Z5416,Z1986,Z1986⟩,⟨(R u53 Z2754 53),Z6358,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z523,(R (R Z4056 u15 15) u79 79),Z7438,Z523⟩,⟨(R u32 Z1407 32),(R (R Z4930 u15 15) u79 79),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2224,(R Z5715 u106 106),Z2224,Z2224⟩,⟨(R u57 Z2953 57),Z6622,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z833,(R Z4406 u120 120),Z7674,Z833⟩,⟨Z1564,(R (R (R (R Z5017 u15 15) u79 79) u106 106) u120 120),Z1564,Z1564⟩,⟨Z2388,(R Z5839 u120 120),Z2388,Z2388⟩,⟨(R u64 (R u32 Z3274 32) 64),Z6835,(R u64 (R u32 Z3274 32) 64),(R u64 (R u32 Z3274 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3596,(R Z7078 u10 10),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1100,(R (R (R Z4733 u15 15) u78 78) u79 79),Z1100,Z1100⟩,⟨(R u68 Z1860 68),(R Z5254 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2661 u123 123),(R (R Z6158 u10 10) u111 111),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R Z333 u79 79),Z3823,Z7293,(R Z333 u79 79)⟩,⟨(R u121 Z1277 121),(R Z4874 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2029 u111 111),(R Z5505 u120 120),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2806,Z6430,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4112 u15 15) u79 79),Z7470,(R u68 Z581 68)⟩,⟨Z1473,(R (R Z4949 u15 15) u79 79),Z1473,Z1473⟩,⟨Z2273,(R Z5758 u106 106),Z2273,Z2273⟩,⟨Z3052,Z6716,Z3052,Z3052⟩⟩,⟨⟨Z905,Z4510,Z7748,Z905⟩,⟨(R u64 (R u32 Z1613 32) 64),(R (R Z5035 u15 15) u79 79),(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R Z2423 u15 15),Z5861,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3341,(R Z6888 u10 10),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3671,(R Z7114 u10 10),(R u68 Z167 68)⟩,⟨Z1126,(R (R (R Z4750 u15 15) u78 78) u79 79),Z1126,Z1126⟩,⟨Z1924,Z5312,Z1924,Z1924⟩,⟨(R Z2714 u120 120),Z6242,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u68 Z371 68),Z3873,Z7343,(R u68 Z371 68)⟩,⟨Z1330,(R Z4893 u78 78),Z1330,Z1330⟩,⟨Z2078,(R Z5583 u120 120),Z2078,Z2078⟩,⟨(R Z2857 u120 120),Z6494,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z645,(R Z4174 u120 120),Z7515,Z645⟩,⟨Z1505,(R (R Z4972 u15 15) u79 79),Z1505,Z1505⟩,⟨Z2318,(R (R Z5783 u106 106) u120 120),Z2318,Z2318⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6746 u10 10),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z961,(R (R Z4573 u106 106) u120 120),Z7821,Z961⟩,⟨(R u65 Z1689 65),(R (R (R Z5051 u15 15) u79 79) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2469,Z5978,Z2469,Z2469⟩,⟨Z3424,Z6974,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,(R Z7041 u10 10),(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),Z4652,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1782,(R Z5111 u120 120),Z1782,Z1782⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6058,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),Z3733,(R Z7143 u10 10),(R u65 Z219 65)⟩,⟨Z1177,(R Z4838 u78 78),Z1177,Z1177⟩,⟨Z1967,Z5397,Z1967,Z1967⟩,⟨(R u117 Z2740 117),Z6310,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z436,(R (R Z4009 u78 78) u106 106),Z7421,Z436⟩,⟨Z1373,(R (R Z4915 u15 15) u79 79),Z1373,Z1373⟩,⟨(R Z2159 u10 10),Z5691,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u121 Z2934 121),Z6574,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z678 u10 10),(R Z4298 u120 120),Z7654,(R Z678 u10 10)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5004 u15 15) u79 79),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2360,Z5814,Z2360,Z2360⟩,⟨(R (R (R Z3258 u111 111) u123 123) u128 128),(R Z6803 u111 111),(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3566,(R (R Z7065 u10 10) u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4694 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1831 4),Z5176,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2609,(R Z6124 u10 10),Z2609,Z2609⟩⟩,⟨⟨Z281,Z3782,Z7173,Z281⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z4859 u78 78) u106 106),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2001,(R Z5467 u106 106),Z2001,Z2001⟩,⟨(R u53 Z2758 53),Z6374,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4068 u15 15) u79 79),Z7447,(R Z544 u79 79)⟩,⟨Z1435,(R (R Z4936 u15 15) u79 79),Z1435,Z1435⟩,⟨(R Z2239 u123 123),(R Z5721 u120 120),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u121 Z2973 121),(R Z6642 u111 111),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4473 u106 106),Z7689,(R u65 Z854 65)⟩,⟨Z1592,(R (R Z5021 u15 15) u79 79),Z1592,Z1592⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z5847 u120 120),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u64 (R u32 Z3279 32) 64),Z6848,(R u64 (R u32 Z3279 32) 64),(R u64 (R u32 Z3279 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3620,(R Z7085 u10 10),(R u4 Z151 4)⟩,⟨Z1107,(R (R (R Z4737 u15 15) u78 78) u79 79),Z1107,Z1107⟩,⟨(R u53 Z1874 53),(R Z5274 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2668,Z6182,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z340 4),Z3830,Z7297,(R u4 Z340 4)⟩,⟨Z1299,(R Z4878 u78 78),Z1299,Z1299⟩,⟨Z2038,Z5531,Z2038,Z2038⟩,⟨(R u53 Z2817 53),Z6450,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4118 u15 15) u79 79),(R Z7476 u111 111),(R u68 Z589 68)⟩,⟨Z1481,(R (R Z4954 u15 15) u79 79),Z1481,Z1481⟩,⟨Z2285,(R (R Z5764 u106 106) u120 120),Z2285,Z2285⟩,⟨Z3072,(R Z6733 u10 10),Z3072,Z3072⟩⟩,⟨⟨Z914,Z4517,(R Z7760 u111 111),Z914⟩,⟨(R u32 Z1617 32),(R (R Z5039 u15 15) u79 79),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2456,Z5866,Z2456,Z2456⟩,⟨Z3355,(R Z6895 u10 10),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3679,(R Z7120 u10 10),(R u68 Z171 68)⟩,⟨Z1134,(R Z4766 u78 78),Z1134,Z1134⟩,⟨Z1937,Z5326,Z1937,Z1937⟩,⟨(R Z2718 u120 120),Z6254,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u68 Z378 68),Z3877,Z7358,(R u68 Z378 68)⟩,⟨Z1336,(R Z4897 u78 78),Z1336,Z1336⟩,⟨(R Z2082 u120 120),(R Z5659 u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2878,Z6506,Z2878,Z2878⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4185,Z7591,(R (R Z649 u78 78) u79 79)⟩,⟨Z1509,(R (R Z4976 u15 15) u79 79),Z1509,Z1509⟩,⟨(R Z2344 u111 111),(R Z5788 u106 106),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6767,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z968,(R Z4585 u106 106),Z7833,Z968⟩,⟨(R u65 Z1703 65),(R (R Z5055 u15 15) u79 79),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u64 Z2473 64),Z5990,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3430,Z6980,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3503,(R Z7047 u10 10),(R u65 Z23 65)⟩,⟨(R u68 Z1015 68),Z4670,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1802,Z5137,Z1802,Z1802⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6082,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z248,Z3739,(R Z7152 u10 10),Z248⟩,⟨Z1181,(R Z4842 u78 78),Z1181,Z1181⟩,⟨Z1972,(R Z5404 u120 120),Z1972,Z1972⟩,⟨(R u117 Z2744 117),Z6326,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4033 u78 78) u120 120),Z7426,(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1390 u123 123),(R (R Z4920 u15 15) u79 79),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2189,Z5699,Z2189,Z2189⟩,⟨(R u121 Z2943 121),(R Z6590 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z780 u15 15),Z4345,Z7661,(R Z780 u15 15)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R (R Z5008 u15 15) u79 79) u120 120),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2364,Z5822,Z2364,Z2364⟩,⟨(R u64 Z3265 64),Z6820,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3574,(R Z7070 u10 10),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1076,(R Z4714 u120 120),Z1076,Z1076⟩,⟨(R u4 Z1837 4),(R Z5188 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2623,(R Z6134 u10 10),Z2623,Z2623⟩⟩,⟨⟨Z304,Z3787,Z7230,Z304⟩,⟨(R u57 Z1242 57),(R (R Z4863 u78 78) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2013,Z5478,Z2013,Z2013⟩,⟨(R u53 Z2762 53),(R Z6390 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4092 u15 15) u79 79),Z7456,(R u4 Z554 4)⟩,⟨(R Z1443 u96 96),(R (R Z4941 u15 15) u79 79),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2243,Z5737,Z2243,Z2243⟩,⟨(R u121 Z2979 121),(R Z6662 u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z882,Z4488,Z7695,Z882⟩,⟨(R Z1601 u96 96),(R (R Z5026 u15 15) u79 79),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2404,Z5852,Z2404,Z2404⟩,⟨(R u64 (R u32 Z3284 32) 64),(R Z6860 u111 111),(R u64 (R u32 Z3284 32) 64),(R u64 (R u32 Z3284 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3639,(R Z7098 u10 10),(R u4 Z158 4)⟩,⟨Z1116,(R (R (R Z4742 u15 15) u78 78) u79 79),Z1116,Z1116⟩,⟨(R u117 Z1903 117),Z5286,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2690,Z6206,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z347 4),Z3839,Z7303,(R u4 Z347 4)⟩,⟨(R Z1314 u10 10),(R Z4883 u78 78),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2054,(R Z5550 u106 106),Z2054,Z2054⟩,⟨(R u53 Z2821 53),Z6462,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z609,Z4130,Z7481,Z609⟩,⟨Z1496,(R (R (R Z4962 u15 15) u79 79) u120 120),Z1496,Z1496⟩,⟨(R Z2291 u106 106),(R (R Z5770 u106 106) u120 120),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3094,(R Z6737 u10 10),Z3094,Z3094⟩⟩,⟨⟨Z935,(R Z4540 u120 120),Z7782,Z935⟩,⟨(R u64 (R u32 Z1621 32) 64),(R (R (R Z5043 u15 15) u79 79) u120 120),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u64 Z2460 64),(R Z5871 u120 120),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3375,(R Z6914 u111 111),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z175,Z3696,(R Z7126 u10 10),Z175⟩,⟨Z1151,(R Z4785 u78 78),Z1151,Z1151⟩,⟨Z1946,(R Z5359 u120 120),Z1946,Z1946⟩,⟨(R u53 Z2726 53),Z6270,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3881,(R Z7385 u111 111),(R u1 Z398 1)⟩,⟨Z1340,(R Z4901 u78 78),Z1340,Z1340⟩,⟨(R u57 Z2095 57),(R Z5665 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2917 57),Z6518,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z655,Z4222,Z7634,Z655⟩,⟨(R u32 Z1513 32),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2348,Z5794,Z2348,Z2348⟩,⟨(R u64 Z3174 64),Z6775,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u4 Z976 4),Z4596,(R Z7840 u111 111),(R u4 Z976 4)⟩,⟨Z1729,Z5064,Z1729,Z1729⟩,⟨Z2493,Z6006,Z2493,Z2493⟩,⟨Z3451,Z6999,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3470,Z7018,(R u1 Z7 1)⟩,⟨(R u4 Z987 4),Z4616,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1750,Z5074,Z1750,Z1750⟩,⟨(R (R Z2503 u111 111) u128 128),Z6022,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z206 65),Z3715,(R Z7133 u10 10),(R u65 Z206 65)⟩,⟨Z1161,(R Z4798 u78 78),Z1161,Z1161⟩,⟨Z1952,(R (R Z5378 u106 106) u120 120),Z1952,Z1952⟩,⟨(R u53 Z2732 53),Z6286,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z3974 u15 15) u78 78) u79 79),Z7393,(R u65 Z421 65)⟩,⟨Z1359,(R (R Z4906 u15 15) u79 79),Z1359,Z1359⟩,⟨(R u121 Z2128 121),Z5675,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2922 57),Z6542,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z666,Z4252,Z7644,Z666⟩,⟨Z1518,(R (R Z4997 u15 15) u79 79),Z1518,Z1518⟩,⟨Z2353,Z5806,Z2353,Z2353⟩,⟨(R Z3206 u128 128),Z6783,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3531,(R Z7057 u10 10),(R u65 Z30 65)⟩,⟨(R u53 Z1032 53),(R Z4678 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1816,(R Z5156 u106 106),Z1816,Z1816⟩,⟨Z2583,(R Z6106 u10 10),Z2583,Z2583⟩⟩,⟨⟨Z258,Z3757,(R Z7159 u10 10),Z258⟩,⟨(R u32 Z1197 32),(R Z4850 u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1977,(R Z5413 u120 120),Z1977,Z1977⟩,⟨(R u117 Z2751 117),Z6342,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z517,(R Z4046 u78 78),Z7432,Z517⟩,⟨(R u32 Z1395 32),(R (R Z4926 u15 15) u79 79),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2210,Z5706,Z2210,Z2210⟩,⟨(R u57 Z2950 57),Z6610,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4381 u106 106),Z7667,(R (R Z809 u79 79) u96 96)⟩,⟨(R u32 Z1558 32),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2376,(R Z5834 u120 120),Z2376,Z2376⟩,⟨(R u64 (R u32 Z3271 32) 64),Z6829,(R u64 (R u32 Z3271 32) 64),(R u64 (R u32 Z3271 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3593,(R Z7075 u10 10),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1093,Z4726,Z1093,Z1093⟩,⟨(R u68 Z1854 68),Z5206,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2646,(R Z6154 u10 10),Z2646,Z2646⟩⟩,⟨⟨(R Z329 u79 79),Z3806,(R Z7254 u111 111),(R Z329 u79 79)⟩,⟨(R u121 Z1271 121),(R Z4869 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2026,Z5498,Z2026,Z2026⟩,⟨(R u117 Z2787 117),Z6418,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4106 u15 15) u79 79) u120 120),Z7464,(R u68 Z574 68)⟩,⟨Z1470,(R (R Z4946 u15 15) u79 79),Z1470,Z1470⟩,⟨Z2258,(R Z5755 u106 106),Z2258,Z2258⟩,⟨(R u57 Z3013 57),(R Z6690 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z897,Z4502,Z7721,Z897⟩,⟨(R u32 Z1609 32),(R (R (R Z5032 u15 15) u79 79) u120 120),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2413,(R Z5858 u120 120),Z2413,Z2413⟩,⟨Z3333,(R Z6878 u111 111),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3647,(R Z7110 u10 10),(R u68 Z164 68)⟩,⟨Z1123,(R (R (R (R Z4747 u15 15) u78 78) u79 79) u120 120),Z1123,Z1123⟩,⟨(R u117 Z1913 117),(R Z5308 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2706,Z6226,Z2706,Z2706⟩⟩,⟨⟨(R u68 Z365 68),Z3861,Z7339,(R u68 Z365 68)⟩,⟨Z1326,(R (R Z4890 u78 78) u120 120),Z1326,Z1326⟩,⟨Z2067,Z5574,Z2067,Z2067⟩,⟨(R u117 Z2846 117),(R Z6482 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z623 u15 15),Z4165,Z7502,(R Z623 u15 15)⟩,⟨(R u32 Z1502 32),(R (R Z4968 u15 15) u79 79),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2299,(R (R Z5779 u106 106) u120 120),Z2299,Z2299⟩,⟨(R Z3102 u123 123),(R Z6743 u10 10),(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨Z950,(R Z4564 u106 106),(R Z7812 u111 111),Z950⟩,⟨(R u64 (R u32 Z1626 32) 64),(R (R Z5048 u15 15) u79 79),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R u64 Z2466 64),Z5966,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3386,Z6944,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3477,(R Z7031 u111 111),(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),Z4637,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1763 u106 106),Z5087,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2507,Z6046,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z213 65),Z3729,(R Z7140 u10 10),(R u65 Z213 65)⟩,⟨Z1169,(R Z4823 u78 78),Z1169,Z1169⟩,⟨Z1964,(R Z5393 u120 120),Z1964,Z1964⟩,⟨(R u117 Z2737 117),Z6304,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z3993 u78 78),Z7411,(R u65 Z428 65)⟩,⟨Z1368,(R (R (R Z4911 u15 15) u79 79) u106 106),Z1368,Z1368⟩,⟨Z2150,Z5685,Z2150,Z2150⟩,⟨(R u57 Z2929 57),(R Z6560 u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z675 u10 10),Z4281,Z7648,(R Z675 u10 10)⟩,⟨Z1533,(R (R Z5001 u15 15) u79 79),Z1533,Z1533⟩,⟨Z2357,(R Z5811 u120 120),Z2357,Z2357⟩,⟨Z3211,(R Z6790 u111 111),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3539,(R Z7062 u10 10),(R u65 Z34 65)⟩,⟨(R u117 Z1058 117),Z4689,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1825 4),(R Z5168 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2602,(R Z6121 u10 10),Z2602,Z2602⟩⟩,⟨⟨(R Z276 u78 78),Z3776,(R Z7165 u10 10),(R Z276 u78 78)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z4856 u78 78),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z1990,Z5417,Z1990,Z1990⟩,⟨(R u53 Z2755 53),Z6362,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z535,(R (R Z4060 u15 15) u79 79),Z7440,Z535⟩,⟨Z1424,(R (R (R Z4933 u15 15) u79 79) u120 120),Z1424,Z1424⟩,⟨Z2230,Z5718,Z2230,Z2230⟩,⟨(R u57 Z2954 57),Z6630,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4409,(R Z7675 u111 111),(R u65 Z840 65)⟩,⟨Z1566,(R (R (R Z5018 u15 15) u79 79) u106 106),Z1566,Z1566⟩,⟨(R Z2395 u106 106),Z5842,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u64 Z3275 64),Z6840,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3613,(R (R Z7079 u10 10) u111 111),(R u4 Z144 4)⟩,⟨Z1101,(R (R (R Z4734 u15 15) u78 78) u79 79),Z1101,Z1101⟩,⟨(R u68 Z1862 68),Z5257,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2665 u123 123),(R Z6162 u10 10),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z334,Z3826,Z7294,Z334⟩,⟨(R u121 Z1279 121),(R Z4875 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2030,Z5507,Z2030,Z2030⟩,⟨(R u53 Z2807 53),Z6434,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4113 u15 15) u79 79),Z7472,(R u68 Z583 68)⟩,⟨Z1474,(R (R Z4950 u15 15) u79 79),Z1474,Z1474⟩,⟨Z2274,(R Z5759 u106 106),Z2274,Z2274⟩,⟨(R u64 Z3069 64),Z6719,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z908,Z4511,Z7749,Z908⟩,⟨(R u32 Z1614 32),(R (R Z5036 u15 15) u79 79),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2426 u15 15),Z5862,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3351,(R Z6889 u10 10),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3674,(R (R Z7115 u10 10) u111 111),(R u68 Z168 68)⟩,⟨Z1127,(R Z4752 u78 78),Z1127,Z1127⟩,⟨Z1925,Z5313,Z1925,Z1925⟩,⟨(R Z2715 u120 120),Z6246,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u68 Z372 68),Z3874,Z7348,(R u68 Z372 68)⟩,⟨Z1331,(R (R Z4894 u78 78) u120 120),Z1331,Z1331⟩,⟨(R Z2079 u120 120),Z5585,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z2869,Z6495,Z2869,Z2869⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4177,(R Z7528 u111 111),(R (R Z646 u78 78) u79 79)⟩,⟨Z1506,(R (R Z4973 u15 15) u79 79),Z1506,Z1506⟩,⟨Z2320,(R (R Z5784 u106 106) u120 120),Z2320,Z2320⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6752,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z964,(R (R Z4574 u106 106) u120 120),(R Z7824 u111 111),Z964⟩,⟨(R u65 Z1692 65),(R (R (R Z5052 u15 15) u79 79) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2470 64),Z5982,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3425,Z6975,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,(R Z7042 u10 10),(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),Z4656,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1787,Z5113,Z1787,Z1787⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6070,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z225,Z3735,(R Z7146 u10 10),Z225⟩,⟨Z1178,(R (R Z4839 u78 78) u106 106),Z1178,Z1178⟩,⟨Z1968,Z5398,Z1968,Z1968⟩,⟨(R u117 Z2741 117),Z6314,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4013 u78 78),Z7423,(R Z487 u78 78)⟩,⟨Z1375,(R (R Z4916 u15 15) u79 79),Z1375,Z1375⟩,⟨(R Z2160 u10 10),Z5692,(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R u121 Z2939 121),Z6578,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z758,Z4306,(R Z7657 u111 111),Z758⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5005 u15 15) u79 79),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2361,Z5816,Z2361,Z2361⟩,⟨(R (R Z3259 u123 123) u128 128),Z6814,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3568,(R Z7066 u10 10),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4696 u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1833 4),Z5177,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2611,(R Z6125 u10 10),Z2611,Z2611⟩⟩,⟨⟨Z291,Z3783,Z7190,Z291⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z4860 u78 78) u106 106),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2007,(R Z5468 u106 106),Z2007,Z2007⟩,⟨(R u53 Z2759 53),Z6378,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4080 u15 15) u79 79),Z7449,(R Z545 u79 79)⟩,⟨Z1436,(R (R Z4937 u15 15) u79 79),Z1436,Z1436⟩,⟨(R (R Z2240 u111 111) u123 123),Z5723,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u121 Z2974 121),Z6646,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z859,(R Z4474 u106 106),Z7691,Z859⟩,⟨Z1594,(R (R Z5022 u15 15) u79 79),Z1594,Z1594⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5848 u120 120),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u64 (R u32 Z3280 32) 64),Z6850,(R u64 (R u32 Z3280 32) 64),(R u64 (R u32 Z3280 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3632,(R Z7089 u10 10),(R u4 Z152 4)⟩,⟨Z1110,(R (R (R Z4739 u15 15) u78 78) u79 79),Z1110,Z1110⟩,⟨(R u53 Z1879 53),(R Z5275 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2670,Z6186,Z2670,Z2670⟩⟩,⟨⟨(R u4 Z341 4),Z3833,Z7298,(R u4 Z341 4)⟩,⟨Z1310,(R Z4880 u78 78),Z1310,Z1310⟩,⟨Z2044,Z5540,Z2044,Z2044⟩,⟨(R u53 Z2818 53),Z6454,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4120 u15 15) u79 79),Z7477,(R u68 Z590 68)⟩,⟨Z1485,(R (R Z4958 u15 15) u79 79),Z1485,Z1485⟩,⟨Z2287,(R Z5765 u106 106),Z2287,Z2287⟩,⟨Z3076,(R Z6734 u10 10),Z3076,Z3076⟩⟩,⟨⟨Z915,Z4528,Z7764,Z915⟩,⟨(R u32 Z1618 32),(R (R Z5040 u15 15) u79 79),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u64 Z2457 64),Z5867,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3357,(R (R Z6898 u10 10) u111 111),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3683,(R Z7122 u10 10),(R u68 Z172 68)⟩,⟨Z1135,(R Z4767 u78 78),Z1135,Z1135⟩,⟨Z1939,Z5333,Z1939,Z1939⟩,⟨(R u53 Z2722 53),Z6258,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3878,(R Z7359 u111 111),(R u68 Z379 68)⟩,⟨Z1337,(R (R Z4898 u78 78) u120 120),Z1337,Z1337⟩,⟨Z2083,Z5662,Z2083,Z2083⟩,⟨(R u64 Z2879 64),Z6510,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R Z650 u78 78),Z4186,Z7593,(R Z650 u78 78)⟩,⟨Z1510,(R (R Z4977 u15 15) u79 79),Z1510,Z1510⟩,⟨(R Z2345 u111 111),Z5789,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6768,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z969,(R Z4586 u106 106),(R Z7834 u111 111),Z969⟩,⟨Z1706,(R (R Z5056 u15 15) u79 79),Z1706,Z1706⟩,⟨(R u64 Z2474 64),Z5994,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3441,Z6995,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3505,(R Z7049 u10 10),(R u65 Z24 65)⟩,⟨(R u68 Z1016 68),Z4672,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1808,(R Z5149 u106 106),Z1808,Z1808⟩,⟨Z2560,Z6086,Z2560,Z2560⟩⟩,⟨⟨Z249,Z3741,(R Z7154 u10 10),Z249⟩,⟨(R u32 Z1184 32),(R (R Z4845 u78 78) u120 120),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1973,Z5405,Z1973,Z1973⟩,⟨(R u117 Z2745 117),Z6330,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4034 u78 78) u120 120),Z7427,(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1391 u123 123),(R (R Z4921 u15 15) u79 79),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2194,Z5701,Z2194,Z2194⟩,⟨(R u121 Z2944 121),(R Z6592 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4354 u120 120),Z7662,(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1553,(R (R Z5009 u15 15) u79 79),Z1553,Z1553⟩,⟨Z2365,Z5823,Z2365,Z2365⟩,⟨(R u64 Z3266 64),Z6821,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3575,(R Z7071 u10 10),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1077,(R Z4718 u120 120),Z1077,Z1077⟩,⟨(R u4 Z1838 4),(R Z5189 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2634,(R Z6138 u10 10),Z2634,Z2634⟩⟩,⟨⟨Z310,Z3789,Z7232,Z310⟩,⟨(R u57 Z1248 57),(R (R (R Z4864 u78 78) u106 106) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2016,Z5480,Z2016,Z2016⟩,⟨(R u53 Z2763 53),Z6394,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4094 u15 15) u79 79),Z7457,(R u4 Z555 4)⟩,⟨(R Z1445 u96 96),(R (R (R Z4942 u15 15) u79 79) u106 106),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2245,(R Z5739 u120 120),Z2245,Z2245⟩,⟨(R u121 Z2981 121),Z6666,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z885,Z4489,Z7699,Z885⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z5027 u15 15) u79 79),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2406,(R Z5853 u120 120),Z2406,Z2406⟩,⟨Z3319,Z6865,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3641,(R Z7101 u10 10),(R u68 Z160 68)⟩,⟨Z1117,(R (R (R Z4743 u15 15) u78 78) u79 79),Z1117,Z1117⟩,⟨(R u117 Z1905 117),(R Z5288 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2692,Z6210,Z2692,Z2692⟩⟩,⟨⟨(R u4 Z351 4),Z3840,(R Z7304 u111 111),(R u4 Z351 4)⟩,⟨Z1315,(R Z4884 u78 78),Z1315,Z1315⟩,⟨Z2056,Z5558,Z2056,Z2056⟩,⟨(R u53 Z2822 53),Z6466,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z618,Z4133,(R Z7483 u111 111),Z618⟩,⟨Z1498,(R (R Z4963 u15 15) u79 79),Z1498,Z1498⟩,⟨(R Z2292 u106 106),(R Z5772 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3098,(R Z6738 u10 10),Z3098,Z3098⟩⟩,⟨⟨Z938,Z4546,(R Z7784 u111 111),Z938⟩,⟨(R u64 (R u32 Z1622 32) 64),(R (R Z5044 u15 15) u79 79),(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨Z2461,Z5872,Z2461,Z2461⟩,⟨Z3380,Z6917,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3707,(R Z7128 u10 10),(R u1 Z176 1)⟩,⟨Z1155,(R Z4787 u78 78),Z1155,Z1155⟩,⟨Z1947,Z5361,Z1947,Z1947⟩,⟨(R u53 Z2727 53),Z6274,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u1 Z401 1),Z3882,Z7386,(R u1 Z401 1)⟩,⟨Z1341,(R Z4902 u78 78),Z1341,Z1341⟩,⟨(R u121 Z2121 121),(R (R Z5668 u106 106) u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2918 57),Z6519,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z656,(R Z4238 u120 120),Z7637,Z656⟩,⟨(R u32 Z1514 32),(R (R Z4993 u15 15) u79 79),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2349,Z5796,Z2349,Z2349⟩,⟨Z3183,(R Z6776 u111 111),Z3183,Z3183⟩⟩,⟨⟨(R u4 Z978 4),Z4597,(R Z7843 u111 111),(R u4 Z978 4)⟩,⟨Z1734,Z5065,Z1734,Z1734⟩,⟨Z2495,Z6010,Z2495,Z2495⟩,⟨Z3454,(R Z7006 u111 111),Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30532 ok30532)
