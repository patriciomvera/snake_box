import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s30643 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211601) (lf 90117) (lf 90117)) (node (lf 8486322024707362447494) (lf 138550545711156) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 109964384813188) (lf 738671709393289236) (lf 109964384813188) (lf 109964384813188)) (node (lf 1859755) (lf 1153022669206519822) (lf 1859755) (lf 1859755))) (node (node (lf 2885787659) (lf 3424633) (lf 2885787659) (lf 2885787659)) (node (lf 34637904994347) (lf 963872580610670650) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912724033677) (lf 101161713991712) (lf 114912724033677) (lf 114912724033677)) (node (lf 811059) (lf 7305739397988488773654) (lf 811059) (lf 811059))) (node (node (lf 7748434236364146507923) (lf 15436128358) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337380) (lf 112156897558604) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151126) (lf 1130506872911527992) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020088513050675216444) (lf 7674728330355460833316) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12617678988) (lf 9297942734051098345516) (lf 12617678988) (lf 12617678988)) (node (lf 1531963) (lf 137999715950628) (lf 1531963) (lf 1531963)) (node (lf 17114587355) (lf 17181728860) (lf 17114587355) (lf 17114587355)) (node (lf 3195163) (lf 855787289467928636) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335435) (lf 3227993) (lf 1335435) (lf 1335435)) (node (lf 11879653541) (lf 837769591484006454) (lf 11879653541) (lf 11879653541)) (node (lf 1646665) (lf 1022435872601735188) (lf 1646665) (lf 1646665)) (node (lf 16980517101) (lf 1153003977911222292) (lf 16980517101) (lf 16980517101))) (node (node (lf 9887797121270329483268) (lf 3506559) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 96218744414351) (lf 9372080998813587701818) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712209) (lf 1022408385884373028) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 828747000005984282) (lf 1728691) (lf 1728691))) (node (node (lf 14429905047) (lf 112159112151116) (lf 14429905047) (lf 14429905047)) (node (lf 9002857885867424759956) (lf 117654455763022) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076770979996205891734) (lf 140749837393976) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304358953151) (lf 1153024869840420902) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 999903581216882830) (lf 94564711514156) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 1548349) (lf 1022407284762116108) (lf 1548349) (lf 1548349)) (node (lf 1859779) (lf 936825693675978764) (lf 1859779) (lf 1859779)) (node (lf 3227943) (lf 1153030369411907652) (lf 3227943) (lf 3227943)))) (node (node (node (lf 319495) (lf 3375461) (lf 319495) (lf 319495)) (node (lf 6862972516324592599178) (lf 9371864823832450269238) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564335817) (lf 846759199962005526) (lf 14564335817) (lf 14564335817)) (node (lf 7449731119) (lf 7010591491709087449108) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973581) (lf 12080701492) (lf 1140973581) (lf 1140973581)) (node (lf 132503030849705) (lf 16912449614) (lf 132503030849705) (lf 132503030849705)) (node (lf 6107619411) (lf 828753597545512998) (lf 6107619411) (lf 6107619411)) (node (lf 8523817079) (lf 972878680487821344) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416393365) (lf 117654455762951) (lf 12416393365) (lf 12416393365)) (node (lf 105015777091751) (lf 139646433427534) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909905947) (lf 1022424880303865918) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260675) (lf 1153035865627951152) (lf 3260675) (lf 3260675))) (node (node (lf 55528894275619) (lf 126455514972206) (lf 55528894275619) (lf 55528894275619)) (node (lf 1564735) (lf 124803965747212) (lf 1564735) (lf 1564735)) (node (lf 7584145509) (lf 7674701295563557027852) (lf 7584145509) (lf 7584145509)) (lf 3408183))) (node (node (node (lf 1253511) (lf 3506539) (lf 1253511) (lf 1253511)) (node (lf 103915728511141) (lf 9371981917422762115126) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132458688525) (lf 846761398985261082) (lf 51132458688525) (lf 51132458688525)) (node (lf 141303419117745) (lf 1153035863748902932) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1204243) (lf 918836587491065914) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 16107044964) (lf 12148170915) (lf 12148170915)) (node (lf 12544308438262711205956) (lf 882802290632196144) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 8121147481) (lf 1153012775078117412) (lf 8121147481) (lf 8121147481))) (node (node (lf 12550627467) (lf 131950455947364) (lf 12550627467) (lf 12550627467)) (node (lf 31339772813353) (lf 1080983764853358682) (lf 31339772813353) (lf 31339772813353)) (node (lf 1567320846287716428) (lf 1022431477910601798) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 3326221) (lf 882806688208945208) (lf 3326221) (lf 3326221))) (node (node (lf 30239724199971) (lf 8043600170231632674868) (lf 30239724199971) (lf 30239724199971)) (node (lf 17114325167) (lf 882783598934523918) (lf 17114325167) (lf 17114325167)) (node (lf 909387) (lf 140747018076174) (lf 909387) (lf 909387)) (lf 3195205)))) (node (node (node (node (lf 155659) (lf 3375445) (lf 155659) (lf 155659)) (node (lf 3288670247) (lf 1135006070466002996) (lf 3288670247) (lf 3288670247)) (node (lf 56630687948871) (lf 792714904921833492) (lf 56630687948871) (lf 56630687948871)) (node (lf 9224444023323630321834) (lf 855762000700489742) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10403029131) (lf 3375485) (lf 10403029131) (lf 10403029131)) (node (lf 61026184060967) (lf 1144016568389845050) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062963875027697804) (lf 124807320944672) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007267) (lf 8191183113528157863958) (lf 2007267) (lf 2007267))) (node (node (lf 10182836929063844724740) (lf 16107233392) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973740181) (lf 1035940071327170636) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110881991) (lf 1022424879901212728) (lf 122610110881991) (lf 122610110881991)) (node (lf 9445872513900345131196) (lf 999889283538714660) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12819062927) (lf 102266124582956) (lf 12819062927) (lf 12819062927)) (node (lf 34638576115739) (lf 124807724097604) (lf 34638576115739) (lf 34638576115739)) (node (lf 17248805073) (lf 7674485122781442850828) (lf 17248805073) (lf 17248805073)) (node (lf 3211553) (lf 1153029269363392572) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597603) (lf 3391835) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 112162400469046) (lf 1400875) (lf 1400875)) (node (lf 598087) (lf 140752723279892) (lf 598087) (lf 598087)) (node (lf 16980484269) (lf 972858889278324756) (lf 16980484269) (lf 16980484269))) (node (node (lf 11611021453) (lf 918828890909671468) (lf 11611021453) (lf 11611021453)) (node (lf 131404458745999) (lf 13691027532) (lf 131404458745999) (lf 131404458745999)) (node (lf 12396716465226540187664) (lf 1022420480512458788) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8121131109) (lf 140747823874074) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214797335) (lf 112159246549068) (lf 2214797335) (lf 2214797335)) (node (lf 1499191) (lf 1035947767908483150) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 891816086956720188) (lf 8120901719) (lf 8120901719)) (node (lf 9445881521099734106302) (lf 8191246172719034187814) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 19327623184) (lf 8855473077860397006892) (lf 19327623184) (lf 19327623184)) (node (lf 68723570810925) (lf 828739303894351884) (lf 68723570810925) (lf 68723570810925)) (node (lf 64328745918533) (lf 7674584201973245181964) (lf 64328745918533) (lf 64328745918533)) (node (lf 3375405) (lf 1153040265016705092) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1368199) (lf 3424615) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 100063611830326) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107537483) (lf 1022425977131155478) (lf 6107537483) (lf 6107537483)) (node (lf 17114718439) (lf 828743701471100948) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214731789) (lf 98964972961844) (lf 2214731789) (lf 2214731789)) (node (lf 797232803100295312) (lf 126458199326806) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698569923) (lf 1022421580158320678) (lf 14698569923) (lf 14698569923)) (node (lf 8523800679) (lf 103360267517984) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269787) (lf 1080981567239487574) (lf 1269787) (lf 1269787)) (node (lf 135802102669463) (lf 1035945568885309526) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608357357961242) (lf 1022435875420307518) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3383707) (lf 7010609525898806263864) (lf 3383707) (lf 3383707))) (node (node (lf 88255274378863047984037892) (lf 139649654702126) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216672815) (lf 666610816820346894) (lf 69823216672815) (lf 69823216672815)) (node (lf 7584129065) (lf 1153035863212032012) (lf 7584129065) (lf 7584129065)) (lf 3309881))) (node (node (node (lf 1384581) (lf 3408241) (lf 1384581) (lf 1384581)) (node (lf 130304007577741) (lf 1144014369366933558) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132727140365) (lf 1022431474957811738) (lf 51132727140365) (lf 51132727140365)) (node (lf 9445818464107209818288) (lf 140747421220884) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 3422740499) (lf 13691297868) (lf 3422740499) (lf 3422740499)) (node (lf 12282388627) (lf 131956831289446) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262308438036) (lf 1022431476434206768) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 1024123) (lf 7674638258362913259556) (lf 1024123) (lf 1024123))) (node (node (lf 12550627467) (lf 138547525812324) (lf 12550627467) (lf 12550627467)) (node (lf 11511025036863824265240) (lf 9298194960918998990938) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 69825364451407) (lf 124807858061382) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260687) (lf 7969885253729721565240) (lf 3260687) (lf 3260687))) (node (node (lf 88859811120682653817520134) (lf 837768491972378676) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97322144410151951708749891) (lf 1022431474152505358) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 614443) (lf 7674593210272011567118) (lf 614443) (lf 614443)) (lf 3162439)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 98964100382772) (lf 3825541157) (lf 3825541157)) (node (lf 98531217821735768226848774) (lf 1022420479438716948) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7584194637) (lf 8191237152325639897102) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476787339) (lf 3473789) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 981886980059775034) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535523106831) (lf 124807857881120) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023651) (lf 7674701301061115166742) (lf 2023651) (lf 2023651))) (node (node (lf 1237015) (lf 1106040) (lf 1237015) (lf 1237015)) (node (lf 103916265447573) (lf 8855473095452583051340) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609976631447) (lf 1022431476971077688) (lf 122609976631447) (lf 122609976631447)) (node (lf 2089087) (lf 6936804525309719674918) (lf 2089087) (lf 2089087))) (node (node (lf 14966513807) (lf 119858310889516) (lf 14966513807) (lf 14966513807)) (node (lf 94905178124557991190806554) (lf 666609717308719116) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17181688024) (lf 6789068428839538032652) (lf 17181688024) (lf 17181688024)) (node (lf 3326241) (lf 972880879779774524) (lf 3326241) (lf 3326241)))) (node (node (node (lf 303109) (lf 3539291) (lf 303109) (lf 303109)) (node (lf 11745468587) (lf 12214632502) (lf 11745468587) (lf 11745468587)) (node (lf 5973352521) (lf 124804636344342) (lf 5973352521) (lf 5973352521)) (node (lf 8523751535) (lf 7674584206371291693076) (lf 8523751535) (lf 8523751535))) (node (node (lf 1171471) (lf 819750798618968110) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 138552156323916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027432081) (lf 1022425978070679588) (lf 14027432081) (lf 14027432081)) (node (lf 1024117) (lf 828759092217905184) (lf 1024117) (lf 1024117))) (node (node (lf 3825410069) (lf 126452763508814) (lf 3825410069) (lf 3825410069)) (node (lf 34638441930775) (lf 126450683117646) (lf 34638441930775) (lf 34638441930775)) (node (lf 12691900403601495359512) (lf 972880880249536572) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141304359002353) (lf 828759094633889840) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 2885984291) (lf 100067235512366) (lf 2885984291) (lf 2885984291)) (node (lf 12685107373) (lf 1022421578413490188) (lf 12685107373) (lf 12685107373)) (node (lf 6912794663) (lf 1153018271025725452) (lf 6912794663) (lf 6912794663)) (node (lf 3457327) (lf 140750776664134) (lf 3457327) (lf 3457327)))) (node (node (node (lf 335879) (lf 3228009) (lf 335879) (lf 335879)) (node (lf 90673421238059478307651620) (lf 963870383869182006) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980235) (lf 124804636835862) (lf 13758980235) (lf 13758980235)) (node (lf 7584211025) (lf 7674692292762348781588) (lf 7584211025) (lf 7584211025))) (node (node (lf 5436088337) (lf 12214902838) (lf 5436088337) (lf 5436088337)) (node (lf 1080961229026295952) (lf 139652339056726) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 5973368853) (lf 936839988602601510) (lf 5973368853) (lf 5973368853)) (node (lf 7986798647) (lf 999906875724562464) (lf 7986798647) (lf 7986798647))) (node (node (lf 1270064574753816586) (lf 119855693725786) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 135801968320663) (lf 8855473100950141190230) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126021967331868826) (lf 972885278296047684) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3260681) (lf 8191201146618365050936) (lf 3260681) (lf 3260681))) (node (node (lf 99517413531813) (lf 1135002771931119662) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325111) (lf 78071969611790) (lf 12819325111) (lf 12819325111)) (node (lf 13282160192310947151912) (lf 666610816350584846) (lf 13282160192310947151912) (lf 13282160192310947151912)) (lf 3440955))) (node (node (node (lf 1646737) (lf 3391859) (lf 1646737) (lf 1646737)) (node (lf 6936768500368374268044) (lf 119859250413626) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114947140) (lf 124804905271322) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 958563) (lf 972859988789952534) (lf 958563) (lf 958563))) (node (node (lf 10403094675) (lf 14630821978) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 16107110512) (lf 1482805) (lf 1482805)) (node (lf 52232775721031) (lf 96763667775536) (lf 52232775721031) (lf 52232775721031)) (node (lf 2072827) (lf 828752497564123172) (lf 2072827) (lf 2072827))) (node (node (lf 12684845205) (lf 1144040757645852677) (lf 12684845205) (lf 12684845205)) (node (lf 101717107974313) (lf 1144034160576233562) (lf 101717107974313) (lf 101717107974313)) (node (lf 1576329145188270158) (lf 124808529150032) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3277077) (lf 8191291218610912624696) (lf 3277077) (lf 3277077))) (node (node (lf 127005875314855) (lf 112162266251316) (lf 127005875314855) (lf 127005875314855)) (node (lf 13624729795) (lf 1022439170734014478) (lf 13624729795) (lf 13624729795)) (node (lf 2056429) (lf 792711605917188110) (lf 2056429) (lf 2056429)) (lf 3293511)))) (node (node (node (node (lf 1597573) (lf 3473751) (lf 1597573) (lf 1597573)) (node (lf 466985) (lf 9372026952319524274228) (lf 466985) (lf 466985)) (node (lf 1035937878814244998) (lf 1022425976996937748) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693613) (lf 140747018567694) (lf 7315693613) (lf 7315693613))) (node (node (lf 42334217707533) (lf 3383707) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015240155303) (lf 1144016568390025274) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364644900102929465414) (lf 6644531232) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056403) (lf 1153018271965249562) (lf 2056403) (lf 2056403))) (node (node (lf 12282175639) (lf 17046683653) (lf 12282175639) (lf 12282175639)) (node (lf 103915996881045) (lf 9372026965513663807564) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116066455) (lf 124806918537272) (lf 135804116066455) (lf 135804116066455)) (node (lf 14093884496544902398014) (lf 828753597075750950) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 122056126677134) (lf 11543707692) (lf 122056126677134) (lf 122056126677134)) (node (lf 9224227824150620029082) (lf 693631315072991244) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843875) (lf 6789077436038792790028) (lf 843875) (lf 843875)) (node (lf 3260709) (lf 1153040264614051902) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1351813) (lf 3244383) (lf 1351813) (lf 1351813)) (node (lf 12550791339) (lf 138550679928886) (lf 12550791339) (lf 12550791339)) (node (lf 14027399367) (lf 1022408384944848918) (lf 14027399367) (lf 14027399367)) (node (lf 7449927759) (lf 6936768486617095995412) (lf 7449927759) (lf 7449927759))) (node (node (lf 11745239183) (lf 819754097153851444) (lf 11745239183) (lf 11745239183)) (node (lf 11215841098488869093392) (lf 819278) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728595) (lf 90166598008868) (lf 1728595) (lf 1728595)) (node (lf 958517) (lf 846777889042399264) (lf 958517) (lf 958517))) (node (node (lf 5973155865) (lf 138547525812302) (lf 5973155865) (lf 5973155865)) (node (lf 93696104730989123407855654) (lf 126451891093582) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1794139) (lf 1022439173821022268) (lf 1794139) (lf 1794139)) (node (lf 141304291885296) (lf 855780692398161968) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 11476983971) (lf 11677581358) (lf 11476983971) (lf 11476983971)) (node (lf 139100905971885) (lf 1022425976460066828) (lf 139100905971885) (lf 139100905971885)) (node (lf 1108016365720846502) (lf 7674674273965792755724) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375413) (lf 140751984623704) (lf 3375413) (lf 3375413)))) (node (node (node (lf 598033) (lf 3359083) (lf 598033) (lf 598033)) (node (lf 103915728511147) (lf 1035927976699265078) (lf 103915728511147) (lf 103915728511147)) (node (lf 1679437) (lf 1022408385213284378) (lf 1679437) (lf 1679437)) (node (lf 141303419363505) (lf 855765299235373076) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14026940559) (lf 100064484425782) (lf 14026940559) (lf 14026940559)) (node (lf 3959857203) (lf 14630715482) (lf 3959857203) (lf 3959857203)) (node (lf 6241853509) (lf 124805710577702) (lf 6241853509) (lf 6241853509)) (node (lf 17114783927) (lf 122052099670048) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269899) (lf 1135026961791287386) (lf 1269899) (lf 1269899)) (node (lf 9076626847213796245654) (lf 9372026971011221946454) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241869901) (lf 999906876060319812) (lf 6241869901) (lf 6241869901)) (node (lf 3195149) (lf 855785090444673080) (lf 3195149) (lf 3195149))) (node (node (lf 810742502000967812) (lf 9298140893534214635566) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 17114325179) (lf 1022408384407977998) (lf 17114325179) (lf 17114325179)) (node (lf 1007725) (lf 6789095451536813932558) (lf 1007725) (lf 1007725)) (lf 3350935))) (node (node (node (lf 7379454317793767374980) (lf 3539315) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709974640019669132) (lf 12483231802) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114897932) (lf 91266109194272) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 974947) (lf 7674638250666331865110) (lf 974947) (lf 974947))) (node (node (lf 12013723795) (lf 1089636) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286613) (lf 17046683768) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232641470487) (lf 140749300523056) (lf 52232641470487) (lf 52232641470487)) (node (lf 2072701) (lf 1153024869706203172) (lf 2072701) (lf 2072701))) (node (node (lf 10335977612) (lf 139646903238776) (lf 10335977612) (lf 10335977612)) (node (lf 101717040857240) (lf 138546787582052) (lf 101717040857240) (lf 101717040857240)) (node (lf 17114587351) (lf 140751984681048) (lf 17114587351) (lf 17114587351)) (node (lf 3227927) (lf 1153040264211398712) (lf 3227927) (lf 3227927))) (node (node (lf 127005875364007) (lf 12080414772) (lf 127005875364007) (lf 127005875364007)) (node (lf 6778626117) (lf 693635713119502356) (lf 6778626117) (lf 6778626117)) (node (lf 2056431) (lf 7305739393590442262542) (lf 2056431) (lf 2056431)) (lf 3490125))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 139650057355316) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112163408068740) (lf 1022407285298987028) (lf 112163408068740) (lf 112163408068740)) (node (lf 2056395) (lf 846754801445732366) (lf 2056395) (lf 2056395))) (node (node (lf 5033271307) (lf 3449251) (lf 5033271307) (lf 5033271307)) (node (lf 26941189349391) (lf 102261292908602) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306155323533) (lf 124806918242336) (lf 130306155323533) (lf 130306155323533)) (node (lf 679987) (lf 7674674279463350894614) (lf 679987) (lf 679987))) (node (node (lf 1220629) (lf 15435874311) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 1144026463994495052) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511405016791359471638) (lf 855785090914435128) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 114852565098911132447113276) (lf 1153030367264423972) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10403111055) (lf 98967589650476) (lf 10403111055) (lf 10403111055)) (node (lf 34638710399003) (lf 138001058127928) (lf 34638710399003) (lf 34638710399003)) (node (lf 17114587351) (lf 17181925468) (lf 17114587351) (lf 17114587351)) (node (lf 3244315) (lf 1153025970828460092) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597579) (lf 3277145) (lf 1597579) (lf 1597579)) (node (lf 12416524453) (lf 8043618185729653817398) (lf 12416524453) (lf 12416524453)) (node (lf 4899528773) (lf 124804502618132) (lf 4899528773) (lf 4899528773)) (node (lf 16175177933) (lf 6789095454835348815892) (lf 16175177933) (lf 16175177933))) (node (node (lf 9731940491) (lf 3539327) (lf 9731940491) (lf 9731940491)) (node (lf 105015105904783) (lf 13690847308) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843434573) (lf 828752498033885220) (lf 62127843434573) (lf 62127843434573)) (node (lf 9224480056518695862450) (lf 8191183115727181119514) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7896026202252887867526) (lf 963882479503720524) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002839869819446395028) (lf 117655797940302) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061472918) (lf 855787289937690684) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304358887615) (lf 7674701309857208188966) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 158331889188880) (lf 981879283478380588) (lf 158331889188880) (lf 158331889188880)) (node (lf 33539064504365) (lf 747674510601535500) (lf 33539064504365) (lf 33539064504365)) (node (lf 1859747) (lf 140746883858444) (lf 1859747) (lf 1859747)) (node (lf 3260711) (lf 8191291225207982391364) (lf 3260711) (lf 3260711)))) (node (node (node (lf 581639) (lf 3424613) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 963870381587415094) (lf 1417261) (lf 1417261)) (node (lf 972891882211819716) (lf 882787996981035030) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16175194343) (lf 7231952420594004721684) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214731791) (lf 918833288956182580) (lf 2214731791) (lf 2214731791)) (node (lf 132503030849681) (lf 17046683726) (lf 132503030849681) (lf 132503030849681)) (node (lf 14698602707) (lf 1022418281623388198) (lf 14698602707) (lf 14698602707)) (node (lf 8121147495) (lf 101161244229664) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563877013) (lf 117656804687958) (lf 14563877013) (lf 14563877013)) (node (lf 105015777091735) (lf 1144052852273938510) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 1022425979815510078) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293443) (lf 1153040263674527792) (lf 3293443) (lf 3293443))) (node (node (lf 55528894308389) (lf 131953073193006) (lf 55528894308389) (lf 55528894308389)) (node (lf 34638576148527) (lf 1022439170599796748) (lf 34638576148527) (lf 34638576148527)) (node (lf 8121016421) (lf 1153025967607234572) (lf 8121016421) (lf 8121016421)) (lf 3424567))) (node (node (node (lf 1646727) (lf 3539307) (lf 1646727) (lf 1646727)) (node (lf 97318390243469) (lf 9298239977124063477814) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132727140421) (lf 1022420479841370138) (lf 51132727140421) (lf 51132727140421)) (node (lf 1153054011731837136) (lf 8191327227616722354196) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1543675923) (lf 102263507681338) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 983140) (lf 12148170899) (lf 12148170899)) (node (lf 12544200349672228290580) (lf 1022424879364341808) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 8121147449) (lf 6789194542823244169252) (lf 8121147449) (lf 8121147449))) (node (node (lf 14698373275) (lf 8926462052) (lf 14698373275) (lf 14698373275)) (node (lf 66524279136309) (lf 119854821310554) (lf 66524279136309) (lf 66524279136309)) (node (lf 1826911) (lf 972886377807675462) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 8191237175415384080440) (lf 3162383) (lf 3162383))) (node (node (lf 56628540203047) (lf 9371765743541136310324) (lf 56628540203047) (lf 56628540203047)) (node (lf 1144019321196298414) (lf 1022424877082640398) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 909355) (lf 6789140487533087719438) (lf 909355) (lf 909355)) (lf 3227973)))) (node (node (node (node (lf 286731) (lf 3424597) (lf 286731) (lf 286731)) (node (lf 3825541159) (lf 963869284357554228) (lf 3825541159) (lf 3825541159)) (node (lf 98530627489893313900199942) (lf 828743701940862996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941613) (lf 7305793436785970806798) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 3391869) (lf 11476770955) (lf 11476770955)) (node (lf 34637904994319) (lf 8043744288718243676218) (lf 34637904994319) (lf 34637904994319)) (node (lf 1062962225558880396) (lf 107758783856672) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007251) (lf 1153022669743390742) (lf 2007251) (lf 2007251))) (node (node (lf 12147925139) (lf 983045) (lf 12147925139) (lf 12147925139)) (node (lf 103915996995733) (lf 1080976068271964236) (lf 103915996995733) (lf 103915996995733)) (node (lf 122610110881943) (lf 891813887933464632) (lf 122610110881943) (lf 122610110881943)) (node (lf 1153060609606975676) (lf 140748494962724) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14966546575) (lf 112161729380396) (lf 14966546575) (lf 14966546575)) (node (lf 94905178124558541550665770) (lf 138003205611608) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17248755921) (lf 8190993956846249820172) (lf 17248755921) (lf 17248755921)) (node (lf 3244321) (lf 1153030368875036732) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 12214452278) (lf 3154485291) (lf 3154485291)) (node (lf 5436416069) (lf 693636812631130134) (lf 5436416069) (lf 5436416069)) (node (lf 15906480301) (lf 81370034733076) (lf 15906480301) (lf 15906480301))) (node (node (lf 13758505101) (lf 1080958477495304236) (lf 13758505101) (lf 13758505101)) (node (lf 8781505959783715651750) (lf 126457528238156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716465226405969936) (lf 1022421580024102948) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 991349) (lf 90166127788064) (lf 991349) (lf 991349))) (node (node (lf 3825410071) (lf 1035940073541779532) (lf 3825410071) (lf 3825410071)) (node (lf 34638441930803) (lf 1080983764853276750) (lf 34638441930803) (lf 34638441930803)) (node (lf 66526426882073) (lf 1022425979681292348) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445881521099733975230) (lf 140748629180454) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 158331889188880) (lf 1135001672419835948) (lf 158331889188880) (lf 158331889188880)) (node (lf 103916399665325) (lf 1022418279878557708) (lf 103916399665325) (lf 103916399665325)) (node (lf 107598678076771388835266596) (lf 1153011673955860492) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440941) (lf 999906875724759108) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1630343) (lf 3457383) (lf 1630343) (lf 1630343)) (node (lf 33538393350157) (lf 1135007169977630774) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107553867) (lf 1022431474689376278) (lf 6107553867) (lf 6107553867)) (node (lf 16040911023) (lf 8191183112428646236180) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473613) (lf 1144013269854748677) (lf 3288473613) (lf 3288473613)) (node (lf 1080961229026328744) (lf 131955757547606) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14698569875) (lf 882796793074057254) (lf 14698569875) (lf 14698569875)) (node (lf 8523800663) (lf 140750105313312) (lf 8523800663) (lf 8523800663))) (node (node (lf 50031738707987) (lf 117655797940229) (lf 50031738707987) (lf 50031738707987)) (node (lf 100617327796375) (lf 1080981565830103126) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584816600607743361050) (lf 891820485003231300) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178761) (lf 7674692312553558081592) (lf 3178761) (lf 3178761))) (node (node (lf 88255274414891845003001860) (lf 981880382318821422) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1432179320012849198) (lf 1022398488803180558) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 8121000009) (lf 140746884349964) (lf 8121000009) (lf 8121000009)) (lf 3326265))) (node (node (node (lf 1646725) (lf 3457393) (lf 1646725) (lf 1646725)) (node (lf 103915460010125) (lf 112162668904506) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162573) (lf 972862188551864346) (lf 59928820162573) (lf 59928820162573)) (node (lf 1153054011731607728) (lf 6789095455934860443670) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 5570224147) (lf 1089614) (lf 5570224147) (lf 5570224147)) (node (lf 12550824099) (lf 15436021862) (lf 12550824099) (lf 12550824099)) (node (lf 12544308438262711091220) (lf 936845487771353136) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 1040507) (lf 1153018272636338212) (lf 1040507) (lf 1040507))) (node (node (lf 14698111115) (lf 139646903238756) (lf 14698111115) (lf 14698111115)) (node (lf 94300641405253634983526424) (lf 9371981937213971415130) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 69825364418639) (lf 140750776721478) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326223) (lf 8191246182614638837816) (lf 3326223) (lf 3326223))) (node (node (lf 88859811120685952419553286) (lf 7896044232040197341236) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13356277955) (lf 1022435872199081998) (lf 13356277955) (lf 13356277955)) (node (lf 109412288176133264657432618) (lf 747675609643401230) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3211591)))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 1138821) (lf 1138821)) (node (lf 335909) (lf 1144013269855141940) (lf 335909) (lf 335909)) (node (lf 127008023060679) (lf 882786897469407252) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584194605) (lf 1153029266276384782) (lf 7584194605) (lf 7584194605))) (node (node (lf 13624270987) (lf 3506557) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 8855419042361449857082) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61029271347279) (lf 124808529051680) (lf 61029271347279) (lf 61029271347279)) (node (lf 2023635) (lf 999881586957320214) (lf 2023635) (lf 2023635))) (node (node (lf 10256632912558071889926) (lf 16912449541) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 134702859493557) (lf 1035940072535146572) (lf 134702859493557) (lf 134702859493557)) (node (lf 118211661586583) (lf 972878681226281016) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975227999) (lf 7010591501604692099110) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14966841495) (lf 11543543852) (lf 14966841495) (lf 14966841495)) (node (lf 105016045559963) (lf 1022398488668962828) (lf 105016045559963) (lf 105016045559963)) (node (lf 17181688016) (lf 7674512144379207122956) (lf 17181688016) (lf 17181688016)) (node (lf 3178789) (lf 1153040264479834172) (lf 3178789) (lf 3178789)))) (node (node (node (lf 565253) (lf 3342685) (lf 565253) (lf 565253)) (node (lf 11611234467) (lf 126456051843126) (lf 11611234467) (lf 11611234467)) (node (lf 663625) (lf 738672808904917014) (lf 663625) (lf 663625)) (node (lf 7584211023) (lf 738671708923527188) (lf 7584211023) (lf 7584211023))) (node (node (lf 9961448974183116652550) (lf 837765197128482862) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1450033) (lf 139651667968076) (lf 1450033) (lf 1450033)) (node (lf 16174948553) (lf 936838889090973732) (lf 16174948553) (lf 16174948553)) (node (lf 8389566517) (lf 936845484885409824) (lf 8389566517) (lf 8389566517))) (node (node (lf 5972893717) (lf 126452897726542) (lf 5972893717) (lf 5972893717)) (node (lf 31339772698647) (lf 131948912345166) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384969) (lf 103360737542204) (lf 14564384969) (lf 14564384969)) (node (lf 17249067261) (lf 1153022671488221232) (lf 17249067261) (lf 17249067261))) (node (node (lf 11208532131) (lf 819750794927980590) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021037) (lf 882782499422896140) (lf 139100906021037) (lf 139100906021037)) (node (lf 108203214782563297027211302) (lf 7010591487311040937996) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211569) (lf 140751447752784) (lf 3211569) (lf 3211569)))) (node (node (node (lf 598023) (lf 3260777) (lf 598023) (lf 598023)) (node (lf 90673421184014633310388236) (lf 9371909859828724056118) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14698504387) (lf 84669039378458) (lf 14698504387) (lf 14698504387)) (node (lf 7583965233) (lf 7969840197942238478356) (lf 7583965233) (lf 7583965233))) (node (node (lf 5436219409) (lf 918834388467810358) (lf 5436219409) (lf 5436219409)) (node (lf 1080961228892078224) (lf 14630551642) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6241804357) (lf 1022431475763118118) (lf 6241804357) (lf 6241804357)) (node (lf 7986667575) (lf 140750642249760) (lf 7986667575) (lf 7986667575))) (node (node (lf 1270064576834265106) (lf 1035947769988956250) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 7010591510958326464662) (lf 1035945570093285462) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126021967331803290) (lf 1022435875822960708) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293449) (lf 1153024871048380472) (lf 3293449) (lf 3293449))) (node (node (lf 6641602578041397330052) (lf 1144009971320078382) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140200551866551) (lf 124804099473422) (lf 140200551866551) (lf 140200551866551)) (node (lf 13282196221107966115880) (lf 1153002877996924942) (lf 13282196221107966115880) (lf 13282196221107966115880)) (lf 3473723))) (node (node (node (lf 1384601) (lf 3424627) (lf 1384601) (lf 1384601)) (node (lf 8707709976289488486564) (lf 12483067962) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827885064449117683724) (lf 140747823931418) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 958547) (lf 6936723451720333836310) (lf 958547) (lf 958547))) (node (node (lf 12013707411) (lf 14630469639) (lf 12013707411) (lf 12013707411)) (node (lf 33538661834773) (lf 138554572243056) (lf 33538661834773) (lf 33538661834773)) (node (lf 65427317923927) (lf 124806381666352) (lf 65427317923927) (lf 65427317923927)) (node (lf 2089211) (lf 8191183121224739258404) (lf 2089211) (lf 2089211))) (node (node (lf 12684845197) (lf 1144040758115811430) (lf 12684845197) (lf 12684845197)) (node (lf 101717107974297) (lf 9372081016405773746266) (lf 101717107974297) (lf 101717107974297)) (node (lf 14967070935) (lf 140752723771472) (lf 14967070935) (lf 14967070935)) (node (lf 3293461) (lf 1153035866164822072) (lf 3293461) (lf 3293461))) (node (node (lf 100617059360931) (lf 12080234548) (lf 100617059360931) (lf 100617059360931)) (node (lf 14161600707) (lf 140752723230734) (lf 14161600707) (lf 14161600707)) (node (lf 1941707) (lf 1153018271159943182) (lf 1941707) (lf 1941707)) (lf 3342663)))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 1138823) (lf 1138823)) (node (lf 11342766245) (lf 1135006070466347060) (lf 11342766245) (lf 11342766245)) (node (lf 8486466154191170060422) (lf 936830092997951508) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389501005) (lf 675621310113693716) (lf 8389501005) (lf 8389501005))) (node (node (lf 9887652990688889487364) (lf 3408255) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318524477583) (lf 9372026955618059157562) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364581849158054887438) (lf 15234465824) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2056371) (lf 6936804518712649908250) (lf 2056371) (lf 2056371))) (node (node (lf 14429659287) (lf 17046741118) (lf 14429659287) (lf 14429659287)) (node (lf 134702322458773) (lf 1135019264605880396) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571270) (lf 101163324899384) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14093884496544365527102) (lf 1153022670817132582) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 122058542629014) (lf 138550008840236) (lf 122058542629014) (lf 122058542629014)) (node (lf 9224227824150619963546) (lf 1022401787203895308) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 811075) (lf 6789095450437302304780) (lf 811075) (lf 811075)) (node (lf 3309861) (lf 999903577189875774) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1613957) (lf 3277151) (lf 1613957) (lf 1613957)) (node (lf 11745452171) (lf 139650191573046) (lf 11745452171) (lf 11745452171)) (node (lf 14564270279) (lf 792716004433461270) (lf 14564270279) (lf 14564270279)) (node (lf 7449927727) (lf 7674638249566820237332) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745222795) (lf 837768495663366196) (lf 11745222795) (lf 11745222795)) (node (lf 91882494582086001678942224) (lf 15435874382) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 712787) (lf 124805576359972) (lf 712787) (lf 712787)) (node (lf 16980549813) (lf 855785088431357984) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893333) (lf 139646903238734) (lf 10268893333) (lf 10268893333)) (node (lf 93696104730989123407855638) (lf 1144040757645852750) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52233044189211) (lf 140750105632828) (lf 52233044189211) (lf 52233044189211)) (node (lf 3162371) (lf 1153025970023153712) (lf 3162371) (lf 3162371))) (node (node (lf 12013854883) (lf 117659421818926) (lf 12013854883) (lf 12013854883)) (node (lf 16980091061) (lf 1022431474018287628) (lf 16980091061) (lf 16980091061)) (node (lf 1071983720075411622) (lf 8191183108030599725068) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3424565) (lf 140752387293276) (lf 3424565) (lf 3424565)))) (node (node (node (lf 335897) (lf 3391851) (lf 335897) (lf 335897)) (node (lf 97318390292621) (lf 1080963973644058678) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132727140427) (lf 792718203456716826) (lf 51132727140427) (lf 51132727140427)) (node (lf 132507191877809) (lf 7674728321559367811092) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879456909) (lf 1035927978779656246) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 138553095848026) (lf 3959873587) (lf 3959873587)) (node (lf 6241853461) (lf 1022439172344627238) (lf 6241853461) (lf 6241853461)) (node (lf 16577781975) (lf 17180622880) (lf 16577781975) (lf 16577781975))) (node (node (lf 1532059) (lf 1144034161046044762) (lf 1532059) (lf 1532059)) (node (lf 9076653869361651826838) (lf 1144031961552978006) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369947) (lf 1022439174357893188) (lf 8389369947) (lf 8389369947)) (node (lf 3244301) (lf 8191210153817619808312) (lf 3244301) (lf 3244301))) (node (node (lf 810742502202318980) (lf 100067638165556) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12819292335) (lf 828740403405979662) (lf 12819292335) (lf 12819292335)) (node (lf 893003) (lf 792711602964267022) (lf 893003) (lf 893003)) (lf 3547567))) (node (node (node (lf 1138699) (lf 3252619) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488437388) (lf 138550948364346) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082885) (lf 124805710135328) (lf 114912724082885) (lf 114912724082885)) (node (lf 974931) (lf 1153018271696814102) (lf 974931) (lf 974931))) (node (node (lf 14161207443) (lf 819207) (lf 14161207443) (lf 14161207443)) (node (lf 31339638464533) (lf 139654889193596) (lf 31339638464533) (lf 31339638464533)) (node (lf 65427317907527) (lf 140754334122032) (lf 65427317907527) (lf 65427317907527)) (node (lf 68726792364093) (lf 7674701308757696561188) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12617728148) (lf 139646433427463) (lf 12617728148) (lf 12617728148)) (node (lf 833265998702641304) (lf 1135033558257041510) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1827031) (lf 140752723837016) (lf 1827031) (lf 1827031)) (node (lf 3277079) (lf 999900278654992440) (lf 3277079) (lf 3277079))) (node (node (lf 6715398561535624495238) (lf 126455917625396) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681079912863791333380) (lf 1022401787740766228) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958091) (lf 7674674275065304383502) (lf 1958091) (lf 1958091)) (lf 3457359))))) (node (node (node (node (node (lf 90119) (lf 3260753) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 918833286741590068) (lf 1384489) (lf 1384489)) (node (lf 112163609419908) (lf 747678908648046612) (lf 112163609419908) (lf 112163609419908)) (node (lf 2056363) (lf 1153024868229808142) (lf 2056363) (lf 2056363))) (node (node (lf 1812062219) (lf 3187075) (lf 1812062219) (lf 1812062219)) (node (lf 34637904994343) (lf 102262635085882) (lf 34637904994343) (lf 34637904994343)) (node (lf 1062963875027697860) (lf 103360737280032) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 111830139851395718072385586) (lf 7969822184643240591382) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3556941843) (lf 15436144742) (lf 3556941843) (lf 3556941843)) (node (lf 93091568025196665124454420) (lf 981896877006602316) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038389123694614) (lf 1022421581366280248) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14020088509751603462204) (lf 1153035864822644772) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 12819062935) (lf 810742496161595436) (lf 12819062935) (lf 12819062935)) (node (lf 33539064487963) (lf 138001326563388) (lf 33539064487963) (lf 33539064487963)) (node (lf 14967054545) (lf 6789041407241773760524) (lf 14967054545) (lf 14967054545)) (node (lf 3277083) (lf 7969876248729490063420) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335443) (lf 3342681) (lf 1335443) (lf 1335443)) (node (lf 12416589993) (lf 837769594302578742) (lf 12416589993) (lf 12416589993)) (node (lf 5436416071) (lf 1022439171136667668) (lf 5436416071) (lf 5436416071)) (node (lf 16175177901) (lf 738671705165398036) (lf 16175177901) (lf 16175177901))) (node (node (lf 11610988683) (lf 783720902088310828) (lf 11610988683) (lf 11610988683)) (node (lf 105015105872015) (lf 117661435084876) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523155985) (lf 1022418281489170468) (lf 44535523155985) (lf 44535523155985)) (node (lf 2007157) (lf 1153022670011826202) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 981896877879017548) (lf 1253401) (lf 1253401)) (node (lf 9002857884217955877012) (lf 1135024762163740750) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 882808887701962812) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304358756543) (lf 855775194840023078) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 158331889188880) (lf 1035922479141126188) (lf 158331889188880) (lf 158331889188880)) (node (lf 68723570860085) (lf 1022408384273760268) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315693605) (lf 6493992581253686394892) (lf 7315693605) (lf 7315693605)) (node (lf 3309863) (lf 1153035866970128452) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1171591) (lf 3457381) (lf 1171591) (lf 1171591)) (node (lf 24741897609229) (lf 981884780365332534) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 1022424877619511318) (lf 1663051) (lf 1663051)) (node (lf 17114734831) (lf 7674674278363839266836) (lf 17114734831) (lf 17114734831))) (node (node (lf 3288473615) (lf 98964972798004) (lf 3288473615) (lf 3288473615)) (node (lf 132503030833321) (lf 119861129461846) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134467) (lf 846767996055027750) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 999900278654697504) (lf 8121147479) (lf 8121147479))) (node (node (lf 14564139161) (lf 1035945570965700694) (lf 14564139161) (lf 14564139161)) (node (lf 101717107859607) (lf 981902374564741206) (lf 101717107859607) (lf 101717107859607)) (node (lf 50033349713947) (lf 936853182742134846) (lf 50033349713947) (lf 50033349713947)) (node (lf 3416479) (lf 140749300269104) (lf 3416479) (lf 3416479))) (node (node (lf 55528894341157) (lf 11677925422) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216705591) (lf 140746884407308) (lf 69823216705591) (lf 69823216705591)) (node (lf 8121098343) (lf 8191237151226128269324) (lf 8121098343) (lf 8121098343)) (lf 3227961))) (node (node (node (lf 1187973) (lf 3285391) (lf 1187973) (lf 1187973)) (node (lf 103915728511117) (lf 9372026953419035902006) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388872717) (lf 882790196004290586) (lf 44535388872717) (lf 44535388872717)) (node (lf 1153054011731837104) (lf 1153040261795479572) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1812111379) (lf 1080966174076698682) (lf 1812111379) (lf 1812111379)) (node (lf 12550856883) (lf 16912449636) (lf 12550856883) (lf 12550856883)) (node (lf 12544308438262711205908) (lf 891809489886953520) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 8120901689) (lf 6936768495413189017636) (lf 8120901689) (lf 8120901689))) (node (node (lf 12550627475) (lf 8053882887) (lf 12550627475) (lf 12550627475)) (node (lf 66524279136297) (lf 1135026961187111002) (lf 66524279136297) (lf 66524279136297)) (node (lf 52232909938767) (lf 1022435875957178438) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211535) (lf 1153029269094957112) (lf 3211535) (lf 3211535))) (node (node (lf 88858040197222780681601030) (lf 102266661453876) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1597507) (lf 1022425976594284558) (lf 1597507) (lf 1597507)) (node (lf 811083) (lf 7674584203072756809742) (lf 811083) (lf 811083)) (lf 3293509)))) (node (node (node (node (lf 548875) (lf 3473749) (lf 548875) (lf 548875)) (node (lf 335911) (lf 9371909858729212428340) (lf 335911) (lf 335911)) (node (lf 98531217785703672605851654) (lf 1022418280415428628) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584194661) (lf 7674728318260832927758) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624254603) (lf 3416479) (lf 13624254603) (lf 13624254603)) (node (lf 34637770743823) (lf 9298122885732774887482) (lf 34637770743823) (lf 34637770743823)) (node (lf 1062963875027648652) (lf 124807723647008) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2007219) (lf 7010609507207108591638) (lf 2007219) (lf 2007219))) (node (node (lf 12147957909) (lf 1089656) (lf 12147957909) (lf 12147957909)) (node (lf 99517816152213) (lf 112158239916108) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 1022425979412856888) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153060609606910140) (lf 792724800056721446) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14966841499) (lf 11543363628) (lf 14966841499) (lf 14966841499)) (node (lf 94905178124558541550665754) (lf 16845135964) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140752388292816) (lf 1152999579327774732) (lf 140752388292816) (lf 140752388292816)) (node (lf 3277089) (lf 936852082760745020) (lf 3277089) (lf 3277089)))) (node (node (node (lf 106501) (lf 3473755) (lf 106501) (lf 106501)) (node (lf 3959791659) (lf 117659958689846) (lf 3959791659) (lf 3959791659)) (node (lf 5973286981) (lf 1022401787874983958) (lf 5973286981) (lf 5973286981)) (node (lf 1957999) (lf 140747420729364) (lf 1957999) (lf 1957999))) (node (node (lf 13758734477) (lf 94566926450732) (lf 13758734477) (lf 13758734477)) (node (lf 8781442908838841073806) (lf 131955086458956) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432137) (lf 882795693562429476) (lf 14027432137) (lf 14027432137)) (node (lf 8121131061) (lf 140748494503968) (lf 8121131061) (lf 8121131061))) (node (node (lf 5972893719) (lf 112159246712908) (lf 5972893719) (lf 5972893719)) (node (lf 31339772796967) (lf 119854821228622) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901705) (lf 936852083230507068) (lf 8120901705) (lf 8120901705)) (node (lf 9445881521099197104318) (lf 6936804530807277813808) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 158331889188880) (lf 98967723868206) (lf 158331889188880) (lf 158331889188880)) (node (lf 12685107381) (lf 846753702403866636) (lf 12685107381) (lf 12685107381)) (node (lf 1892455) (lf 7674593209172499939340) (lf 1892455) (lf 1892455)) (node (lf 3457325) (lf 140750642446404) (lf 3457325) (lf 3457325)))) (node (node (node (lf 139271) (lf 3178857) (lf 139271) (lf 139271)) (node (lf 33538124849165) (lf 1144014369366589494) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980291) (lf 972859989528608790) (lf 13758980291) (lf 13758980291)) (node (lf 17114718383) (lf 1153022669609173012) (lf 17114718383) (lf 17114718383))) (node (node (lf 5435957261) (lf 1144013269854748679) (lf 5435957261) (lf 5435957261)) (node (lf 8855234388183685070992) (lf 14362280022) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 981902380672499858) (lf 1022424878693253158) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8523800631) (lf 891820483057057824) (lf 8523800631) (lf 8523800631))) (node (node (lf 50031738707979) (lf 117656670634070) (lf 50031738707979) (lf 50031738707979)) (node (lf 105015642742935) (lf 117655798054998) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825607806998102042) (lf 1022425980218163268) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211529) (lf 7969840217733447778360) (lf 3211529) (lf 3211529))) (node (node (lf 99517145063587) (lf 1035923578652573742) (lf 99517145063587) (lf 99517145063587)) (node (lf 1432213954964668462) (lf 675618016075104270) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 8120999977) (lf 6789068429939049660430) (lf 8120999977) (lf 8120999977)) (lf 3359035))) (node (node (node (lf 1253521) (lf 3482023) (lf 1253521) (lf 1253521)) (node (lf 130303739076749) (lf 12482887738) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132458639373) (lf 1022435873004388378) (lf 51132458639373) (lf 51132458639373)) (node (lf 1153054011597390000) (lf 7305604289999667413014) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 3422773267) (lf 1105998) (lf 3422773267) (lf 3422773267)) (node (lf 12550824083) (lf 138553901154406) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 972874283179769904) (lf 1761367) (lf 1761367)) (node (lf 1007707) (lf 7231952429390097743908) (lf 1007707) (lf 1007707))) (node (node (lf 14698373275) (lf 1080990363466727526) (lf 14698373275) (lf 14698373275)) (node (lf 11511308765289750265880) (lf 9372026973210245202010) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1576312102422495310) (lf 1022435876628267088) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3178773) (lf 1153030368606601272) (lf 3178773) (lf 3178773))) (node (node (lf 100617059377319) (lf 8043618184630142189620) (lf 100617059377319) (lf 100617059377319)) (node (lf 13624713411) (lf 78071970103310) (lf 13624713411) (lf 13624713411)) (node (lf 1958125) (lf 1153012773601722382) (lf 1958125) (lf 1958125)) (lf 3227975)))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 1204357) (lf 1204357)) (node (lf 3825606697) (lf 8855473082258443518004) (lf 3825606697) (lf 3825606697)) (node (lf 127008023044291) (lf 1022424877485293588) (lf 127008023044291) (lf 127008023044291)) (node (lf 8389501029) (lf 1153030365788028942) (lf 8389501029) (lf 8389501029))) (node (node (lf 7453250302387237781643) (lf 3539325) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015240155307) (lf 981886981401952314) (lf 105015240155307) (lf 105015240155307)) (node (lf 52232238784527) (lf 118753900298272) (lf 52232238784527) (lf 52232238784527)) (node (lf 2023603) (lf 140747555438614) (lf 2023603) (lf 2023603))) (node (node (lf 10256777027746147745798) (lf 16912523388) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101716973625493) (lf 9371981929517390020684) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976533143) (lf 1022435875017654328) (lf 122609976533143) (lf 122609976533143)) (node (lf 14093884496544902529118) (lf 7231952430489609371686) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14966841487) (lf 126455380754476) (lf 14966841487) (lf 14966841487)) (node (lf 105015911276699) (lf 675616916563476492) (lf 105015911276699) (lf 105015911276699)) (node (lf 17181638864) (lf 8191020978444014092300) (lf 17181638864) (lf 17181638864)) (node (lf 3195173) (lf 140750105575484) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1155205) (lf 3162463) (lf 1155205) (lf 1155205)) (node (lf 12550774955) (lf 131953610063926) (lf 12550774955) (lf 12550774955)) (node (lf 729161) (lf 1022407285433204758) (lf 729161) (lf 729161)) (node (lf 7584210991) (lf 1153011674492731412) (lf 7584210991) (lf 7584210991))) (node (node (lf 9961593089371192508422) (lf 11678031918) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 62125695688749) (lf 14362001486) (lf 62125695688749) (lf 62125695688749)) (node (lf 16174948497) (lf 1022431475628900388) (lf 16174948497) (lf 16174948497)) (node (lf 958565) (lf 96763197653024) (lf 958565) (lf 958565))) (node (node (lf 3825475609) (lf 8926462030) (lf 3825475609) (lf 3825475609)) (node (lf 34638307680295) (lf 8053882958) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384921) (lf 124807186972732) (lf 14564384921) (lf 14564384921)) (node (lf 17249067249) (lf 846773493143404592) (lf 17249067249) (lf 17249067249))) (node (node (lf 11476967587) (lf 102266258800686) (lf 11476967587) (lf 11476967587)) (node (lf 16980091067) (lf 1022424876948422668) (lf 16980091067) (lf 16980091067)) (node (lf 135805189808295) (lf 7231952416195958210572) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260721) (lf 1153043564356943952) (lf 3260721) (lf 3260721)))) (node (node (node (lf 204817) (lf 3309929) (lf 204817) (lf 204817)) (node (lf 90673421238059478307651596) (lf 8486484158687564480566) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698504331) (lf 124804904779802) (lf 14698504331) (lf 14698504331)) (node (lf 13577312605488510795824) (lf 846758099980615700) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9731956877) (lf 100064484245558) (lf 9731956877) (lf 9731956877)) (node (lf 1466419) (lf 126458467762266) (lf 1466419) (lf 1466419)) (node (lf 6241804309) (lf 972868785621631014) (lf 6241804309) (lf 6241804309)) (node (lf 17114783975) (lf 114355383959584) (lf 17114783975) (lf 17114783975))) (node (node (lf 1270064576834265098) (lf 1080983766262743130) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 9076653869361651925158) (lf 9371981935014948159574) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126020317460381850) (lf 107758784053316) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326217) (lf 7674701319752812838968) (lf 3326217) (lf 3326217))) (node (node (lf 774711505958748292) (lf 8043744282121173909550) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12819325103) (lf 1022407284896333838) (lf 12819325103) (lf 12819325103)) (node (lf 909421) (lf 7305586271203111387150) (lf 909421) (lf 909421)) (lf 3522875))) (node (node (node (lf 1646745) (lf 3473779) (lf 1646745) (lf 1646745)) (node (lf 8707655931444491223180) (lf 126456320278586) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947084) (lf 90166597550112) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 958515) (lf 7674593214670058078230) (lf 958515) (lf 958515))) (node (node (lf 14161191059) (lf 14630838362) (lf 14161191059) (lf 14161191059)) (node (lf 29140480991253) (lf 139654083887216) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232775720983) (lf 140749300326448) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056411) (lf 7674692301558441803812) (lf 2056411) (lf 2056411))) (node (node (lf 12684796045) (lf 1144040757645852679) (lf 12684796045) (lf 12684796045)) (node (lf 833265998702641304) (lf 126451891093604) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 17114587355) (lf 118753900331096) (lf 17114587355) (lf 17114587355)) (node (lf 3162391) (lf 972878680756518968) (lf 3162391) (lf 3162391))) (node (node (lf 127005338427555) (lf 117659824472116) (lf 127005338427555) (lf 127005338427555)) (node (lf 8338874188302428700867) (lf 140754333843470) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941675) (lf 6936804512115580141582) (lf 1941675) (lf 1941675)) (lf 3375437)))) (node (node (node (node (lf 1204359) (lf 3178841) (lf 1204359) (lf 1204359)) (node (lf 11879653543) (lf 9372080995515052818484) (lf 11879653543) (lf 11879653543)) (node (lf 1035945575462789254) (lf 1022431474555158548) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8389500973) (lf 6789077440436839301140) (lf 8389500973) (lf 8389500973))) (node (node (lf 9887797105876965343236) (lf 3441023) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015240155279) (lf 1135009369001230394) (lf 105015240155279) (lf 105015240155279)) (node (lf 100949364644900102929465358) (lf 122052435230752) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1859795) (lf 7010591495007622332442) (lf 1859795) (lf 1859795))) (node (node (lf 12282159251) (lf 17046683655) (lf 12282159251) (lf 12282159251)) (node (lf 6936804533563976614036) (lf 1144026463994839116) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8191327264458147414166) (lf 999900278990553144) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 115457101795695841518534718) (lf 7010609516003201613862) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 122058542629006) (lf 139649520484396) (lf 122058542629006) (lf 122058542629006)) (node (lf 9224218816401005428890) (lf 76972457984012) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 811043) (lf 792710503452639244) (lf 811043) (lf 811043)) (node (lf 3162407) (lf 7674737355146901635140) (lf 3162407) (lf 3162407)))) (node (node (node (lf 122887) (lf 3318163) (lf 122887) (lf 122887)) (node (lf 12550758563) (lf 918834384776822838) (lf 12550758563) (lf 12550758563)) (node (lf 14027399365) (lf 828744801452490774) (lf 14027399365) (lf 14027399365)) (node (lf 8523735119) (lf 792714904452071444) (lf 8523735119) (lf 8523735119))) (node (node (lf 783705509597364358) (lf 12080685108) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11216124826914795094032) (lf 16107044942) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 745555) (lf 140748495020068) (lf 745555) (lf 745555)) (node (lf 16913440948) (lf 891813885987192864) (lf 16913440948) (lf 16913440948))) (node (node (lf 12416393367) (lf 139646433083399) (lf 12416393367) (lf 12416393367)) (node (lf 93696104730988573316399126) (lf 1144046255204073550) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51133398278171) (lf 140750105829436) (lf 51133398278171) (lf 51133398278171)) (node (lf 3195139) (lf 1153029268558086192) (lf 3195139) (lf 3195139))) (node (node (lf 8338730055520019054755) (lf 119858445107246) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16980091053) (lf 972854491970469900) (lf 16980091053) (lf 16980091053)) (node (lf 1108012517094375590) (lf 1153022669072302092) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3473717))) (node (node (node (lf 598057) (lf 3441003) (lf 598057) (lf 598057)) (node (lf 95119232770189) (lf 8855473083357955145782) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921869) (lf 828747000475746330) (lf 44535388921869) (lf 44535388921869)) (node (lf 141303419347153) (lf 8191237155624174780436) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14026940557) (lf 1080963975053443126) (lf 14026940557) (lf 14026940557)) (node (lf 12282405043) (lf 139652607492186) (lf 12282405043) (lf 12282405043)) (node (lf 5973254165) (lf 828759095103651888) (lf 5973254165) (lf 5973254165)) (node (lf 16577781943) (lf 140752387293216) (lf 16577781943) (lf 16577781943))) (node (node (lf 1794203) (lf 126452763508836) (lf 1794203) (lf 1794203)) (node (lf 9076653868811560468630) (lf 9372081014206750490710) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605901) (lf 140750642503748) (lf 68725718605901) (lf 68725718605901)) (node (lf 3260685) (lf 1153025970560024632) (lf 3260685) (lf 3260685))) (node (node (lf 1368103) (lf 7527091336166825705524) (lf 1368103) (lf 1368103)) (node (lf 140200551833775) (lf 1022418280012775438) (lf 140200551833775) (lf 140200551833775)) (node (lf 892971) (lf 828740400520101902) (lf 892971) (lf 892971)) (lf 3359043))) (node (node (node (lf 1006739467) (lf 3375481) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 139650460008506) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 96763667415072) (lf 114912724082829) (lf 114912724082829)) (node (lf 974899) (lf 6936804516513626652694) (lf 974899) (lf 974899))) (node (node (lf 12013756563) (lf 1106020) (lf 12013756563) (lf 12013756563)) (node (lf 33538661720085) (lf 963882476215320652) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232641372183) (lf 846777891659677752) (lf 52232641372183) (lf 52232641372183)) (node (lf 14020088513050675347548) (lf 855774095328395300) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12617728140) (lf 1144052852273938439) (lf 12617728140) (lf 12617728140)) (node (lf 101717040758936) (lf 9372081028500401651824) (lf 101717040758936) (lf 101717040758936)) (node (lf 2089183) (lf 124809468690524) (lf 2089183) (lf 2089183)) (node (lf 3326231) (lf 140749837140024) (lf 3326231) (lf 3326231))) (node (node (lf 8486285992611741450374) (lf 131953475846196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 918844288368394372) (lf 81370504495124) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1958059) (lf 828740402936217614) (lf 1958059) (lf 1958059)) (lf 3490127))))) (node (node (node (node (node (lf 155655) (lf 3342673) (lf 155655) (lf 155655)) (node (lf 2751782949) (lf 9371864822732938641460) (lf 2751782949) (lf 2751782949)) (node (lf 1630279) (lf 1022408384810631188) (lf 1630279) (lf 1630279)) (node (lf 1663147) (lf 7674701296663068655630) (lf 1663147) (lf 1663147))) (node (node (lf 9597722763) (lf 3219847) (lf 9597722763) (lf 9597722763)) (node (lf 26941189316623) (lf 1135009369000886330) (lf 26941189316623) (lf 26941189316623)) (node (lf 936861435992506508) (lf 124807186710560) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023669) (lf 828744800982728726) (lf 2023669) (lf 2023669))) (node (node (lf 3556974613) (lf 16107217008) (lf 3556974613) (lf 3556974613)) (node (lf 93091568025198314593222676) (lf 9371927886321861476428) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441748119) (lf 882806688678707256) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153060609606975724) (lf 8191327236412815376420) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14966546583) (lf 100067101294636) (lf 14966546583) (lf 14966546583)) (node (lf 33539064422427) (lf 138001863434308) (lf 33539064422427) (lf 33539064422427)) (node (lf 17248805081) (lf 7305550241306580729868) (lf 17248805081) (lf 17248805081)) (node (lf 3178785) (lf 882808887232200764) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (node (lf 828759099802173604) (lf 9371783759039157452854) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5973286983) (lf 140747421278228) (lf 5973286983) (lf 5973286983)) (node (lf 16980484301) (lf 828743699054985236) (lf 16980484301) (lf 16980484301))) (node (node (lf 13758472331) (lf 11543814188) (lf 13758472331) (lf 13758472331)) (node (lf 131403384938639) (lf 119860458373196) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396576851988690042896) (lf 846766896543399972) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8389599349) (lf 1153024869035114522) (lf 8389599349) (lf 8389599349))) (node (node (lf 1677910037) (lf 112159112331340) (lf 1677910037) (lf 1677910037)) (node (lf 9002857885867424645268) (lf 1144031961552699470) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777753) (lf 1022424880169648188) (lf 1777753) (lf 1777753)) (node (lf 9445881521099734106334) (lf 1153029267886997542) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 19327623192) (lf 1080958476085919788) (lf 19327623192) (lf 19327623192)) (node (lf 68723570860077) (lf 792710506875322380) (lf 68723570860077) (lf 68723570860077)) (node (lf 6778560549) (lf 6789140486433576091660) (lf 6778560549) (lf 6778560549)) (node (lf 3326247) (lf 8191327254005001420868) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1237127) (lf 3506533) (lf 1237127) (lf 1237127)) (node (lf 33538393350181) (lf 1035927976699084854) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302231115) (lf 891795196235792406) (lf 5302231115) (lf 5302231115)) (node (lf 16175194287) (lf 7969822183543728963604) (lf 16175194287) (lf 16175194287))) (node (node (lf 5435957263) (lf 1035926879268028468) (lf 5435957263) (lf 5435957263)) (node (lf 132503030833297) (lf 14362116182) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134419) (lf 1022420480646676518) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 140749836845088) (lf 8121147447) (lf 8121147447))) (node (node (lf 972878684850667668) (lf 1035945571099918422) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 135802102669479) (lf 9298140915524447191126) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357961290) (lf 1022431477373730878) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3514795) (lf 1153043562209460272) (lf 3514795) (lf 3514795))) (node (node (lf 88253503491431971867082756) (lf 138550143057966) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216705583) (lf 140752723214348) (lf 69823216705583) (lf 69823216705583)) (node (lf 8121098341) (lf 1153029266142167052) (lf 8121098341) (lf 8121098341)) (lf 3277113))) (node (node (node (lf 1253509) (lf 3375473) (lf 1253509) (lf 1253509)) (node (lf 130304812916909) (lf 1135007169977974838) (lf 130304812916909) (lf 130304812916909)) (node (lf 59929625501773) (lf 1022424877887946778) (lf 59929625501773) (lf 59929625501773)) (node (lf 1085498367919390896) (lf 999880487445692436) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1812127763) (lf 1144016568389681159) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 17046683748) (lf 12282388643) (lf 12282388643)) (node (lf 12544308436063285182484) (lf 936845486160740400) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 13872496543863466033208) (lf 7231916400593078714404) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14698111123) (lf 9060679780) (lf 14698111123) (lf 14698111123)) (node (lf 66524279136281) (lf 1035947769116541018) (lf 66524279136281) (lf 66524279136281)) (node (lf 69825364451415) (lf 108858295681094) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244303) (lf 7674737348549831868472) (lf 3244303) (lf 3244303))) (node (node (lf 88859811084653856798556166) (lf 7527109350565335220276) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4765294659) (lf 936826794463068174) (lf 4765294659) (lf 4765294659)) (node (lf 811051) (lf 1153011674090078222) (lf 811051) (lf 811051)) (lf 3342661)))) (node (node (node (node (lf 286739) (lf 3490133) (lf 286739) (lf 286739)) (node (lf 3288670245) (lf 1080962874132430900) (lf 3288670245) (lf 3288670245)) (node (lf 98531217821732469624815622) (lf 846758100450377748) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389533805) (lf 882783598464761870) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403045515) (lf 3441021) (lf 10403045515) (lf 10403045515)) (node (lf 34637770711055) (lf 9371909862027747311674) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232238784583) (lf 108858295500832) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056439) (lf 1153024868766679062) (lf 2056439) (lf 2056439))) (node (node (lf 810731505810817156) (lf 983047) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447589) (lf 1144026463994675276) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415255) (lf 936849884207251512) (lf 135804250415255) (lf 135804250415255)) (node (lf 1139548161054703804) (lf 1153018272770555942) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12819030159) (lf 117659287601196) (lf 12819030159) (lf 12819030159)) (node (lf 94905178115550791936065562) (lf 1022395190134030348) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14899937488) (lf 6051198665889813790732) (lf 14899937488) (lf 14899937488)) (node (lf 3293473) (lf 1153035866433257532) (lf 3293473) (lf 3293473)))) (node (node (node (lf 172037) (lf 3490139) (lf 172037) (lf 172037)) (node (lf 3959808043) (lf 119858981978166) (lf 3959808043) (lf 3959808043)) (node (lf 598085) (lf 82470016122902) (lf 598085) (lf 598085)) (node (lf 7584211047) (lf 6493992585651732906004) (lf 7584211047) (lf 7584211047))) (node (node (lf 7527046280383705464964) (lf 1135001673023848492) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715651726) (lf 13691191372) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16174948557) (lf 1022424878559035428) (lf 16174948557) (lf 16174948557)) (node (lf 8389566565) (lf 828753594659684384) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214797333) (lf 8926298190) (lf 2214797333) (lf 2214797333)) (node (lf 34638441930791) (lf 1135026961187029070) (lf 34638441930791) (lf 34638441930791)) (node (lf 8120901657) (lf 1022431477239513148) (lf 8120901657) (lf 8120901657)) (node (lf 9408965512754617893054) (lf 7231952435987167510576) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2617548835) (lf 7896017207143898185774) (lf 2617548835) (lf 2617548835)) (node (lf 139100906021045) (lf 1022420478901846028) (lf 139100906021045) (lf 139100906021045)) (node (lf 7986798663) (lf 7674638245168773726220) (lf 7986798663) (lf 7986798663)) (node (lf 3522861) (lf 1153043563551637572) (lf 3522861) (lf 3522861)))) (node (node (node (lf 204807) (lf 3211625) (lf 204807) (lf 204807)) (node (lf 59927477723149) (lf 8486466144289054965814) (lf 59927477723149) (lf 59927477723149)) (node (lf 14698520779) (lf 1022435872735952918) (lf 14698520779) (lf 14698520779)) (node (lf 1974385) (lf 7231970434992514236436) (lf 1974385) (lf 1974385))) (node (node (lf 3288604689) (lf 837769595174993974) (lf 3288604689) (lf 3288604689)) (node (lf 1080961229026328720) (lf 138552827412566) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6241853523) (lf 1022425978204897318) (lf 6241853523) (lf 6241853523)) (node (lf 7986798679) (lf 107758314094624) (lf 7986798679) (lf 7986798679))) (node (node (lf 1270046982567772170) (lf 1144031962022789206) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 135802505322647) (lf 1135024762163855446) (lf 135802505322647) (lf 135802505322647)) (node (lf 1126021967331868874) (lf 1022431477776384068) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227913) (lf 846777891189915704) (lf 3227913) (lf 3227913))) (node (node (lf 99517413499043) (lf 95665565319214) (lf 99517413499043) (lf 99517413499043)) (node (lf 105015911309487) (lf 1022399588314824718) (lf 105015911309487) (lf 105015911309487)) (node (lf 8121098281) (lf 7674512145478718750734) (lf 8121098281) (lf 8121098281)) (lf 3391803))) (node (node (node (lf 1384593) (lf 3359091) (lf 1384593) (lf 1384593)) (node (lf 130304812884109) (lf 117660227125306) (lf 130304812884109) (lf 130304812884109)) (node (lf 59929625468941) (lf 84669039869978) (lf 59929625468941) (lf 59929625468941)) (node (lf 974965) (lf 828744798566613014) (lf 974965) (lf 974965))) (node (node (lf 10134659219) (lf 14362386518) (lf 10134659219) (lf 10134659219)) (node (lf 6863008549520194945170) (lf 139653412798566) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48934106587159) (lf 1022435874480783408) (lf 48934106587159) (lf 48934106587159)) (node (lf 1007675) (lf 7674674287159932289060) (lf 1007675) (lf 1007675))) (node (node (lf 10403094669) (lf 126452897874022) (lf 10403094669) (lf 10403094669)) (node (lf 11511308765289616048152) (lf 1135026961187274842) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1576329145188302926) (lf 114355853819984) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3195157) (lf 936849883737489464) (lf 3195157) (lf 3195157))) (node (node (lf 127005338443943) (lf 9371783757939645825076) (lf 127005338443943) (lf 127005338443943)) (node (lf 14161584323) (lf 124804099964942) (lf 14161584323) (lf 14161584323)) (node (lf 1941731) (lf 7674638246268285353998) (lf 1941731) (lf 1941731)) (lf 3260743)))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (node (lf 401449) (lf 1035926878395613236) (lf 401449) (lf 401449)) (node (lf 963880284776317062) (lf 891794096724164628) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693645) (lf 1153040261392826382) (lf 7315693645) (lf 7315693645))) (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (node (lf 97318524510351) (lf 9298140900131284402234) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232104501263) (lf 124809065988128) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056419) (lf 828746997589868570) (lf 2056419) (lf 2056419))) (node (node (lf 10256777044238889312262) (lf 16912539772) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 134702591025301) (lf 1080976068808933452) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804653068439) (lf 101161714286648) (lf 135804653068439) (lf 135804653068439)) (node (lf 14093884496544902529086) (lf 7674674288259443916838) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 104463940632718) (lf 131952938975276) (lf 104463940632718) (lf 104463940632718)) (node (lf 9224227824150620029098) (lf 1022399588180606988) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 827491) (lf 6493929530858903093260) (lf 827491) (lf 827491)) (node (lf 3227941) (lf 1153043563014766652) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1220741) (lf 3211615) (lf 1220741) (lf 1220741)) (node (lf 11745452195) (lf 12214796342) (lf 11745452195) (lf 11745452195)) (node (lf 13490512069) (lf 747680008159674390) (lf 13490512069) (lf 13490512069)) (node (lf 8523735143) (lf 747678908178284564) (lf 8523735143) (lf 8523735143))) (node (node (lf 9961593105863934074886) (lf 981880385204600878) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 62125695672337) (lf 14630469710) (lf 62125695672337) (lf 62125695672337)) (node (lf 1080978823225868432) (lf 972867686110003236) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7852564533) (lf 140749299908640) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972959257) (lf 138547391594574) (lf 5972959257) (lf 5972959257)) (node (lf 34638307581975) (lf 138546787418190) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311374549144) (lf 999902478013808700) (lf 119311374549144) (lf 119311374549144)) (node (lf 17249050865) (lf 1153024870511509552) (lf 17249050865) (lf 17249050865))) (node (node (lf 12013838499) (lf 112161863598126) (lf 12013838499) (lf 12013838499)) (node (lf 12685058221) (lf 891789698677653516) (lf 12685058221) (lf 12685058221)) (node (lf 1108016365720846534) (lf 7305739392490930634764) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3309873) (lf 999917870841036888) (lf 3309873) (lf 3309873)))) (node (node (node (lf 335889) (lf 3342697) (lf 335889) (lf 335889)) (node (lf 90673421238057828838834188) (lf 981884782378696758) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 981896882577490058) (lf 1022407285701640218) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 141303419363537) (lf 1153024868632461332) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 11879456911) (lf 981884783251111990) (lf 11879456911) (lf 11879456911)) (node (lf 3691421747) (lf 131956025983066) (lf 3691421747) (lf 3691421747)) (node (lf 5570600981) (lf 1022435873809694758) (lf 5570600981) (lf 5570600981)) (node (lf 17114783959) (lf 999913472794427424) (lf 17114783959) (lf 17114783959))) (node (node (lf 1269907) (lf 119855693889626) (lf 1269907) (lf 1269907)) (node (lf 9076653869361651925142) (lf 1080981566367072342) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 124807723843652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178765) (lf 7969849224932702535736) (lf 3178765) (lf 3178765))) (node (node (lf 810740302977712260) (lf 8855419035764380090414) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 140200551866543) (lf 747675610113163278) (lf 140200551866543) (lf 140200551866543)) (node (lf 893027) (lf 1153003977508569102) (lf 893027) (lf 893027)) (lf 3162431))) (node (node (node (lf 1646761) (lf 3506547) (lf 1646761) (lf 1646761)) (node (lf 8707709976289488486540) (lf 131953878499386) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939107644646129676) (lf 124805575901216) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1007735) (lf 7231916392896497319958) (lf 1007735) (lf 1007735))) (node (node (lf 10403111059) (lf 819205) (lf 10403111059) (lf 10403111059)) (node (lf 33538930286629) (lf 16912449656) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106488855) (lf 140752723509296) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056379) (lf 846766896073637924) (lf 2056379) (lf 2056379))) (node (node (lf 103364428988556) (lf 1135039056419192944) (lf 103364428988556) (lf 103364428988556)) (node (lf 101717040857256) (lf 1135033558256894052) (lf 101717040857256) (lf 101717040857256)) (node (lf 1827035) (lf 124809066020952) (lf 1827035) (lf 1827035)) (node (lf 3211543) (lf 8191327247407931654200) (lf 3211543) (lf 3211543))) (node (node (lf 127005875298467) (lf 119858847760436) (lf 127005875298467) (lf 127005875298467)) (node (lf 1613893) (lf 675621314609987604) (lf 1613893) (lf 1613893)) (node (lf 1958115) (lf 7010591488410552565774) (lf 1958115) (lf 1958115)) (lf 3457357)))) (node (node (node (node (lf 1204363) (lf 3211609) (lf 1204363) (lf 1204363)) (node (lf 12416524455) (lf 102266795671606) (lf 12416524455) (lf 12416524455)) (node (lf 1035945575395639430) (lf 972858890016981012) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315497005) (lf 7969669061156398088212) (lf 7315497005) (lf 7315497005))) (node (node (lf 9887797121270128132100) (lf 3473791) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 131403519221903) (lf 1144016568390189114) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644899552838074382) (lf 17180680224) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1859763) (lf 7674674281662374150170) (lf 1859763) (lf 1859763))) (node (node (lf 14429642899) (lf 17046757502) (lf 14429642899) (lf 14429642899)) (node (lf 9002857885867424759972) (lf 9372081008709192351820) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571222) (lf 140749837197368) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304358953183) (lf 846767995585265702) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 122058542596238) (lf 981879282807193644) (lf 122058542596238) (lf 122058542596238)) (node (lf 9224227823600260169882) (lf 124803965255692) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892579) (lf 828739301008474124) (lf 1892579) (lf 1892579)) (node (lf 3211559) (lf 8191246189211708604484) (lf 3211559) (lf 3211559)))) (node (node (node (lf 188423) (lf 3514795) (lf 188423) (lf 188423)) (node (lf 12550758539) (lf 918834387595395126) (lf 12550758539) (lf 12550758539)) (node (lf 14564270277) (lf 1022418280549646358) (lf 14564270277) (lf 14564270277)) (node (lf 8523735087) (lf 1153018271562596372) (lf 8523735087) (lf 8523735087))) (node (node (lf 1187857) (lf 12080021511) (lf 1187857) (lf 1187857)) (node (lf 132503030849709) (lf 983118) (lf 132503030849709) (lf 132503030849709)) (node (lf 679955) (lf 140752723410980) (lf 679955) (lf 679955)) (node (lf 2023543) (lf 936849882931986464) (lf 2023543) (lf 2023543))) (node (node (lf 14563877015) (lf 117656670470230) (lf 14563877015) (lf 14563877015)) (node (lf 101717107957911) (lf 138546787582030) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398212635) (lf 140754334220348) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227907) (lf 1153030368069730352) (lf 3227907) (lf 3227907))) (node (node (lf 1351717) (lf 11677761582) (lf 1351717) (lf 1351717)) (node (lf 1135011022429913260) (lf 1022435872064864268) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9076870067985174806694) (lf 1153024868095590412) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522869))) (node (node (node (lf 79791760605869320014184452) (lf 3457387) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915460059277) (lf 1035927977907241014) (lf 103915460059277) (lf 103915460059277)) (node (lf 42336231399437) (lf 1022418280818081818) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057660081) (lf 1153029266679037972) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14027202705) (lf 12483338298) (lf 14027202705) (lf 14027202705)) (node (lf 12550840499) (lf 15435874404) (lf 12550840499) (lf 12550840499)) (node (lf 6241689621) (lf 846773493613166640) (lf 6241689621) (lf 6241689621)) (node (lf 16577650871) (lf 6789149506826970382372) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550627475) (lf 126452897726564) (lf 12550627475) (lf 12550627475)) (node (lf 1515577) (lf 1035947767908565082) (lf 1515577) (lf 1515577)) (node (lf 8389369933) (lf 140752723673156) (lf 8389369933) (lf 8389369933)) (node (lf 3293453) (lf 7969876246530466807864) (lf 3293453) (lf 3293453))) (node (node (lf 30239724216359) (lf 7896026217641687826484) (lf 30239724216359) (lf 30239724216359)) (node (lf 17114325175) (lf 846754801915494414) (lf 17114325175) (lf 17114325175)) (node (lf 909411) (lf 936826793187606542) (lf 909411) (lf 909411)) (lf 3178821))) (node (node (node (lf 1812045835) (lf 3408249) (lf 1812045835) (lf 1812045835)) (node (lf 26941189349415) (lf 9371864826031473524794) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306155323589) (lf 124806381305888) (lf 130306155323589) (lf 130306155323589)) (node (lf 811091) (lf 7010591492808599076886) (lf 811091) (lf 811091))) (node (node (lf 14161240211) (lf 15435874309) (lf 14161240211) (lf 14161240211)) (node (lf 64324987297813) (lf 981896874993238092) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151174) (lf 1022420481854636088) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14020088513050675347516) (lf 1153025969217847332) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 103364428988556) (lf 95669054717996) (lf 103364428988556) (lf 103364428988556)) (node (lf 101716906541208) (lf 137998642208788) (lf 101716906541208) (lf 101716906541208)) (node (lf 14967070935) (lf 17180680284) (lf 14967070935) (lf 14967070935)) (node (lf 3162395) (lf 1153043562746331192) (lf 3162395) (lf 3162395))) (node (node (lf 8486322021408760414342) (lf 12080578612) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 918844288368394372) (lf 124804502126612) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859787) (lf 8191183109130111352846) (lf 1859787) (lf 1859787)) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p30643 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21043dc88890b560c1426f8702a1ef1abc30a86ff8dd21bfa3d6c86d0f5943d601a803b095e1232879c44b1f951c0637487009faf08bc7eb425984b21822756c2fb1d5940763218664912f1bfc80e88968ff721b43fd47cd8ace1c523a4c7490f993e8624588e89e4f3c9c2d88fa0a1e31bbc11783c30715211601b803905be0eb419247bd908a21b43de4843806a00e415f823104e91eae42188830f5519a62fe866890e7220c25c88729fdf3fbc34250d1a1a2017a877c297053a0e7a876c05f21a20282875c06500d20b22712c037006a00e46c780c91c491ca632287289e2b17f413a4edf807200ec76f85a71e2943a632185b8a1cf160c84050e585ca0d52871c86d1089438686e84a8a1bf2014432878c8e9f21ec3a7805ea1bb201c0d287d90f2142e625490b900bd436e4218883111d436609e8078a1af0a640fe488d8a1214340cf4775910a1dd2438c88d10e21a1286ad0d513120e944c150d5874e0ea44f250d3834a430686087788edf221c3b750d1968e1d32867c78b0359404e07181148eb3404c3ac50cd896a01e2865cafb078e271a85fd0bf15f51f0e44187c2a1931adc863c88310e721cc342482190f62082862c7870ec722143b150c3834a2084860c87b0f1542fe53d83c5147142b64008b47910e1d62597cb2f0ace42b2597cb470ad62cba85ec12106b12c862b38569164142ee02f81c90f2a1d3285cc74f10f6200a85bc2c700f142d602282b0a16704bc0d2479790f61e5a858c0d900f142be0a28078a15b15a459250ab8c3a264a854c2bf214f191c15750a59f961ac42ed86fca147130c1f98416a12f1bd42a985510bf6425a850c15b1fa30ec47e8505b85da0bac82448318de6193482d47d58faa1f6c41850678dde0f148335085a10a1ca240bc883102d427e41f87fca13b037c03c509b8fb61f52425c86d1095409e37783c5204d225e44b87cd0e2f1bac38b867d071542667f68888a12f1a4c39750958be217b41ef8fbc8b6716642d950938d9218dc38a50918bfe1a742aa508f844a0dfa826c6f71f860e747e282eb05da4132846c14f21171e1c3bfc8850efd42263c687518ea2017a7e1c6f70c0e08f411f8fc2a10f1e2c3e2c87b0f891f2641e87c8a10b1a541cb50838c621c5242fc85f0bd542063228726a0ff191c155507d8dae1c9a825c6f70d420bac176904b0aad222e37b85510d420e7a3a2c745111541ee2518654a0f30b9481850778c4a12bc24447498e92222437f507584721822839c6f704720f5c326872f0d2a0e7a832c15b20c941c637b823907ae19341cb86950e5d41b6315906ca0df08d41d8906d815a09da413c899104d1c6e375871aa0d718f438d4fe38dee3f8a834c6450e59419e3668718a0571bdc172902aa0cb1bdc17283d107310b3e37b83d90e5d0b2e167806f0595148e36f812106b9147629186930a39418e31f86eb0d9a0f2438b50618dd61b2431b8716a0bf186c382c6b10e0941763988728a0b70f5c394505987ba1ca282bc59f0b4607f242cc74910b217aa82ac5eb1112226442c482f8c4a401413982bf03f91d1e3a3882ea0a7186c2ae90518ad21bac82786fd11121d2441388971fbd413e2b4844b0c7a1bac33786730e2a3fa42a34829911a20a2826c4552097114c015504988a2113401550478e2a3fa67f48828a08b212444e50438b42168c01550418d9615ac38a503f91221fde43687f6a07b189c386503b9116223443448679f92219a81cc4bd0ab2151a81bc631206b1bac38b503384720aba818c6df02420d5a817d01d112d21264418848852308ac15a829086f30de42f545b3881216ca816c5eb105a21b442f502b87a20e5a814c0ad04f1409e16d838aa04b12ec27f457f89861b7c2bf81210a491c563758714a047209c44c87f4a04305141bf501f904e407644c888885271bac38e901d05251ec643687b0a03b1ec4436889ea03703bc087501986da017c3e3875190ca1d4280bc3eb08310c9e01c821b0366075a18ec31d0d1a0c9a80ac12f01ca04240d3876f2027221c3c44155898615420a9c1550012054a07ac0c9034503ce07a80f30d45404616f8396a01f0b741ab4fbf8dba3efa806c439096d402e10b82191d61402601b814100f1401e0d981d487ff16841ff5005843a086c1394ecd885210bc76641b983720902801c43708721212800c6f7046a18227ffc049043e01e27fec44f0c113fee13282d28f2b221c3ca4ff9843601240d981fe9fef012410e82008fd322143f444ad895a01e27fac57d0b213fce7f8870311121d243e6886f0716179c3424ff18bae1774342838b1fdf21cc44187d082d71fe42f5874710c1059e0b3816b00553fb644c87cc9fd71bac16d86cd07223f6438b4fe98e8a226a7f3c12103413f067e085569fab165c35b86191fa93f96090851e9fc70e641cd868d0bea1c3a7f0c6f5089e15527efc6eb0c7a112c38a867b0a8d3f76359861d07521bfa7edc6eb0e321c6c33785d50dfd3f6644d87cf911a1f3a7ebc2d907153f560e285aa9fa71bac41388290e921d14444889b0dfa175438a4fd1846a0e6a7e7c763110a1ffa42dc5eb11360de6446885a86ef0de403983769f9b1a9c30d86fe9f971bb425e855b0a8d3f2644c88969f8f1d1c4504fc58aaa1a841ce4fc38aaa3f0626484cb00553efe2cf864b03f216fa7dec6d90e5d) (ReplayFast.packedGroup 6 0xb7c1cc4fe58c823f92305c60b0c11462e3598700a3131f74444518781a2422684481a2a26b130489a9058a30b0c043df8684910f193411c8886a307177c38a5181896e163a898c3b1226144e625d9138a2ff058c826517d889e45827f0c1631fc145ee11682d9071d45e63149177877a1c3a8bac4bb09c145ce36086a70bc145c644d87450df945be30a86af0df93f8e1da8fe2a2db08d4808516b839e09ca8b4c4bd1fa5459e227854ea2cb0fbc1fe51638daa192439351618c5602b4244515f8d72431a7e9c6b10ab617867e08fd30a8e226c2f0515d8fb6200a8adcfc90a8e17862f0871490270fe435a84bb09c220244099159a29213fa8abcf6d09ee3a2a8aad02f0dfd454e32585b6a2a3203c449514f87d6105a8a6c3f909c211c43fb880ca2971b148959149880e16da8a3c6a9098214a47fd51458c921b5421d85b6a287192436a85b6a283156c89fc61520a144f60a08374a27720a42a351398a5213fa89bc871113544d63a388609ff70fe47fd51338e8a21fa898c235073944be1d6839ca25b08941ba512b898214a47e584ff102e20aa894c20d0e9d449e11c8396857b1d343db82bc9ff715647fd8852a24b226c4148852a247407c3814fc190521d147e051218e7a1d92877c5f30e0d43b6326907ca1cf138486bc80f108d429630d86fca10b186c2ae9059203e1bf282ec6270e0d4166260855d207311242a35029897a404e22585469ff713847f9c80b10553fc62b984c30a9d3fae30a87029fcb08ac42f4fdf87d6106a429c44910a53f5e01690ec9f8b1ba47f94fc18dd24292417c049105d0a4e31f829291331bd47e045d98bb23fc2443c6f32109221637b8fc4910715a47ef4881878a3faa43dc6df1fc921e6379905890ef1bdc87748758dde3f5a437c03f202521b637990e690d7012486b42918c6a0a42432c62b2051218e379905c90a71bb481c485181b63fea084c02f0211072601881c8839700c40e541c78062071a1fdc03307f5027e016809e813700b404d409d805a0272050c02d0141045601f8114822f00fc08b4113807e044a059c03d016502d601e80b4816f00f405b41e78082079a0f4c04103d1079602081e483d701040f5440d80861032207c043081d102e021840a8823010c20847198dd61c623eec8990fb90fa644c83e890272264409401190ca00423d1c8650f451e6643287988ebb21943ae483f90ca214a3dac8650f691da64328768900b219440247ef90ca1fba39fc87b0e7d1fb643d88508fc721ec3f147a190f61e823bcc87b0ef11f6e43d87ec8f7f1f6c3df47af8fb61eba40dc83f1035203e41f880e8ff320fc3fc485f90da217a42bc86d10d520ce44188808f77220c3dd480b9106202a3ecc7d910651f9e3ec87e690ab1f6442b48258fb22092403c7d9100d1fce3ec87f2907b20f442a47b7907a1eda3d2c83d0f491e6e41e879a8e7b221c39e47e1910e1f823c0c8870f011cee442873a906b221441a47d7910a1f5a3cec8850f391a1643c868490c321dc342485d90ea1a123eec86f0d0917ae43185ea8eab21842f5475390ba17aa1f4c7dd07d1017e3aa805e8e9b1d4c02f474b8e9a017a3a0c74b00bd00463a080108e871d0c008473f8e7e004239ec73d0021447e1fc86170d6a11dc04b8279223b06fc2d5506b8dd641aa1c5c6ef07150e463778390871b1bbc1c6438f8dde0e3a37ec6e90df91c0e37487029f9b1ba47e6471d8dd61c722a6c6ed0a99151e37685468a931bb42a4454b8dda152a2d5c5970b554436025910ca20b168488247298de61ca2874c59f21d141be315906ea1eb188c87a50a38096428a7e8c6f71fa1428637b90a0a15308c485450698de641a2840c6f3210141f6379907ca03700dc80d50178096405a81ec6f12079410631e904082ab1bd40aa50118dee4042803c21b200d07ee02481fa83fb01240fe41ff809207fa101c0490405106e025841a883f012c20f44198096106220bc04b082d1076025841c8e571bcc395472d8de61cb2393c6f30e4d1cbe379872e9f7b1bcc7de4201809208020eac03903a9154e37a85528aa31bd42a8439f8dee0e7a2abc6f50aad153e37a854e8aab1bd42aa470b8de21c2a0dec5a303790fd62d083f4817b011405e45bf8b3e16fa091c047024502be01a80ae821f00dc08745bd8b3e16f22ddc59f0b7516e62cf85b88b6f167c2db41d38072074a0edc03903b5075e01c81d683b300e40ec43fd80760ff2201c03b0805100601d8400880b00ec20243978dee0e5a1ccc6f707310e6e37b839a873b1bdc1ce4fdd8dd23f72387c6f10e1d1c36378870c8e131bc438447078de21c1a885c6e922152dce3748b729087189442150918dea424282bc04920ad0ffe01d83fe9b57092c1238daa8e771cec008511b8126182288cc05f02121dbc3a6511795e6271c15a899aa22b106c2d083f30d45444e300823f047a1a8c263c4c5098e00aa04ac6010bfe02548215111804e007c22b510f803e13327e3c18102f6022405747fd8dd618f424e871d1f8e1ff2886c3f10831442e37686ef152d442630c81c504a1441e17283d10a452dce37686eb16e53f962bd8fe49d9f3b3c2d38eaaa20b10ec21f83f4a2072bb42048ace8e931ba43a451019f92210287fc22f21fb0f1c31f88978dd2225a80cc131203143ee2af88e0a1f31abc30a85970dd2)) (q (ReplayFast.packedGroup 6 0x4ad603f809aa467168c8fd4b578b3e2d5c9198b4ca5674acc60882f718054ace17c82fb1951478e1bb91e306f94ac6109820d19414abe219842f1a9d4ab606480d1177548863b79220a557010401e8bd8a553021c05e4de78ca6379a6f6c43b1bd94a9e3bd8114a54b217c3e9838e96a701bc036837e96a301d403b837e9693167c5a48b530b8e2d42951c5c115d528562e18a14a54303043a8529f819201fc921c09b21871d640d24dd38b46374a7efcc5f18ae0bec5fd4e178252045270ac6910d3a167c2d084190a41384e2f4854a9bdb167c2d085090835379e14382ba9baf155456c4bf5806e2fd26e9c22303ad2fd60788089208525963989080928318c43609034809f00fc0278dd68a3304fc2868122809f01046f680431c2a013c28c83451c0225042898e1717ea10dc4b24bf5808638541a889659c2625946f384dd0636374a4a0c0431c2a25042898e169283406c6e980431c2a1374709843700860d4470a4519808638545fa89411fbe374c0218e150a32143426e8e169fbf2fd40218e150a32143470b804f20360c6c18b8de71c020d4470989658dca169c4b24bf58086385428c850d1c2e10dc70984d91c3114660218e150a32385c5fa8075086e048c70980ef09ba374a5fac5191c2e2fd4091813b1ba6136c70c4bf5804e03bc6e984dd0802384a28cc0431c2a04fc029404f808638540278513827e1434029c43b0a6d013e0278de080a3144c28c86a2809f01440218e1517e62fd428c85130d4613b470b80411bda001c026804f00a61b94700924305e20c246e985b583561e241a5c76f0211014e026804f00a6430c29840519c2e01046f680431c2a01340278051069616d47ef8329068a3804372836d253b1f148674fdf97e62fd407c80431c2a048c03a813b1ba613744a0ce1306a30fac200434b9c2e01046f680431c2a2fd45f98fdf1c260d2c7fc8de70b4e2504294896486970d441a586a307e6107a94dc21f03fd406e09d901a83a706cc0e95299843a16f294bc62b04f14a5632f865b0c1106860238045034122668258898a527113c2a9489982da22641cf504b8d42412a44cc607047a08fc44c5291898215327e9c4bd0ad23f4a947c6cd20694a3611181da8f0b1da43c2528b90fa1b9a8c8d0590aba4642336d1550e2919ae33685ed0cd54a2631184af0cc54a1e80f854aa50b1bf480f9012a5070b5c36987dca50310e420e504b8aae115482547cd8d961f3293fc55b20a149f684d88a3206905562b98154a4f7088416452798ae6459a3d9c0cb0572026c5a387b2a4ef40d42f1838a89a31eec41990c70606134437352758db616da1cbc2e5072d49ce23884a10cc5217642f885ca3b7476c81a5271a1c620b2937c7f9108d49b62ba8726a4d71cdc82e52698ff61262933c6f30db2499616e86a2a4c708b41c55261836607ea92fc5730a3549767e49034a4b7044480752599f921c5292bc6b3074a1bfa433c8670e2944761fb911ca4ab1ac437e525387be048a928c28f03c9493e06181a281f7048c07cc0fb01f21a8a3b5c7f30ed512369208740890f12342f98486a49b034486e84a6a4970bac11e839ca49304241b487c90ee5491e2d881e6a48b03448675243827a087c1a2837aa4831dd4089523f805a03343a0523d8bea181c244523b862a043a3bec7f30ef91ede324872e85771d343db82baa38f01cc8e352398226003c0f252378c9a0f8439652358bda17ec24452338b822d4a918c795039148be214874ea45b01dc168522b8db21ccc39552298dba192c0fc85b8a44f18a4912c6bb0e1d0d6e23e84830c110d4e1ad869506a5488e06a91f281fb03f435141b7836e075a910c1090012026a90fc32903d14876286914ea4370d2419f86a28ebf1e6c3af52198f2e1d6c04d483b8ed220ea90bc515082d4856004809ca427072c908c1e9241f1e743c9520d8f361dca905c333035e07a2903c07d240d48265a38764a3a304248e88114a40f02d490387648f07039c0a881150ef21e0a903cb470139481634f869106b11c5e377920310be1f4c44f8716a40719e43409201a06a47fe7ec838aa3fb08d489883b105be0bac13b827923f708840eb51f9844607528fbd0d5140247d64cd83a314f547ce04380aea2e7159c8b951f193320e9c53c51ef8baa40d28f6c7dd10f947ae33e838aa3d3039c08951e7818a030c75951e5810a02d26edc0d1018e376a8f1c141064935966b285b119ad478630e86b10dfd477e8998700a3bb131c28f4fdf886e3f7a8edc833113947660d781c6a3af098c0ea51d58d1a0e728e2c2e52389474e08491d18ede1dda8e7c63f0e3947362fa839ca33f08e48cf483187ae08e44188695073d472e3538700a393185c8d051c780da0b428e2c3cf04720e7a8e1c44908ed47063608718910f0f5c44351bf83f20d728dec23507620e5a8ddc1bf060d46e6114839ca36f0b5c86351b58bd20e428d9c597218d46c61d28874a35f18fc38d51ad8d621c0243cc6d90c9a21e28d5c6c3218d46a617381fca34f08c413b51a5819202828d1c1c50601269e30a861d134d152625e8548a3430fe42d5519f875a40428cec3ad0731127e2258641093d466e37e902f0e3146662f28546a31f1acc30e918ea32f187437e51958d6642928c9c2d70d6646328c8c61b2245463e1d48702a31b166436890c68733) (ReplayFast.packedGroup 6 0x3d8426d84df1ebd390e72184d91c8d4f460568180a2db0eac8b6507b8c6641ea9e7c5c716f54f1e35a83f9278e4f2e25e93caa79b438c3fb911ea79711242a54f4d8b0e3d329e4c7dd10814f1e93885aaa78b17b49e1c5fb09090fb61f68402a78308941be5333a6660e729dfc18101b63f1a893c3cf224d4ef61ea9010a7771b1429486e6a773050c08753b78096105401553b580ee14da8dfc0530b6d3dde25084869eeb1b748df4d1b9a36345c3ee4f699eee3a1427e8f689ec33dd472484dd1ec14ece25e854aa763037c1694b7182da2d6e2bb888b9116181c2a94b4196e22d042b28b5aa75f056c1cd53ad8dda12f443853ab86fa0c8a9d4c15b274922660b685771131206e40d8504a74f056c8e253a585ca0f441cf513b84720f541cf4eff8f9a13042b3913b1135370e77f824d1b8545ae119916aa747192c2dc501184724042876c57921d94e86056817ca73f191c15f939d8c4a19929cdc23703e606f29ccc577272d412631284af015a219424481cf20914e5e9ca81670aa2154c265845500554e5626484530a9d4e4e22780ad0c56122a9c8c03900d200dc033837d06394e3e0e781bca71b056c9c5c2df2261447625780ad247a121c88e8864895b12c42565389821605ea952c6ef25494e1e1159108a70b191c11882bf0c4a0aac1938272a6db22242f1936ca70708c43128608a4f3130c93c51fb8c564a5c8fd8276a7030ea411582b51fba44243d7c7af112945568aa9034a19b12cc866537fa4ae42648d8526385b20e8c931537d887e14da42dc6eb10b545c63079170a6eb183c9ba52f3819a4bca04fc207013d4b6610692d8a5d30504974524982624922895c6c52255444e37b9112a22b012c88a527d8d9a49f29adc13926b54d2e21a934aa2eb1ac48ba530381ce4c0a2b7c0850add4cae360932aa6f704a40d252038bbe480a7fdc6b51ff540560179014a51f18c494752db82624b6a98bc0c7262d4b7e06392dea5cb031c97252dd825a4b7295fc207257d4b3e0a092cea6f304a494f52078182481a923c20d248d3f062ad8fc087d3166c1f453698daa4da29b3c0db26cd4d9609f9364a44b0eec9125335875e4cd28f9c0d523e54bde06a92f6a3b3081c8ec523b828248ea90bc439242d475e11091d6a3cf031c8f34ddb81a6376a4d3c60f134d21be093886e90db1b5c436486b843a21aa431c64510c521461128850a4c3086c930404f807a013a1a8c43706a14aa606a92a88f6f1b543db53438872443280bc437202d401e01c9006a4fb0f1493e902690b7166442d9060a2e345c494742e385c64d0a9bbd04920b6057c1ce5375a2aa4a3a9b9c4c10d8a431a8d3c2bf234d4dc61de870ca6df426c44a8700a6db3fb41c547d58faa0e3a9b5c5d50bba48029b4c5830f6d42be11290aea6cf088413182d2a6cb143c0915363a4960e7411c81faa6c310c40698740a6bf110429b535d8c4e1c3a9adc6e506d94d6603b807104c6475c01080aea6af1b6c2de535580ee01d40fd802502454d4e01f812d0e9d4d4603b80710592191c169534f841a169c968c1af0391446e06b80bd25a2446a9a6c495016d4d2e10c81390e9d4d263128666800700040018150a68f0a1c966478f8f361e3a3dac7b50f194d1606c80bc81ff037407f534385c200aa9a0c61b089215742385001a26240040b0c16102be410a8bac55f22e94cfe2238470a07740ec32a533d8b42167c34e86910a364cee21c8418a673030c86746778c9a19244e645eb8cf219dc2f5533787a2467299ad0110d764cce2fa870ea663228c38d512785ca449a997c5a108014cb63079256a6571a9c33653298c8616da993c42b07ce123c97c52f3a5e2123c97953258ea2208e411853081ff120405740fd81fe03f2991c469264301f4060809c84bb09743045305891e4c1298fc1af03c94c76019842b0ea1005600e80150286110403c531ba186027298cc43b00f14c5e04292dea62b04a497653138fe6017a988c45901394c3e3c681a484f7009c987427184e217d413d530f8a1a105a986c77d081d3f3e7e784a8a61710e420b5309828a0df241dc3eb086e0ff22b7c0c7092a14ec05a883b0add4c1e03f809ca5e7200c40087db168e4bcc982c42508154c0e09490d302294c0603e92ff818202d297ec43b082d4bee3c481aca05708d481552f989fa102a97bc3d525514bd636c872aa5e7003404e522f808648ba00dc013003601e2978c425091e129a910cb4724414bbe236809ca5db00fc84452eb87da0ff2974c10f06120c5c35152e7808600cc2119088811b022c0468608a5cb125405a52e381a2031c6ee52e1851e02ca0e9c21b03a54b7e24880b4a3e7120c8f952278d4e1bfa1dcc3b9244d0a7e14b829f0c114b7627b81148ebf037423e808d015d027e04f875f23b14b6e07282fb02114b1610592c4a5b3010421485b10e9a1e940f452d78252039c8698112a5ab081c0d781caa5a7033c84452d181220a5c05e514f886e453a967c31706fd4b3604280b2a567023c8214cff82b2410a606d2b3194a33fc17e8c0c97d3030c5f452cb8ca6324a8bbc6290d1245da964c2f902620422963c12701c6044a962c32f06d14b062e28ade962f167c96083f9162e4b0e2e08b12a583171c2e183f916214afe17e91d8a57b04dc0978c20a5770d140ff52b9807200d413c52b78192))) (q (q (ReplayFast.packedGroup 6 0x50a6a148706aa1340bc8b754f985b60e4200ec01d29f100462cd859d00223262a83c787034d49762ad91efa3de175c2ef925d0df954163189374aa07192436a93e0aa031eec18054ff8c864562a7ec2db29d14fa635593e8a8171b1c1b1940aa9f7183c37e54f980c2043aa7bc225201146262cb918922dd53d601d8035091553ce1e49496a9c7025c23a548b8296053400854298d16153a901c363078a0b6c36086ef2916480ca145149878a0b6c2a785550ac60524a718718a257111c8a484988353112c8954011802206a28ccc88f1112431c413919883531e340d3c1a700aa06a2a78c55f214a40bc82054ef827a048a267c4cf218d53b63189170a9d708bca674e139c260e42a74c22d074e531484c838aa75f08e41da93aea9cf128c68754e58dde08b49eac44727a9538e7ec8390a9c30d8c7be51ef8dd221c4863889b111e47baa6fc63d0e2953763609082a9b73fa43e654d98c621f323aac6190ea9535e1e38940a9ab190c36e9158a9a70b643609201878e18fc11792009fe713947f98546a9a31bac2cc863710b91c2635d83bb0e11533e320844710b150de2259436a99b18fc99554cb8c4a09d28f7d1ef0df950162cc9404a1fb0e9c116861d21f9532616c94c7845e0e3a8acc6c50a5212ec40b9158a98b0e9c8f0536f874a4dba895c4092255530e16c918924ad5306306885ea97f058c89854bd8abe42929a3c0c5268d5006173940088ab05740aa44538c0e114c22a92b9005552ee36b86a2a97318843988706a96f1f3ca268378a96b149421d910ca967158c8cd54b18c0e1552a57c039006e0c92a56c63d088e1c5aa55d1250e3152a61cf86950e5d4f9e3a290a4a23f1fdc87185970c2e4f9c88f54a7a08e214a7f3c3db1fcd52962b39146a4e7185c1fc84490c8a18844b2856310a620b43fb9272a947101421e86629cd339a47dc84dd1f5952860b6913aa93f15a481446858dd61a12a4ec3b520c9526e2038fbea8ef1bbc3e79476a933159c8b454978c7e40d2a4ac6dd21d1524e0b19292a92318c43079154a4bb4974444500f87b6403aa47c1c50c3216aaa46cfe92025522e3e8948a8d0b480c34290c72136522e44e9276a0c341849f6889aa407179c9015489a75a226aa43c19f0336521604780bca6df4dbc43a50758c8e41d299bc15b266d4e0e3239382898b147c28e84c50831520e9548198a9030874164547f82c64672916c071245951f6268888ea8f7189ca3cc3b50e193f0e0b18fc2a8ef51344385377876e4ddaa3ac58127e1496e25d85290d8a4eec1af925b0a014dde15f823120d940061db82df046a400443281cf26ed51ce1ef8fbca8e310f4202546f87be160c7de4725832e1c940cc51d381c6049c8e9546d84622192a35c2dd021a0dcc1905469887e10120b5c16b267d5036a068114a8c31b5c326858328c1519e1ec9454a8cb0f6485054638c9a51861f0872e9ff712f47fd544387be04842c1819e9a370b5c68d5413895e45f29f4c4bb27d106862bb85510d261a84a2183db0342504c1aa51a1a1b64682a2fc88f10664eeaa2ec5990c72112c42f51ab8b3246aa85ec6df2179516e04b817ca8b3202c35886e90b2e0fe486386e109c1515e36f91128a5f04f4847452d8a5a14bc844545582b64672a29c21721112c1e2af855b160d51462ff86a2a86b0b6c358943491330f4444c544f876e4e8294bc4bb252d51362f38681071550d625d9434a8971cec3ab5449822207741ae54478aca43caa22c5a707f5510e01a803702f115262ad8548a88310cc84453b38ab64eca897c2df225d50fe1fc933ea87b0f541cd543b8aca4932a0bc3f9282d503e2c7817b0a4e503aa1cc44710bd50de320885ea86b1b4c7e254338f461e32a18c049009616faa17c1e50f461dea3c7c78f039548c69188788a85b0524a0153d7897a4f5aa14c6c7285150ae2248474a8530b5c26850ada15a129aa13c3b122fd50961d6917ea84707dc9cb4479806600b423c540b85ae502aa10c0b5218b43140d2531b80fe032498d51d3a3a6044aa0fc0e50b6b04bc2da541d805e00cc274541b8ae220d43ff481b8d9e166422585650812206c3aa52978b324a5a3a1c7a50e854e6e173939aa833128c99f50d7a1ae16aaa0bc4e92386040c04b8176a82b0fe42cb84490ab218443fb885f0ca211c2a09c1f3273150461ed8f74a81f040c272540d80221dea937d26f23852186270880f10c1502e35587bb1066134418186e709b6345aa04c15d280f15dc2a854058c7221628e1c5592385500e2bd812103355006174802aa7771aac9dd53ed8d564fb29ffc401090d4ff60fc8354a7f705242a953f98c4e48929fbc0d126054fd606892d6a7e715dc9f8c15d25251f563ea9244a7df488c0bc528b9a364a2a94bc6cf218d425e0ae90969ebf02b47af9296a7db166436193ac84670b8411953eb8c921b542dc53e98a5213929f3c22910bd134635584d0a79710fc1fe52458ab24f2a7b0c74f24893d7e1db810d27a1390e7af8e431ec14f5e225854aa71f156422493d6a52f18ac2fe9235252e4ae40e884ac846708cc9c753e58be6181c13c50978aea425a9f1c64d07ba3ef29f0c1dd0b714f7e1ea919e9ffb188c7fe53c78ab24f1a8dbc6c7236d4f7636d90e8a7b701cc03682c8a7b3036c05753d7a05a4f2a9eac61f10bd4f4e11282c89ebf) (ReplayFast.packedGroup 6 0x52b432286210e623ee4a5c868712ca161433154e1a30a52b400885290e6a0ca456786210e120ddca7089f4a95b1aac8c2954b26ee1b1c16d86ef0e6635fc438887f295a54ce1dd9532aa9714a40088acb2367171c5635185899200448c284bb15a146168c280110d56132436382db0dde2b4429491b2a30b132400882db230a1aac36386ef15f6462457351858d561b1c19493f915a20ddc50185292309140e021803f0a0551de26c8e5e82d7111c0b551df8be61c3a8a4c06d096d004622a8010938342648784011a2920784008490390da2b5a008d14900222b5c8a4801110db171c56940118022078639a886c80231aac36384bd0dde0b6ca3b855b231255244478889218e209c2f293b3029a052c35586c70dde0b6c8c49549111e463486388330f86202c00891df09ca405464c4011a8c2166c355941d0d8e0b6c27681e126d20f04a9e801083c30b6c4e0890307861b940f055498dfa183c5705477897a1aaca3b9377a6ee2bcaaa2c22d0c262172a3bc5790dae1b1c16d87330e4e1cac2f683c10e1a1c247fa83a10a4e51dc43f94acaa8726dc15a898aaa6f27f44d682b5130553ce1b189aca95b1b1c373836327f727f42e389f8a6ef171c57251df8d8e0d8c1d291df0dcd4526264914915ba132494591d10d561b1c25e86ef05b646242648ae6a1e30b6c878528b8ab62bea8e8c4c915f546ce5738861156546161b1928aa2931aac26486c705b61bbc19491490c421cdc384870d07420ef456e8a03133a0ddc57384bd06c6347c0e29184a343171c573516b8b2e2b9a8a4c4c920f72b9c833c5c715e9340e0ae819891db038c8e84873845e0e2a342c61120f5132643986852a7e0f1436384c9206a18f44a08abc90e70f1436384c9206a1754a7989410d0a0b6c3558873229252b4a9b83a524ba26444de8ad713ee08c49bb8625057e2a9c13994bd037e468456948738d5613248338563078a1b1c81a85e310e64524a9b84c920ce158c1e286c7206a18f4a7989410d0a17cc4c68abd11da23ac4dc8d03057e45ac9cb4873a7f621ca8a4c6c709920f1490190349fe30afc9a44d03878a1b1c26490350c7a2b044f983a5295913267f886a90ce21a9468184c9113e1a14377935d13262aa4116954115713fc68d98d030992226c3e7889d078a1b1c16d93f9244a17b42f986212a8608b41c881491fe245242cb85c7275a2b5a8a4c2db078a22743e1953d113623dc5548ad3275a15640a6814b00213fc636382db0dde3fc48a484b90d26154c86391ab0ac6165c56f9159158d550e4cb94b38b8e264a8d9cd030992226c3e78685078a46cc2e394b32a7f188439b870ca967265c93189fca367264c93189f89a0713241dc84c90c521a1468186a50e1d340ea59853906520ddc44e88330f86226c1e287110d8e0b6c3778381236641849d683630b2e340c19c93bb158e2b7c1f181dd274552ce26486290d0a52cc3868ad30e6e171c56b54b3899218a4342870f099f1a2ca0444c991361d141e286c705b6550c353953709924974a5e899127e6262a264d5430d4e0b6c36383c52a7e4974353889b0e8a227c871868509922b4c30a85c7297a2b5c88e8aa6899352b4353889f10ae438c34286c70dea133c227939322fa52cc1fb84a1087a1bec99784010992452411485e310ca41b40df82b3252a16ac32a8ae0899f133c1af86a711361d1444f90e3113a1a1436382db0dde552455485970c2a45bc86384d3097616ac55281bf2a8a0c72aa4c6a711361d14a5e44cf8d4e226c3a2889d10661b1c16d86ef0dce52f45548597099e45baa9fd543295a0e94353889b0e8a1a141e286c705b64974a5e89f72a7e27c2aa2c1551fe205bc9f25543aa86226c36382db0d5655149d651b58f9e20a48da55478ad22b02aa1d543113a1b1c16d86ef159e1aac25d90c72a8b165c572554388aa2b6aaa0c63d27a952ce1e282db23de12e48a4854f0bba52ca3dac7b5034554fe056844f22fa4e4c21e840100520fbc8fd8229229154f6020803f067946d68da854caa7718f44e554398c3650e2a9cc5970c2e54d2a9bc3a7295954d6377863f045e217aa99c6bb0e15503635482db06c6071493183a32a021f420f0c6c706720cec37381e1025a5032440c6ef045a184c42f4873878a0b6c3778391110245243e885df10e54f0e31184af087e4f0c9445125a24a1c72a46d52b0ad25232a98c04702364332a92c4552a4954be21a874eaa5308c432382bf055552b636386a72a1549f6383862115c1480e31e8ac08d0b49f41d086ab2a521b1c16d83c50d0a12f456d84bb240628041db8acf24f22ac41d082db078a4dac4cd822d295a2b0293ec3bb0742480c1de83a1130608b493e863d13e546ce4fb89f9097a46caa96c56b158954ae31e85690e3954a6363950aa1df15442a9868b21dd549e31e856b0e39547631f951caa170b6c1e2936b0dfe542ca8642ad84620ab2a92c57702ba547c2c8814302f5548ea8f81450b2154862f985fb0cc94e8e36d93a2aa3f16449af8592aa3b18f44e8551b81e24ee22ddc6430b75104e36d8643082616daa8cc4af0b25545e80d819890c3165c1fc8860aa2b056405d819ca9c7503c0be84a129c5544e053815902f9114605384510911544609d8122aa1f08d4164550da6d6455292ec4bd24b9542e44485e31fda409a93ac64b24e9)) (q (ReplayFast.packedGroup 6 0x144c7df5001a0c640d451883c7266e29ca0d4d56b03522b9a7afcf5f200106a6ab08adf03521914ab641a98d0e55c4569956f0e4e158c2bc8ab903522b1aab8c68724da55be39a956ca0eb188c83a556d8b8a2b82ab3d56714e555ae55c95610d823f4c345940915a555a60088a74aacf004451855658c7a15a438a543d889650f2ab1c57d25e9558635d8ae4aabf21b456c540d8e7228a4a068a2eaabb17142e08b78aab7091423b527190a649c48e455578876106aa56c219211150f631e8efea81f18c477f50838d96420a97ac3df25e942162b29084a2cf15dc8b3540b8d821c529f3c71b1f82226a91cd02f26e11de63bc87a1247147f603e80b2a26b0c3c877c26103a541b60649088a0cf06bc96c4fc3876245aa68dc0db05a5247e31184af0ccd06de0088a7d02b6004453e81b715f60ed4573891f073a1a34387862120cd247e0db8afb002229f41da8ae70bea1c342e388858e6e2bd23e0cfc3110906de0088a7d0f822b7448f891b284a004453e87c115ba058c0db8ab30d4e41b41d0815515a23f34444855f295a346a836c163123e246c82647c18f8241b450182d721de0ca41bb81b71566157435386e90d8e345c7bd857b226a2b423e0c01114fa2b0c8fe89c920da280c16b90ef06520ddc0db8ab30aba1a9c36385630aca2b44a05899d0762556485086950d420bb41e0940f02220cec9f387c0a81f056c0cc851f25ee14d40878176a8171574223861b0dd2463c4488d171fc947f68368a0305ae43bc0db8ab30aba1a9c0088a7d23fa0ec44ce950115cd47f60088a7d22d708e40ad943ca0db06dc5598ac3002229f41d6906d277a0b7c223861b0dd22724aac899d22d63f92836c1b715661574353889121492196311913b0d3e416c83a41b7836e267430e86a7123e246c0088a7d20da2b748bf88650742223c37f506d8ab62b0c0db899d0d4e465c447886515ba112c44488271016224437c801114fa12f481493b30ac6052468d83ad05be503c25787392aad346e363832906ee43bc68d8a0290cb1ba448f891b002229f4194917f284a0e841bb940b140506de0088a7d123e246c5739067015a18ac8fe815f076208d48368865044241240db9558aa03463c1d481c52a02223aaacc15b2261555e1218af50c1e1ba4aab844b13920b2c15a8cf51fc9555e2259556a02713042b29012aaaf4ecc0a4913aaaab0afc13a554fa1a24adaa93c565232152b625c952687ff0ffca56554d8892217aa93c4c128122b72a73c3a5140541d637b9074a88b10bca224ffd8dea3ff29a6c0c726994d6e10c935aa97b1b2ca9351c98d6a47229b8c6b12979477e3999370910b0ed40b1839d0d1a477c442448d80821232a56d2eb2705517e31186649fe3191c7f85429a90e035c0cf53718aea4dc438394290d0e17ec93653718aea17b42f9926d265b1a4c2a752378afa48da83ec57920f947468c68752a30b0f0483450ef86c6280a7e5c15d0aee43ba6b7c62926e1240e25e855b23321c0c2eb85db218e20ac7e54863895e48d49444365895e4a24335864727b5004600884bb10c6474448183650d561b1c16d86ef06520ddc8c2932d13e227e42ac89f70aea170c6b7401180220d9448191d110c627d41b18329230a0ddc5528559158a2b1c2ba83f9272a100c7b2486390c612ec8e889030d561b1c16d86ef0652517c1b193bb10fe21c41bb8d1ea8bf46148e8890313f2171c43089fc90c746141b2801110c6156ca3a8ac490c746148e889030022218c4fa540d8aea459a431cacf207a41741de8ac70d0e263c2e3940d15960f0443153778bae495a996c3632776347c8f651d180220d948e8945f295a240c39a93770abe27c49968aaca6ef4ddca2f54ad954a157ca56545f92060ca41bb91d106ca004435584c90d8e0b6c3778ab315a2280c2af84bb0a520d8c57d93bb0e6e21fc57a88711a262b0c2c594e6a3a34614a3a91850e6a240c1b2801123a2156c4fb8ac5265a2b5a8e8d1850e66240c194837700221aac36382db0dde52b456d8a0109760d8c9dd887f0afa21c48e88d1ca65b0d8ca2f932ca30b240c00886ab09921b1c16d86ef15a2280c25d8363277621fc8b58870920746141b2954d2a9e157c2ad8903154e15d48b18aab0b862aa2481d47510c2240aaa7c3652a9a157c8c287352a9e554e55695518b8e2aa2aa7d1850e6a0d94aa694751207156c481554daa9a54cc8c2954f15b615d48b18aed0b862b92aa7c3650ab22ac42be91632a322bb42e28af2aa9b46149bbc7350e664ddaaa5c5f302ba154a8e8c565158146161b284c923a2157caa59184a3a35534a9991d0aa9b13248c283652a922bec2af954ba7e62acaaa4c73720f54616264836515ba156c2ac8afb27f22aca8a4c07522910d961b284bb097a00445629549230a15d48b18ac90b862b1aaa4c365097600448c291b312c952b63998ace9adf458c4fd48618c8a4a22281c7330e6a2bca1b2c6ab10c21b1c37782db231246141b2888f214a5524322873525122aa21b2c6ab10c252b436386ef05b64624008880b102e20cc863941d09c21b9c217836706ca2b1c2818d7f1aea162c6b79187193152b6355886105b61b1c0088529295953862be87b6a95b1bbc8c48ac692cb1cd4565486192ca53848c294ad0c8a1aac36382db0dde1cd49448ab110c22b924b2d4e1230a) (q (ReplayFast.packedGroup 6 0x1b042ad950920690c6e1e494ec862f3f24831431384ae032c12841ef879e3c7c360891703de1c5431e91690d16459c55b41ef8d160f3c78f81a9122e226c3a291670b8e07bc3609169145e43dc1d0933711ea29c41d38ad711e241244c8429390f62b12129ca2f20622b120f7cf1f0352171c34583cf22ce07bc48b8f1f0d8245a40d485c30d0e094c38a889d15aa2b5ca7f8ac484a71a2c1e791671e3e245c360916904a507be0f783130d160f3c8b38f1f0992245c36091690d4a06a430a831723360f24149431783de0c5c189835f0af61a2c1e791671e3e132448b86c122d21a9418d86e710fa3f24831829286371a2c343852709b2136c28d83511cb90a4e53893bd137907be34583cf22ce3c7c48b86c122d207bc43e8fc90e2a094e31e8ab683df15ec34583cf22ce3c7c48b86c122d21a940d485c30c2a1a1c77986e703de0fdc1a894170222094c31f83c920c64cac44f889d0742438c40587c30b5606fc18e810309ce1a0c19e81dd0b7a2b52129cad524ea26f20f7cf1f06ce06a42e685cb0b8e15ec48b8615079e116436086eb0d4a3b442d381ef1e0e0c6c73184df09ae0caa0f7c033079e1a940d48f1f122e170c36091690d16459c47983670af611642cb86870a6614d476e80bf065a3b5c25080c701a6033412984d3090e0a4c01a81ee865b02fc01983cf0d4a06a478f89170b861b048b4868b22ce23cc1b385970d0e4b4c06180c904a6134c26f8e25052607be56a8ad711ea26f487481ef00f10a4e37583c920c60a4c44e832d218d094e34583cf22ce3c7c26489170d8245a435281a90c2a45bc8cd889111120f043d68fc90e2a178c31e8253133e45b45384edd8e9e1e2c40181ab09563b5e76b858b1db93b467d38faf0b163b447d180d121ba12aa779cf1f0d161a1c293851b06a21b94779432ba3120cac8cd4ef383523d8c26e85a71c960c6c77950318d4a1a34345903094972a1c2648a4aa1a7209c8ad49178d763c7c48b8acf0352434c56d86871582171c57986c12aca170caaa889ca1a71aec86949178d760f3c78f81a90d0e245c51c84c914f624540ad83ad225e170c925817b2a2617f457694b10b6d3cd67f49564922f0f3c35d81a91e3e1a2c43d85c715e612bc3118121282e0d4429a843b122e24543468687090a121c88680ab00f20dc479a43cf9e3e06a435d868b24060f3c5588a3922b22b6c7fd94a50a4e21ec56751598d760f3c869c1a91e3e1a1c5608455159e170c2e38aed15e6190c8ac41178252434c08b5031a0620d7c37392598a4e21ea1e7c4cf079e3c7c0d4861524061b0435285c322d228bc5538ad514e2157c8cd83c7245226f21e7cf1f24061b040d483810b8645a45178aa715aa4dc41e788890c7e4962901cf1f0d821aeca03957715622b6c90194a6aaef501c78f84c90d7629eca038f1f0d8206a42cb86bb0d1a52840b6938b2a3a55fc38e889f0dd62ac44e3899b2aee2b02abfc3c9138d501e78f84c90d8206a4352868b2afe5604ac1816d280d560e2648a6aab031854352855f26e2466c44483c91f921c5431e8a6d0d1a52844dc557f8d8245a430a84c9154e157c8cd83c1079229c48cf89bcaaef08acaa04a478992291aaadc6bb15815556a7f8aecaa171aec53d513f8d1644faa58c10b276d497e35286870c86447431184af21d25204333513f82c652c489743cf94e20f3c4de511f8d161a1c92f5087826a06b484383689ebf111ca9c4f1faaee2be478f8f5ea09b0e9ca854f1f9e3e2afa79ac1f106b13c7e82693e515b2156c0d4913f2099380e79a8e03050e3c7a7afcf5f112241349b88aae9ebf2abc8268f5f0352556c87191c9037e0fe42af87f70c2a1ba42cb8abf133218f42238625287211dc88f8229012e55544e2511f8c7e165cabf911eaab706a482686150abe0fe487191c90b2e1ba4aad8abeaaff0eaca9a8a78aab71fdc223955b2a8155f62f4955aaaf710cc06690b8a3d71c6c38c85e323d55126a2485048b031604a315579845e50daabbcf5f2aeb1a1cab05573a1e6156c891556f895e1652ab0c7350afa4202824c0ad095e4e8491e81572091526625e83f90ab213a2a0bc68b0d0e15ec29253fd8ad241aa937c3f924de47227afcf5f099e2b62800d22915d51836306855f07f240049b853e58d16459a709c6cb2931150e1e39535206a1c6c33e85431c253d7e82681a90c2a3d7c93f8abea50b18c438d5077897a156c942504d8d762bda81fc0df096d400681f94189ebf2be4343857d28c62bc44e28abf0352183435d8af70afa1a2c3438f5f15d619241678a79045e3f84a048ad89fc31ba42cb855b286e22448b74f5f8b8206a2580c4bd282d06a60d48ae2924f1b34a8541a9924e22247e481a92ade1b044df863f2001249e3459409124e55bc36095610d4a3d7c1db8b009ebf4ff454894c513452c06ab0956f26e21b043528ad30ab63f4c37e860f160202b49e88b3306364f9483b4927a71a249a494c62b1ebd249e35295612ade0eb49b886c10d164ff45698fe102c624a4493904ca7fb156c7e99197134106a69ef81a8879f0f3c893831327f94566820856b22b22272ab8c1492ad906a60d492292acd55be57381a92ade1edc3248687059e0f7cab3514b8d4a1a1c8a591590bb6223c37e556f8afa2b9aab6d2452ad7407c9b853fd8d1a1a1c9fe4f759eea) (ReplayFast.packedGroup 6 0x44ce2e38af89037130440d5121a59631fa83dd07b15f1447e2ff85ef0b4210f488cc489080544366468bb518ce0324097954ea20f03dc9594ef785f20bec77b50ff85ae0ce2332c5f50bfa199286ec5790e5542c606490b282d308fc0b493a4a10315ec28e5079888242c282ac60f20a140c64de82b51321409e48a956d11d14066033910707a241e410f933706fd3f161e8907905ca048499b815b16a644ec1cf823f017a065a6e0c4c122e536e631e940a84f710ec13d85189b5b36b46e08db90682087c0fd4f91808e012c2924f87a24202d2127c24f01353e1603e94209eeb012c98c4f638c0e17d4a7a4f1f8c521c3a189cf871caa13747c8430591361f3c44e87bb113e1eb48718619045a0b641d186b7038a409c128830106260c142d5842f042e4062783c3a7045a0f1c779c63f112d3b761ea93ae9daf056c31483b3046a47543874ed18aba4292767c439083516ce36785b28aaf1bd4a2885569cc712f48af4e538b2e5302053c0a7091538962cb861520aa43da3a4c749071d17ae2f5952a8cff19fc33886790d023f12707c3c110e52db630d855d28550c5e18b888896d74dc486d91c8912f225c5b5867523fd2dae81a866f112d2d661e2928e967b183c37f4b3b8d9a49da593c55d0e051d562cb86ef045a1d52175c2eb047a0e7a2d9c6390b652c562b4866c95fb1b2c33645e18982159c36585e0953702240154a89a6d654349b686fe94cb03b401c8037064529360ad912e836f06dc51d497581da01a401c803700ce4eaa4b8d56914651ec630786fd11220a463d893e1052124f639a90808353394c26f8f8481db03b42be893d03523c7c07686872ac225c41ec891692e33c7c07681a90f6e23d249ec0ed0afa03b41ef8f1f03521a1c3db956111e9245e2e388f291eb171c2e18ae891e723cc51a4813902629ba479c01114ed204e0088a2c8ebb29ec0088a388e5306bc90891d88b6b1cd43944573959e4da457644d3a13243da25fc57d28c5113e1d3899c879f18948d343678dde53aa122c61520ed07be31184af089e1212076cf1f0352171c0f782450d4a0bc425f85b5163203b45b683cf1679091626985b50d4a06a478f81ef097e204c1b382f101db157430a86e90b9a172c2cb84bd07f24dc4ab68891111e222487187f71016209c8e494592682470ca4c84e1283a214c07680cd00fe04cc2b981090ee21d7449e809b092609149ea48138b9a170c2e582f1162a25d44b8857387f212f42ac861526e255b4448888f0fee202ca2c93412386526427080ed019a04cc88c44d383523c7c2e181ef09a62cec25f81a91e3e170c0f785b509a62c541e78b6a89a7134c0f78adc89a7190c269913f0d0e190ca1890e9097e16d41b381ef1e3e0f3c49d8a890022508c52644d3897e16d41b3855f03521a1c0f78f1f0ac615cc26983cf164d1aee30384848b6b4f940d484bf0c2a1ba478f81ef0b2e16d40db8add1476156c1299229112222244e4882715864f5cabc8fe1029229f411493a48bc715ec34586870a6a046c28f45b583523c7c2e181ef15dd152653280111535150e362913889a714a43628812897f07bc35d8afa87db04340c043cf8abe111c0d483f908b2185478f82f10d4a45bc2e3832d1122223c87187f7101647242e18477287e06fc06683cf07da149c27084eb1d9e12fc2da43ed83de2b442b98459079e06a4a1f83f90d161a1c28f8fab02aa12540c18e0e879f07bc345835107da100c20291050d0e447c5ac932916a90d9e0f78ab303520f3c30a86491e3e1a942a1855b06ce51cca37856320ee452c57e436786ce134c78f45438c920d9c78f86bb0d161a1c553857524da1edc39a8a6b00220f7ca0644d39452004453543cf8d762ac21b3c6bb15620d9c89f855b154d0d9e0f78ab303520f3c1ec87b70ac645bc444882706ce15221e7c3d928fe2a9a1b3c149233907be26781ee867b0f1c1e48a1e865b14a426942538ab645ba0f7c543079e13b478f833d03520cb40f785630d1a1a2c34385e30242147c292804b0b8623c456a88f307420e9c4c88367137a171c1298ad726e2412455348f383de158c196833d0352185478f83cf0a86178c352868b0d0e04842e18ab70c7a2b5428f86c10d1a43fc8aa89bd07823dd22f1c5431e3e0cb42648a2e8a870f3c78f833d03520cb426481ef0d8215a42ad916f111e20cc2a18a2b07b640c22a1c1a90b2e185425e855b22de224444488271f923fb42a181ef0ad226e21e7c1ef079e178c2b48ab48a8718fc2a145e3958a0f3e1e781ee89a70fe49b8915122e90d9e1ed8f74865b1aec196836709a62a5c9ef89d889a70d9c0f785692ab50d9e0f7836709a6135e2b48a6c89a729c41b3d3df065a26f40f7856913723c7c0d4855b22de222441381ef0ad21a34344913b02924eccab684450b8e2a8c83a8abc865b0cb40f78367079f159c2b58ab686cf07bc1b383cf0ad24cdc51543cf86ce4cdc51743679e3e0cf40d486150c7e09f436086a50d1a1a1c19483c920c64554195889f0742094c87193710b86171c5538ad515ae056c92f90e900de4d8a19ec1ef0d76551c35d8ada84a718fc360888f111220cc7e49063206a0f04129432d8d7629ec19e81ef1e3e1b040d4832d079229c450f85670ab629bc8b7913320610cb631f832c867b18fc78f81a90782542c196ca710657))))) (q (q (q (ReplayFast.packedGroup 6 0x441c6068d5b188a53d4476427381ea342409881a301ea34243c581e5195e14b417882728a5b03d4684810328b2338c10a8131005e167c2d185a103ae01dc15ed22f259509ce07a8d0902060794657945919c608543c587890ede04c40178109000e038c3a794a5188907963c587c50f121e543b78131005e084417d810906de001c007874f0b96072a07acd5f03ca338c64680cf025e1a5c07a802f0b16085c9a0908883cb09cc0f2876f0b460af45da80350112475c0b98caf1a4e0bf4646812f021203840719043008e311215ec0f503ca2d1c3bd852d17c601f415e809a8a5b14b413981e50ede3234097810901c6060c622452d8a5a1dee0648c8c8a5b0bc46e98caf042609cc0f28b470ef6026c03e8be30316356c8478697005e04940a2813d1aa64d046228c8d29ea14b4992477b81ea0af612182bc84e732346338273176a03d40f28b47256e090c3bd8ce3057b089406f82d30cc2357a139cc6701ca1a5c0f2876f191a04bc08482f11ba632bc139821305791a5e02094b12536333215ec0f518ce03940f2876f191a04bc08482f11ba632bc17e8d27057a338c428866106ee456c8ff42bd805e323409792d281eb040c017869d0d3e168c2d08d4f255e1a5c6668041222a03d46718209191a04bca118d41057a0a1c5f1804528a2443401a808727ca00aa886d4510d2e333407a8ce304120104957802f176a1dec886545181ea338c34b8ccd005e010488a8209191a04bc6a792af2846350415e828703122f8a15ecd4f0ca64abc15e5423841201041428653057947e623480a08ef7168c121824923f232ba07acc8d01ea2f8c3bd8bb500fa079434b8ccd222a01049578b47005e04bca118caf040e42223bdc0f517c6089434b8ccd222a0104957802f0b46475c06d8caf040e1dec13281730592319c13e8085191a04bc3a7876701651dee2d191d7195e1a5c66681e50f2a1dbc69382fd257e090c3bd808918ce0394a8481088ef717fc2f7848527b103d60f291150ede01143bd8caf191a04bc07a8035010e410c07092511a4e4cee17e8108a4a317fc2f7826528a103d60178697199a44543bd8caf040e4abc0208c8d025e1d3c3c580f51769488692f8d568ef7011411281e5168e168c01c8dd303aa475c1788243176a488495a812718ce441c6224697a55e353c10f90570d2e034c0638ce305362f8a34bc69725360d14622812729620ca401787510ef64b1a34bc21f20ae09f42d186970ef61da410b8ce305362f8c8fe8bb523ae084c65741e58eee079434bd4eb253507960178ccd008207946228127041a09cc3a58697222b38546a7469783ca311407186970eee110421c933b1aa538560688c8c8d2f0794622877701c61a4434f86970b3e1a249288d531c2a445499dd2dd1a9949460f28c450eee21bca7a85851ab509ce2cf85a1084210a496541e584e60794671472f818247f2139c273199a08246668041005e5424a52874a84e7033c64641e5827a07949e041eb8b3e168499d41e5999a01043cf8789005e1a442fb85ef0b460ca4a738047068604f4928872f22ea357ca52820d03d616c46a6950b03ca06bc65780391ba6088c0ea830f22ee1ce413990cd0876353c3338d5323ae04cc5da80cd0e95542e6a08d5f04fa0a3c1428be319c6089406b82d10cc2353c646812f246703440d241eb9a82167c0f581e9050a0f1c0d78ce314ea32bc919916d24ed49469289509825e3232928c3431a820ca43cf802f0b460834a5294c124a206bc65780391ba6088c0ea830f22da349ca858be3018a0304a84550b808e167c2d0910718ce0e0c53a85b11a9a145628a841ea4a349440c88be2aa132ed48eb8ce2a9cf0ca43bb94e6a9eb13b42cf85a109ea13f46a995571a9953ae1a2832929cf4b1c62254c1808208343a554b1808200fc6668345188952962109341085251fe20d8d4ca8b31a7c344914b064248caa28c485244550ae09a80f4a84749dc121809aa5ff01f42cf85a125ca4bfc6a7849726763532a0ec0e118ce03940738c15188a00dc04ac04701291ed609a82b9819e1ed415c540d8b861704578540b866e30fa8c4c59f0b4608740ff50b5a31201242fb860107aa42d48c4c69f2311501e01b85a30b42023c078802aa7cb063c08053e18186431405953bda18a4b329d8c78703454eae61c85b118914e9662c8c2d0666317a9b6d15115e94d8e2d093f9080535869b18d60a6934d24648536b886a10cc6b653638b62334a9a4c5b118f54d0621784351aa54c6665792d519994a6e2cf85a325354b2e20c8d4ca313058489d42738bde180495c85f700f20b1c9a4918904e545ce11293b0963b06dc57c4a7f8c021a7c8b94a4194822c740088a7ea56710c425552778b4644fa92fcbb508d2353a901cafb29ce29f28ffc0db04ca05cc1df91c527a547665cf8c7f049231da8eac21d20ad469e86a8afaa337330c2d88d0ca31300e430085ef04ee074406e8078a16f12041fe49798b4600e411090b703a9106e2cf85a10a1a106a4b9c9730b8625e28bacae70b3e2bbc2e18af8a2e705841ce516f8d221a7c2cf85a306ae21ac902515f8062084484440a78bfe17bc05350918b4616848485087819e421a8adc5ef0d121c1a65fccbf19ee09245e3509182ce42428acc43f265d45464e482b51339452e2d18261227f08840ea513995ce) (ReplayFast.packedGroup 6 0x4d2429084f71591027e42d8c770d2e31ec06b88ed22b2325c15e8c930866084c01880450076168c2d0809f173e021c01580e101de30c4096848d066e3224499c29d2551027e63d804118aa324c2198c77042600c42d0807f013e1d2c5a393110805027e62a807f18f6456464b8139025a320c6188225201210dc9a4893308b2406c1788311013e093464349338b3e326c2348aaa91db456464d8bff09b6325a42dc7c710b623b4a2c88bf22b2325a45fcc830dca22fa476c85b19061f1c2d19159057a325c37288bf23ae452c0be48bf8bee17bc890866715e1216e3e385a3044607543e4c5ff22c2129a07ac00701ea167c80b8c910922324c3e3c43d265d03d6003859f01ea405c64847a382ae33fa0b3cb3713420e9c54140f5800e059c07a47838a7613f43c140f58b42324c21e80f507fa2e7c22c92068f0b0d1494d416782ce326a3bdcd7709ee314220dc3a70e05059e2038425000e106c0b3476193d228241d389848adf10fc26d8c6c894f1684201416798aa059c0638b9f00fa11a4856809c82cf00ec2f7868902e61c3c0b3893902ae1dea0b3c5a30b42129c0b3855b156d129e2cf8049269224ca20dc5a10836119e22c84028837109406384a70ffe1d8c98b42bb8b3e405a07ac5a1012b10f485b4007991a0aec6ad809518ce106c5f18007182a030c0b8816f1a4e2ed407a807d25fe116e904809a8577001c60a809518ce05bc3d14095812a1d8404a82bb1aae106c5f18d5b0a761e1434e85ff029215540428007182a17bc2cf8d4f090a4b9424a856f0eca2bfc59486370f0206740ba846708b6054c1e08d27070e216a3c2cd57176a106c0a4941d17c602143d18d5b0a764bfc3c281508f472ed420d8be3012a355c2c28ded1a9e497c6a68491240d106e04a841b1ab61d862c38d5e88371e8c6a78e1508363114a7a8045000e3054a038c672606323220dc7a31a9e01140038c15012a355c01b80ef0322410c6ad807b010e2ed492f80cd013a1d8440392f11a9a10ec20d47a3812a0aee2c58d5e812b354c64681370f8e22fc6338095188a039c3d1811505131dd4a834095800e305404a87c7006e011c0779043010e2f8c3e48c8d018622fc6338d53026e06943c3876323ca1f1c6ad933d092e0a2204ac8bf191a001c60a8037176a03244768c4501de02543e38007182a22fc0be869d191a2ed406488ed188a406c1888d09043217fc63385551aae180489782f101de354c09b81a50f161f1401b8045208606446ad818f01761b9415d853b267a35041b58a8b07862752476c8bf18ce1f1c6468d530f464c0a45fcd53191a04dc0038c15057a05c40b78be31a4e2ed406180f500fa490a3e4c5891abd1f1e6a98c8d026e355c0038c151a9e03443e38c67057a05bc5f18bb524be430c99047c7991a353c068858f1aa604dc2cf85a1034a1e1c3b1857b083e353498b8be30322311427b93028f4713b427b82888ee70324981474f8d221a74023804b0a411176077904286df1e8c3e342bd808a501a15dc4ed09e20a266a682738b3e168476741d9968e4ad207ac243049a092c657927719c5001e00380f51a12040c10a821119c65164657400784e603d46848131000e31140718289176a076408491150579076607a8d090b460bc417d82f9195e349c13581d88513001c62280e3007e09cc6a780f51a1204c4081802f171217dc2f785a3019a0af408482f105f60be46579459064e07646718ccd240a4abc333824322ee0ccc3298fd714b60aec531845d051209fc71242bd807e03d46848131005e1dc49578750800f09cc6a780f51a1204c40178047057a0dbc3b88e15000e2f8c01e874b168e1d3c65782fb25b6042463380e10ee61dee2d185a1006a2a6a3a7c2731a9e385401782bd01ea3424098800717c600f43a58b4706de1dc402385a30b4200e43a782f102120384072802b18ce02243b9cbb524424c823a7c0f502065164671803d1a1204c401785a3064e076466682431bcd001e1398d4f1c2a0dbc3b882bd008e03d46848131005e168c3a78ce3000e32bc01c910718ce039408482f105f20c9c0ec8d27199a090c13594c1176a2d1c296400786de1dc43a78ce304e6353c70a82bd008e03d46848131005e0bec96d810918ce001c00791070e9600d43ca8bb50492071a3a7c0f51a12040ca2c8caf25b6060c633436f84e644541b74697843a0a6c82b436f805e09cc6a782bd01ea342409887510082333400380f51a120dbc1938caf05f622fa1b7c1030d3e167c34482f1064649241948ff8857b1084218842528fe354a139c0f51a1204c4081869f0b3e1a2410c827318ce039415e82f106460424a2c876d19c61d8c1b78be324920ca47fc934719990dbe1398c6701ca03d46848131057a0bc408487730f92040c34f8689064608642cf924906523fe466692c5066635040c78c44857b09cc63380e501ea342409882bd02121dbc3c48c8d06de338c2e5c0cf03450dbe07a810328b209cc63380e51a1204c415e81090ee61f243b887990432167c924836f065246246af93190cc2171c50a452d80fe032c04d42bd84e6319c07a8d09043204c4081802f0b3e168c2d082fb05f232bc693945903ae07641358ce300ee090c5da80cb256a0af43ad4273991a03d46848131020609cc06780c90186338c5da8be328b200d40b980450316)) (q (ReplayFast.packedGroup 6 0x5405e827d053a21dc0f58101032204742339463194232c465591750b6229d41e28a328203038400385ff0d3a167c6168c35187231249d581af07ce491c53a855502021e7a233c0070b4e021c05f80bd08a2011401a90430d2e1a4434e869f0b3e1a2404f8191023e155ca31827322ea119c6128c07094e3062233c0870d2202fc05e946322ea1a7c344869d0aae001c2d3827d008a00d482180e10d2e167c23382fd091a34e46638d2b094f2c842d88b5e891b001c2d380870d2e016405f8265015e116424687e50f4a137c66c8d69035e491a246c00707f6137c1f38d6888cf015402b81090eda1dc43bf879925aa072c62c8cdb00162c840a84101800e00cc2cf81af0b4e1cf40a68b5e802b021c05f80bd08a2021c022803520861a7434f811102020a7414480e108a21a5c0228055017e385c08984ed04e6005419b83331a86341496e8225028241e46a4401581c23324667833125ba330c66b822500291176a17811288a3033c67980cf01a233a400384d919de162c67b4403884a3d821a5c4250ea10aee214875080eb24cc6a34007800e456403a42798b3e171c2e2895e813f011c22e4075800e1f1c04f800726d60d2c13c80751342100c5f58bd50576119a201c09f000e00ec2f785a30b42123409b92bd0252313c077804700561144201448d813e001c1a5827900ea26849b5803b12721234958821300921e8c62b448d800e0d2c13c848d007a422404f448d8062216c4c2816f18ad119e09b8031135105861588345032d042e3bd8d6880eb163c03a857d22e901d6003834b02c24cbc03a856f0b3e042c576810b0b1e119c2b1800700760114848859f16ea2d9c30a86af20ee2ce2085c58f0ac6119c003804500764244849889b0e8a1d84246810b1f822d8a085c007008a0d2c13c803b0d3e17bc2d0868921ee0e8453f90d5064a100c0858451208512362c7856302c2001c849889f0ec2438c1a58045265e01d42b78467007609e42ff869d0d3e17bc2d185a10d121234253848908a200ac3e4810b064a05cc0c881008f9326ac35a948f1435129e25380068ec31f24003448d800e0d2c99780750ade2b92233c161000e1654022932f00ea00ec848835f069617fc2d0840322c2163c2b1856f08ce15f48ba9093113a20cc24693bb0b8615ec5a7448d8c6e1b0c3558563212212342e189a30c3a19b41d083a714fe2a42246c6c30ac6156c8b48d7722ea14a42e2857912c9119e2c785ff22c2167c2338b5f134a2ddc30e848c8adf4d8c1bf448d8d56158c2cf90771661119e2c785630b3e1a242e3846724d61cd48ba86c115aa45a457644678b3e2ba20b0c007069609e42338160869701dc99742798bfe168c2d081d522c2100a0b0c09f134209e49b5800702c22f745ea82190062422415dc04305762f920b0c34b013e268413c936b000e17fc2f785a112720584246856f18ae0bdc6318175223115be9b5809f04f226841a58939091a00f40b789852959123601e8d111a32317c652821302de00c43a58bab168e4c8a13cc137026a34520b0c03d0696027c4d0868926d6001c01d85ff0c0217bc2d089390ade05c40b7870f04f2123424483fd00c610dc0b089850ec226a610990888ec332d4658876119512616018802d174124e601e809f000e167c9de81a504fa1e1c3c68763202e24e43a88031196a4c5c6584939840a415c958456f807a317c8af8c568697027c4d080070bfe17bc2d184a7257a12248b0932f06a2018c03b81d5127209f44d493bd13aa0d2c638856f17f50d2e34f8689064617bc00384a708a200ec82180e10bfe4584244809f134205840b9870f25f60d2c4c249d5981a05cc7ef49a997d62fbc26d8bca934303445f449398bfe001c2539161265e01dc1a884591272027a4c2cbcb1832304460e876189221d8249cc5a303aa415c958885b25564af49b58939230e35c426d8d6c92732f2c60c8c1d0922493242dc02f0062300a233c46710b623b60c8858e90b70114003803b0bde129c22890430d3e168c99780770bfe45840ea911f0d3a04040b98c0d10b6001a233c007008a4cbc03b82bb0076424404f85ff0bde168415e8403091245840ba848d14fe406c4d48467032a163a233c6910d3e0d642f786890e1e167c2338a37274a26844768a75142e2d9c5bd83a50ab634d2476d3ab1ac226149fb44678d221a7c1ac869d0a42167c23389d5127223b452786e5233527562cf8011134229d43728d6493531a4434f859f0b4607f40ff82a506ad2686661940b1a0926166b293ab09ee0cc46a1493988ce23b43728d0d09ee30fa476cd6d27ea313a45fc8bf281a2aa245fc59f16222c4c2e38b0890b7167c24689ff13f2170c4fd448d8d3e168c344831f265e01dc0ea446798da1b9462f40f596ae2d242e285c31695027e07a800717a61f1c42d8c77042600c4022803b0bee18042f7859f0b46324c21988ed22b2325c04f8c7f2242199c45f80d308ce4d4c61880ef2086021c8ec82751352123410f92ba891b17bc2d09349086e11441fe446781a6200c2d084670955027e4769159192e324c022803b0b3e168c2d0869718f6027c0668b9f010e00ac0778c31091a320c8b786e50666297c80b9348891b23b402285a10b4600ec649809f019a2e7c043802b01de30c48ac8c970d2e035c348869d0b3e089480484371922) (ReplayFast.packedGroup 6 0x3ff446b8fd311a91346157890d09921e4c17a890d055e1b041bd85970dd615bc45e8fdd07520d8c16b947c86f715bc15782f5121a1a9c36086eb00ce00ec03487990f8e223c41987c906f62364462836307521b9c3dd836305ae134418184dd1a0d1f263cc890d0c16236400888e28f8f0bd42b7861d121a1a9c37f83a1098a0bd42b7879b9fba22f23ccc90d055e01a4033806500d6006c3bd88891f9236e4497477b85ea15bc30e890d0d4e1bfc1d09127094e1dea2b7c8a71086241c48685c711f1155e318860f0cd90bd617a88e911f2243487a87608737131445e42f5922a23e448683f900d2019c17a837d00ca155c46880110736090c169856f06c622f43c9c60b11bd15be01a803900763bb46da82491e5d0e6e00885c711ca0e6c45545579086229c034806705ea0df401b80390aae0eec18e455787f201a4033837d117a00e401d81c51dda0d8c46842f580d2019c032806b00361e4c2b7855711e223e4034806700ca01ac00d88531056202c25e86ab055e1b04375859724e2170ca4c90c705ea48a4463455792c623244ab9271038a155c45647938ade01a4033806500d6006c2bb879900ce01a41bf8793006e00e401d8f091cce3eac7bd83f905f623123c9c03500761e6c26f8dc51f4e11a43c98fae8f3700dc01a803b1cba11b46ca4799806e00ec3cc84d909b639723ccc0370076399c26e8faa8f27162c2c38fa28f0b18f4a53477b9fba1bfc1d388ba8ee323ac82088ee8edb23e43b0c5c7120d1cc62b391908c170b7c4ba46018c7a19b22c0c597219115fe30787048a03119499044c5894e4e42246c1351c8d0abe157891a8767474c28042af855e0ecc48688df10f2004446843b387662432233c40920490ece39a8907055e237c00888d124521714480439b87661232157c2af076a245448d83d70472056c1cf86950b02246c157815b106208e432683d729520ec426242af92360f5c11c839b20e2221c0a48163055e1be423384c58e6a1ac42b189a711d641dc4784467807251b481388f0855f0abc2468914855f2454326806500d21cc4169818b055d116e03e80c108b647f222bc59710b21ea4884401b88ce01e400d86010ec2158c00c83db02421dec22b852305ba0dfa22bc56300320f6c090877b27c607e41bf87710242158c1ed819b094e0e84090801903f210642b184c507b615fc22b86df0a4a1a7434c84b90a4e05240cf856f05420a9c305876d0f0a157c2ad89248f0b1ac4381888f1112202c41384e10f0a24941fc89508f0b49142b489208ef71b7c1ab83530d4207e420c85248edb24dc2b489588ec3158c23380790c0243d49f1927924521db43b0877192e625aa3b0c5690ec11db64a889550b82254a262c6df0242147c26286a12821180623380792452180449f89450b862532300c56327c6119c03c92290c0215ac3b0c92f1262170c49a4601806e00d44a7860112b605740bc46018aca24ea2d1c3f91fa915be1dd84a68aaf0ef424644a781da0b74a57448d846218a495c448b8092011430385fb0561119e02280470ac60f6c0cf445181b24032176c0d9096d05960b282ed22750f76016803d25410af690692da848b031c98e41eb842a421a080c569048901d603a8fa309223e7a03ac497092a3e7202cc5ff0bde122a02ac24304fa0b22026c43b0831005602c80070192030c2288015255a2e3c34b8ba503d62ee41f385b1009a2e5c02a8b9b01ce01d4207877d1c2d01d60f58bb909fa13dc5e18585177d015600381eb17720f9c15e818b17262f0c27e930d10dd0136064801508a24ab40618b8f0d2e2e940f58bb90b620154022910700990156003859f007201544ae404d802a032422880c3171e1a5c5d292ad03d62ee42d886010d3e167c5cd804d175e0e7453a8383031e2ec202ac5a71741013600a80c908a2030c5c78697174a4ab40f58bb90b62001c2cf914b1742169c56f401588a2034405f800707ee168c01a91d7002a26849288cb5008a021c34b8d2f19a6013403a8c6900aa027c60e82fd202901d62d191d7196a001c1fb85ff0bde2fd460e92bf04861214057405581a20054625828901a2005422889a1008a00d4043904301c21a5c669805502260cdc03a404d81a2005400385a308a2475c65a89a10d2e334c0228035010e410c07083f724a2015405f87930f321dc40808c4b009a351c14e80bc820334bc01a809f26763072026c055066e490200ac5a308a2475c06180070b3e00545ea85a703d62f940268beb07ba01248c4886b08ce1e145ee81010dca2cd420481211699119e5f5800709ba2f2c5fa819687bb030c00a804d03d62f9400384510b46475c5ea85a7017e2f642d88101044a168c8eb85f70c021a7c3448bf30cc221448b982d123c645dc15883dd0e7104065f5859f17ba1b945ba404d818600540f58be5000e11442d191d717aa169c01a80bf0b3e11040808bcf009a2f642d8895f215e45bc5ee833314b104062208007018600540f58be507ce11442d191d717aa169c01a8059017e1a442cf8047027e42bc03c8bdd043a2f642d88b3100ae1f94a228459096e161449e87f117e245d42b5840e80af06bc02c80570f4a1e6c41e81e925aa0d8c2e9404d80924624857916e802b00540228035010e055c8214015808a00d4043904308a21a5c2d191d7009a02fc348869f0b3e))) (q (q (ReplayFast.packedGroup 6 0x3d8c13a401391d61e6c01d83910026128c483401380ca0e4400d806900320b340358459096e004c05e88bd006a00dc15a84570492005c6c440378c3e08ac0328391003601a400c82cd0c82111c0358459096e22f40bf8037007233ac71d8ee919ce0bfc17e837927aa21a444886550dfe25da01dc019072205fc455827f115d005e00d8037006a005c01c8d931b5236bc17d828b050e36b200cc241117a0e440bf834112ee1acc140828307820a3400c85790aea2524842895480330194035839108b212dc1208013003602f401a801900761edc20c807508ca362c2478d86851b0f04120801b002e0064034806b092a1244147857d0f6e07f420c8f2885070d0422f4281872205fc1a089770c3622f435986e90c8201940358459096e0904009801b017a019c01b806908ae0a346e78be705060bec8528dfb11222224a1c836705a20dd44728def07a60a04703428d86820e440bf89770c3622f435986e900ca01ac22c84b708be0f04145828d0936533c44492571da223945b8895489370e4400d806500d20b44673445f872205fc4bb861b048222f49bf946511c9115e1c8817f12ee186c45e86b30dd21904032806b08b212dc1208013003602f401a8039007632cc7808de51b5211b48528891111250e41b3828d11ca0f6477d4341875609fe251861100ca01ac1c88459096e22f401b803900761ba4359827f0dfe1bf41a0846d1e020bf472d4341806e00d401c8d9305fa36a2141c035007638342368d8884ff128c3088641088e0194035839108b212dc1208013003602f445e801700d2224444487fb10ae1954141849b17ce101ca67914304fe07f46f442838946184400d8037002e00e4034828b05060a1ca678cd11a8a306c65981fb06820bec68743bb856a4e1a1cdc907072322f4080891b00d2019c1bf83ab121a0e4422b88de872323e41c8839b12010e4600d88b5002e01a42d681fd077623441b1839088af006c45a84570db223441e1845e88af23e430a801b116a115c9bf445f803622d48d883a509a623e222bc3c10b690eee36c83d321c90eae0bf891487371b54322801b002e0064034806b21d216dc0fd946f082d0e460f18ede855f3cdc6d8824d1dd5091e35b91a28483040448d407580ea3834708848f1c1505fe080817f0e66246a0bfc8f90202246c8ef88f1048252e487a868702fe23a2120c761121905fe2ac9272820324343b68101122a0abc0bf8067006e00d401c806904820e84123824b098a363c45e837f05f2369a120c73702fe23e430c86210de20abc159879b0456090c31f801b006a004c00b8039197e0e4445e84c5075e090446f83c70e2e1114304890d0c86170c480439191f205fc01c81c51df20e441da88de87231e6c18d86c112190abe0bf82af074213141c882430036019c01b803900d243ac47c837f038a3b8c17c8e2e87230abc1d0839a855f0404157891486370b6490042af855e1e6c0bf822b0c7e1bac3108243003600d401c803b21d622f447c8619038a115c6d28ee7088a117c7d042af86360eec262417f82020abc48a862102fe20f4453417f8f3608bc1e382af098a00dc01a88bd121a0b64360949711361f3c1c8814902fd0abe08082af12290c6e0808914855f0ef445341018f360abc3b88101075a129a080c31b075618c43c982b50c1e00d401d84870942195408088688f270eac327831b0ee21e4c45347718ee20abe35883ab0f8e214442d90fd056a0abc467485b90a21f1c358801b11660bd445848518f8e0c6c358801b0076214445988b1114a0b6c36683c524ba4e4c45b485191a21ac41d58631006a00e41e482af26ea0acc1d08271114d1f1e18d83ab0c9e1e4c45383ab0f360ad446882af86360eac3078631006a00ec83182af113d1e4e00d8065006a00e4034862b046a0b4413a431b8f361f1c1e488d110a20c6c17287c70782129c532916d0f2521461d5831b0f361f1c17283c1237a22f44538843a70223e23e3c8e910860c6c1d5937111123f244a090370d9640644a6431b803622d41d587c710a243ec46786b1063521461e3884391d20eac31886b10abe45c446847c790864dc44448fed0f8e0eac30784a7074220c446f48458d824552418c3c71061210e1d5860f11c20f1c418937f0742129c461483da57208d446f4831845e3bca3e4c3a7112d1e6635885692ae50eae483879911a20eac3b847c791be1f1c45e47718d62006c48688b511be1b0487e83c7114e525c44d87cf236222f41db84a687570b943b884a714ca0eac3c9c3a106be243445391e1111e20cc9dd901911dd1dc617288bd0ee24dc47ee88a70f2608d495c83a126e246b42ad90f5124a52fc454477191123f2480c87708f8f0f1c8d84799920e006c3cc88b48f37006c45a4799a0c6226c3a2937121ea23a23c9c6230c4a22a23bdc0ed1089182e16b85808adf55ac42944d18ab61ac430d912310a50dee1fc855f03dd0bd6366904c855f215c7bb865483df463c86d8fd482031d143cd401b86f60abc486806700ca01a4035810100361dec2e188891f9236e4914893082030dec17a856f055e2434268860b119e08b4a62889103de234c08085c711b907be2cb86eb2a822352080c6a70076235408081ef11ad182e268837b0ade0abc17a890d0d8208e430588b9038a2dac46985c311b6171c2cf864b11ba) (ReplayFast.packedGroup 6 0x27ec2e089f895ff10cc01893149593012410e8078953739dc2328e78891b25bc2464a91883a0fd2545c131025e049c7374955843e0df2022c04512a92a0e54180c901a236ba541cd9d019a3aca38fc7390e421c7c0cd4a7f826a04a470e4a6587c2067a531c04501aa01e252dd1e71bb637ba52cd14f1e7d245648a8b1c8c0717c43018488949f15f42c94a27856a27124f7c12f13dd288e0628dde886f012c21b807881f31bcc929872101f1286e4e285c7137d285e09e83450245028612480a0942b00f46ea4a11803e02ba506d463017928264c982b5137d27be09981271ce127b609481371c3d0aee02182ba93d703dc09149e9826a4a7496249e78db20b741aa434f869e4d92186c0ed061a1a8a4f1c26327b1082678d82091e6527761a194ee93ab0d6c05749cd826a457a4d7c9eb141a0f1c4d748c585ca2312290c6db0a41002e143800a8683125c1a049a1892e26824d5c9ab139a372c2318dc6939b11942348fac93573e946e4846d1f65225e6f984911e7d0abe1578dab112d24d61178934935352d445547c9845a1f224d3cfed1f920b6c1e28b3a934b187478349a3825a13dc29848d9808a23624d0c0c106812616110826105a525de21a82190dca4c924bac42525f125ce10c802f026248ba4b7c133026e04e4713496b89224c5c3b5840c92cb0344234883d0f0e1e243ba8b47242a385a4b1c0e31c2d257e37494c28f57071488487ab239107fe77e8f5905f639620ddc1bb03fd257616c82db13c5256e094890692b31b3436486cb149d255e4ee82db13cd255606b807886f304d41bc4953845a53e2317c6350c6618bc4e649518d6a1ae450947bd848e1ef47ea4177830605da4a7c3f9108e203c01d494d93da0b5c5114949944e0b5c4f74945889254e249fc0ed05be0ebc999493d8d660e94493493b878e126a43cc57b0b21130e2618878927349a4416493786c61b1c37349358c6a2162499c3f921ce4722498c70b0e1a1a348e6492fa86225ba2c0c2d90b0124a635a86b9142124962ad855f154d248612492b687df0fbc200491b805a032c3a84339874a0ce248ac33d13620f144da477981ce054222ec2dd063d002e10487790ece02cc004800b08b9243607384f50229241e06090c50e5d24061e391ce8b57088418f42f38b2e0bf417993c90b5515ce2b9856915dd15ce2b18901121a159448383df0ae5241e1ef922a8e4f17b439349019202158c1ef94730c8a241c353890d0aca2ba456481210ab653ec444882727ae05240cd490d92022aea483c90115d5240e2248ed10aba4a1a480c5630c9251ca47cc4e50dce23c6081835f064123be04680ae91d707c4a4a48e98dda5532472c7ab04ad238e2248efe91c33c0c2d88ee091bf037425b48dd887a12da1bac22306e9236e1e091b081e703cc9dc41e38792078a3d1c28b0df914b6065820921a214b2009c0130f45027e009809e91b3004c83c48d7802642d246ac0132121234e0098f7491a3004c82448cf802624a2432c01310c91f0600987c09193004ca9848c780265002462c01328ad230e0099426917b004ca1248998026226245dc013276d22e600993be895b004c25648b780264e5a45ac013273122ce00990cc85c7004c17148b1802642ba457c01322fd22b6009904a9157004c8ee44c78026131a454c0132225229e0098fc6914b004c82d487780263ffa015c013005501e6009807883c7078c43b48979b7e092477c48878d5e3faa43cc6f3297521de2d99045297921ae2cb86b705ae21c20fec64d0c9207f2434c01308824272430c0770902101242dc6151fc121463748902903718e440d434b80860d2a421c6ed1cc520f6064937a8fdf1ba471247c78c2e50fa3cdc5dd2af91e4e37695788ef71acca8047718d6241da080c4a30201091601e82448837187420d45b98bf616e2394c2070e511db635a94988ed3185c93747618c2e4f1a1b3c12706cd1c5e103931e8dfb030c96646bd8dae4372308c0ed28d516de0769266863f03b418f432581da0c92190c0ed064116d607686bc8a0b188c33344eb8d624972271c6ed2331134e36494d0898b1bb49c744a78dd250e224fc6eb2a81126e359936e88a717cc22944998dda50da0d0c15d0341117e35691b688af1bb4a0a440b962e001a1e9c3eb26150f0e308941887571cd4430439ba18a4b921c8c31921dd0de610a92d286cf038c084434b81a20d2a1a0c12701c613f400692a686731d143e782d924ae17741c54317862e4292191c4c10a0a127c3fd881885ff03b419142cd826e06b2146c4fd26050a0e21f921c8503030c9de400d8ed21fbc05a800d081509fe0a1937c84830d4c8d4835683af032498341b58c661fec251912a82ff1f0c36383632a060ce2080c4470c66126203ac28b050e3c92035cdf11bd60a1470440698c4a09dc033c5fd0ccd019616b8363048d00ee275867309c500e6314827104ee06d40eb40379bba3abc1438eb0806b004c25691608037004c02390d88033031c24880b6802f1ac42ad91232765004e00b8013003622d446f803514ca0b5416e80190786234201ac90d11f21d84080891b00d2019c1be86d92ac1006600984c50742005c46f801b116a08bc1d588f909a60e2a00bc77b002705fc48a801311d2005c453801b116a22f4421839a802f006c032806907220b4401a80390c56)) (q (ReplayFast.packedGroup 6 0x25320d4c1a909b2136c7274c8389be399263dc12d18f531fe10c922e98f704e47374c77826a04a4742469b8d1e1a6c1ab45498a922bc2041c0830102217a636c0ed24c931a606e869e98cf04ac73841cd839a0c7a5f9c61d17e5318e31894db0a99317e2cb86ef05b24f247ea4c5993260fe44c545818dde160262bc65718ad2d360618b4c98af197462ac0dd11dd313e31e86af0cd9312e0ad817c989327dc1d4899091cb186411681c511ca3f52618c657186131164798af0987f2bc451a836313f930e658e8a71145e132456c4bbb800e11b42318bba986b05148474627885e189a618c65d0c11275606e89d4985b18741168748924b10fc4924c2594560d8c4f94c1b8dbe403a60ccae107f22ab260ad09b2661304625e8ff285873ec42d88f2a85830b041618078981b0b141638078980f156c5fd4c038dd61b2489b909297ff48d43334887910e18543c9889097f7413c3808889104e3f244414bf594ee0f1c4e149e185b60b644f049019fb224025f9c61513252fc67568ec697cf2f9c2444beba64248243974be9971e4fba5f3c44d27fd2f969dc817897c71b5c3954bd98c1e40ec2bf496b884a25aa5eac08507352f4e1f38423081d258e860896295372a6c6cb4bcf8fd2103a5dcc7870f121dd45a3921502292e960738e1685430a84243439b81a20e6a5a5c12f1695233e1db88ce90371bb440d4b9f819a47e207cc21d01f11236097848c8143032c05049a38dda51724aec427134525264ae8948921b04dc4864b97840e482a0dcc09103712d8e2198b9693db04bc4f64b5f840e4b42580c61716012d2e0648f84968b0ef49114b41a2ca20ec2924a8b9e7639ec1988f328ef302143bc434188520d02313c4291c150a8621f862728d106e615081b894472a2c5114b2396822d142b4856716452d16596856b16892c36911817c961304d40948e88869f06741a7819885ef395472482f71c6529960978e4890cf219c32a4a5b9db6368c2368ed294474b0c58647278e161c34343872685db1104176406380c615f48b18b4892eb123c4ba4a158892005a508c12f026a3932492c441090d214606180c91b191c961438f2a8c4f121c313872509111c7e35888508c5718ac0bd464d9e1e16c479f462b82f202b41df45c194b6288a1f9d5331ade284408743538d664642168c9251562156456d42679e8a38fc26f8f3c8377422c0a84075a55205e2035c07500d60b4479c406397ba28340308063028606ea031ca0d00c22f74031813f037718ac03c406380c62f743278a0d05a61ccc2c585870e3e099c04780bd0c9a06240ad947328c61edc5ea8695037605cc19081db0b820fcc5b141bb83020efc0dd82ab247a09741a9472393ca276c00889fe84cf28342c38a651696099c5a4471f8e66161c32781790e3e0662005c12b00151a7e04480ae87e70efc3298b9f174906ee7fc81bb05fd0bbe2f785ff09090b461478f0c84bb17144b84063942a018a07ec0ef2a21018e584806307be2f52031c2d10d3e2c2439087230e66018c37985b51692167c8a180fd25fa00a41f883f304ba0bbc3514b098b0e2d7a548c13f033d1a7e031817a84bb0c8418e869f04b90b461688a15828614dc315d14516910b46031818080170ccc00540f985320b42031c0630b3e2d22031c0f902e6162c0318487087e121c3158725889a1002031c0630c9e2f3c39284be836700fc50a4063a8d20edc50680f90b0e055c0ac8063027e494c4f58b0906fe2ee40d98a9080c728345ee85870c9a018a5c4c13f0a6d283603b8bd880c7161ca398b490daa12fc133406180c6018429b40f997a603e4392c6d5169103e639985b50b0e2e2407c8a0d0e492e262c38b888c9b1934391948697bb01c4036853697a71ccc2da8bd297b301cc29b4bd397a6161c39083b702f2406c0cd4bd38de62f4a5eac145276a4c225e9c3b701e605e25e7d22d238e14da1f7c43f07dd2f2e09f89ea84cf45148a193eb082e00a40fd41b3836607f212cc26704b12c8610c821704263b8a134cb211da901d603a806a84b7096c1348608961351cc4f54a8b8b8e17145844a7f94fe2a2a5e1c43b083903e609f80f88c5718ac2444bb9a8e6425478a4bb5845a4a925abc999130e00444c4435386a62ed45ab8a36944f289c4cc4bb5957e2ec62518aae975f0ea44c54baba1aa0e8c4cd4ba59dca3cb417d8e389743276c1d48986973f43548fa426d9cfa3d2419b8f1084bb09b412e4b9b93720ad44c64241a7c60f7c1204b97885e10a47ce4b93825e04d47224b77a2062b02548c7b7027e011c4f586d91f7a0d5446385fb0d4244145484b6396ee2d8c72882fb1de92e3e0bc826502f52e26506819c96ef2d8c17c82f71c612dd6aae93cf16ed2dae3598b3c96c73bbc72282fd1e952d7e3db8b4895072a0c5af4a1580862852545ca8b1c3604ac7134b4996924b045714a83819e2a0a5afca8301a6032c6d04b5796ae3d5474883331e452d5e5ab8e83065e39d25abc331066e3c5a5a7c33125ad1aee2fa86ba84831b641204b4d810a50825a5c3df033d2d262e392a296771b645064b3781a200fc094931d261d283606a808714192c863298eb48e3f035404380bd0e3e12fa58bc0d128812c4e24b8f6694b7033c52d4a239446296a1cac0d1018637ea177c39507be0bba53fc12f14fd288e0698a228b83) (q (ReplayFast.packedGroup 6 0x3e444d4410b8d6e0bca07ac02d0a59029e2b28322813f08543da4061876e234202cc2f11755013630e87c8802b1ad44994013979e1d02003c6910d3a004c00a80070b0a0182003c0070d12013404f84af00b2157c1fc8cbf12d1027e026804b0092001c34885f712c209e426c8d65125d01363a7804b0092011c2cf8cd91ad2042c4a3401580261a442fb869d0bde0054331804d0b0e01867c88060809b001c1fb82ef0096011c3a789230216013402cc04b0e9e248c024859f125a24ac2948d64802b004c00383f705de259a009c00707ee17bc34480130e1e456c65f80150b12162c04f8943014e016445f40a79286001c26c846d02ea2efa04fc6910d3a17bc6ad80f504e6147c912901a802b004c3448cbf0bde1c3c00a809f000e0fdc17788bf08c62eec26f81751839027e8ad8587000e0fdc1778689197e17bc3878d711afa22fc2328bc1168a2fbc24a840b0b3e2cc459a85c5166500560098689197e17bc3878015000e0fdc17788bf009b13642424015800e0fdc1778d711ab622fc23281751781004e00a8013009a027c25785851aad027e2ff85ef0b3e168422184190886162c2c28691000e0fdc34e84df1852050c9af8525014e027a221c58b0882001c45f846d11be2f1a026c013002a162c6c04015800e0fdc17780151aae005400380130b0e357c2fb85ef0cc6001c1fb82ef0b3e35cc51180070b3e118c585940d16210056009859f0b42326c00a8443009a35f40038d71085617dc2f78d6907ce123c28d864f0cce12a46a687ff0b621d8c66c91d50d2e09f405b8bee8a3735c4247800707ee0bbc2cf851b14460fe459a85c51661146e00383e715e235342e18b328887161c6c040138bfe1a744b68d7b0026110c2c484af1841145623184aa890b118c6b64443890a004e4b68d7b0e6a45d42ff869d002616242a78d7d267a33ba009cc9b1aee04dc2cf85a11ae2163c00984430a361454628451b802a001c2cf85a1083e13b49818c7102de2f042328bb90349110e61180068027163c64d8d77026e001c00a8d7b00660fdc2fb85ef1ad2356c009813b11aa0ca43338443058225e48ea8cbb20ce3362009c01518a2042c981801318e103d66be8d770d221a7428d8d6909e203d26bdc59f11e9356e0038d7718471374611496d800e356c6c0496792c209e4205896692c3167c4b0940d12d9358606f84411161357e2318d729ab713646bd49439286001a02cc17500b1355e2ff869d1843153c168494389b2137c6104923800e248c1fc894291ab15ec07e4485800e0fdc2ff85ef090a23541684275861e09d26a9c26324f5241647e89110b8624124a3c5b1128d353e09a8d4e84174d140cb4209841608226a7c12b027239c26a6c425081a45742544c77808600fc7364c6798f631dc6338ec08833400c20c4d4991520e7a6a3c6c123b61b9a4f7c20d05751b1e36389ee94c3298458e4d11805e00cc72f4ca19a2227c2532c48110750cc657b8a0106c628e2136c33104da3a341998f1c90a321446508da28cd317d4334400b9d2a3cac7be8f4500163862198c26d06620cbc7394131826204d453241319d8604c471548a5a47a1224452839e9a8b00bc0168d9094c31b043668a3693df1b0c53049eda1be12aa304c9ed13dd09be12f826f0c1122ae5138af08a3b147402588aa9a871a1c345851e9a83031c24a91e49a5f26c4a7989c4994b339c6128569163927be4f78ca5025a386a4b7c65309551236246896f1a5d34e603780bc98f704dc63d4d3594da2afc0088a2a9a5f3b0409881351c5134ae4f98a030ad227da693c1210336048468cc3db290533de67b899c9a2b29e41b18a1e9a232abc1b18a28984b309455f4cc7886214c2432ccc7293d119e367846690931a8425c84090d9e205c42488649a1b06d444f4c15845a1bbca024873878e30544394bd9856a2f62684d09320822aea671cce315f524de35689369a0b40c456b4c638982318a67fcab709462a9a674cce9136d33de4c383c912fd33cea6e8ad929b253745664cef99de15a42b38ab499df54b455b4ceb86ba0d5c5a8887699d32acc1e48a288c77166431d88e899cf27dc517836315b129463658a5094171a9c3598a0a99c7271c1e48a3899b718747f24cd78c36262a669c54d1fd241aa528c6cd14a132d631f8cb499a318c465a481390262b32667ca2f00222b62666ca1b1385332615a89ba998f1d1c4508db8948b2cb40088a4499870f145154cbf8c421cdc3834c038b32300a65ac6cb0ace4492659c19f13d60672658c011145132be09e80fa94a31b045284b39878a28ba3aec75d15ed292e5258b3e948f48e482049d3a05e472a4e7c6c1292d26ce4e989cf099226ca46bca47167116fe32581f50b7d221e2cb888682ff0b5c0bf4865a89216ca245c8d707aa41d424588649957112c816901292bf0ddc946939a92031acc2f04895a1ee42ac37f48758d66257a11cc2392a1d15fe1e3890110e90e4e84d88950afd03161c983e2801703140054ca980ce429a652c9ed13de38a2105c20b042a3c3a650c851018237825a4cec31c560bec75548f596922b8447a8af0992f2b3c53783a513e9324e21e9164992310f49754c8d8be617ec3334c898c421c325ffc62317fd321e16e832093c34e0c62b40678bea019a15cc20f05710c4e40292b2835306a4189494d93c2) (ReplayFast.packedGroup 6 0x99e1c083be849f04bc5ea40039e8a3adc13380030b0a0a247a18f3d0af6093c26d8e3e8007000c2ca428984ce3d142c284d91e85099e75b8129007e3d147a385910b260a241338df305523cf401984df1c7e050c0b788d91b620814064842f21110aa658982a9034e258c71f42a984ce37cc094814302de23646d88205005a032441e878d06a20aec79f426782523d14061924f0f0e1e243b18b4704ce36c403e932126024bbc22c84971e7a20ec79f42678252493c3c3877502de38fc437826709fa299479f40039d6e04a47a28f410b2648cc3c387890eea2d1c3b780031d32062c6f993231b6205bc0b98e3f1e6e038c1b392c725920bc417e83291e663bac0a2837480073adc7a28f410b26158c068814925ae000c29f853d0552034498192d70da613b4073812924661e243f087870efe1d8c2938cf919ea4c5c042828123ca3cfc27f814f0c8208bc21d914f082e206440a82db1e7a0f9442f887108c610ac2d483fa855337cc19485930222065479d8a8b066e05144aa8f0e80073adc09482891e8248cc3c3877f1d32034496b878d0b2600fc0888779000637cc2848751040a0ca40ca930915150a2674c80e71d6e3d142c28f470a760a246d8883d00fe06ea144c585022233ec144819b03324aa415182a906b50a2675b8e991e8a16147a3828901ba04a428880af004601ec97e87831e7d144675b8e990882237c14485851d323adc088819b0b0a3d1c312901d17863cfc14689ad27390a2627682891749093e1278db1090251c2127cf45026e33e467a80c90a22069474c87870f121e2c0c581710ec61dd45a388211be63cdc03e890726424c04127809b0c8208ac230914f1e7e257496e86e10d5603a4075885c8a233d1409b80c9034a136479e87870eea00b426d807f1c7e144473d80e726064b742768a588a2333ec46a80ef02762d942888517107e043a5b2c0ef026e06943c387630f16064c79d8191009e37cc9708f0f142e4d2c7994b1389da13f41e98f3e8a1310c4212842b1e863cfc79e8509229d291e06189e5832237ca4edc3eb242d26b60618df305524aa24c1c5590abe2d92460c45926351ede3db8dff1ee212447b547b78f6e37e42478dfa8f6f125458944f589ea3da2386c7b707621c323dbc0ad076208d48fd47278da21edc393873913061c9c46085930b2211044d689f7116e05749f9802511be2f924d6c7b714061c9c4fe86d11402156c82a89f293071edc50186d1140215ec2bb89f51c2627da3dbc57d0e4e27f44ff89830f6e17144fd498387b20f7c39147279306280c39a872693071b4450089ff0d8227cc7e989f708aa4fcc4fa8a4713e11c9e2be956320d20f64391470d82b6492a368c6f90e1a1ccc8ef857d15561c9c8b1956313f227dc4d683a117b227ec4ed85970d6a1bb425e89e50da243c416d8fee8e1b280c38684551f9615dca04815d27e627d439b86930aa627c44ff89fd13e617ec2e290410ad634344fd470d94061bac37c89f7097a30543108737197e1c346b789ff0d4a27cc6958bd913f2260c360863d089627942cb86190eaa08b43a3885f10ba153444f83890e3930569fd89fe97df1ccc7fa4bd9876a0eb45004bcf8abe417a5e3c8531056202c93882fd0ed92f0606d8d52977f11a498d4bbba14615425dac0e7010a053a089c0e7066e044a5d5c03d019200b48444b4585164f822bcc5790b211f1e24a8b4a8f5f1ba466d42518c3a2c2c3d782508c73408c3e3441b8c72166422586ef0c3a08b45da8c1510ba222429e841a967306740cc812107c52cce06180d109392aae39992368e132a945998b39155e1b2c59a86210e6e1c2464489f115520e841da8a6b0afe170c4db922915552ce62b58aa2966b2ab4aa88aae96672abcaa98aaf1452004453583b52a7d2cc68e094ff11392c4635386c1292124ce17089329617187437f4b01a45223d2511c5c71461281653985c714f127860cc819b07c202f227ac4f709ea3daa4eaca71074e26424d8c61d19ad113e2278a7c93530ea44ce4979938629dc5658aad15ae2bd41e38cb492e30e944fb496f92e22baa4b6d3db227e4f0418f4969967229c24b3caa7132227dc1bd8ad292c3333c5384947936a26c400889c4928716648e84933839e0c7a497c3c7137924b61e395350cf240da495cd0f162e3202491c5650ee1228645088528c6b18d45ec48a18e8e2284942426f84de29aa477c6170c3e264a468d037292e270a137ccb1155d023e0479344814f10240534007800e09ba45fc007195d221600389e0861b001c186425b800e096a439c00718a921960038c30907f001c6364823800e315a3e4c00713a90966003825881f7001c07d44c3800e130a3dac00711dd03ce00380f28e9f001c90d470f800e4e0a363c00722350236003808c853f001c14f46a3800e4ba234ec0072529014600380508b6f001c2db435b800e0d6a34bc0070d451a462b490291fd24ff2344c56910c9199e2b48f35205117fe07682df1a9117de1f3840e89c7138c38145efa83612a22d8c5f50bfa198a1e4c9bd079228ba2d0c83f1045167e09e88768a9f2aa48298ab88a5b1acc3578a048a371acca9344859992263a23dc43312dd11962b38c62888718fc43944198d6e317a205c73311090c8e0908c1a80b30e0402c42f38d821b1a177c47b192109e635a8b0084e7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c650381b111224dc43688a1c8363185c2ac83f90892438c3fb91c908e2470c10980cd08660934040879b243206c2126c3f90c2e1fdc8e184490ab211c406684a121c647241298951119623342cb88e908ae18b42498a19095242e40e38801143a2d1c1ac88091016209c44793b30e06093495a4359897a15641fc876d02661382129c6170ab20fe422488cb119a165c4298ffb24e220b44158747042610d43fb880b112611c48e1876d09420334099874b0f2a06c447484570c5a28640e382531439071e20586210cc506c60d8879b038d0d5e0fa85b883b3156c92a41a988ae20343b6406d8d6a435c27040398c52489476b8039035201b457c4039835201b48d0803883531ccc6b7415783b2207a036c06d14f201b44ff82d902ae0ef478f86a500722b6425e81a9078e0f1450d8a3703e2300c80041a9835207c62b48abe835312f431888a10e362abc44d93a1029246d2036c06d02af133c8bc406d807221b4393806d007203e62e38a7280db12f435586c1007218c437583bd05b201b4a6e94a70b8e227444d8aa9218e20a42f2854d02924e82036c5690b8e2ae201cc3bd120a35bc78f840b0d16502401c8ad70ad22af201cc90515e23b5c4798905077a2bc41dc8d6f1e3e1a2ca0487330072048480d93d1118e2b8456b9147159500e61ae8ed71ade1ccc20583bd1e3e0ee44828039015205bc056868b28121a34343806d06ae33ac0a28b510bc6101446381a90e4e2b845e38ad680db2bc434594090d821a94346868707820f6c0c691c1113a20cc4bc85e324b2505c6a186e711a60d7c1ac81f111e900e61ae8157077a3c7c346868b0d0e0ee448286f103021a8c087835706b201cc03680f900710d7648283bd077235bc2058ed71e3e4e840bd817d203624240be817b0d16502434686870e662bc4483857b118e3114488835706ba087c96749118d820f041ed91c12956227c5b08a9313ae3d7c5954907920e2bc2484caf10ac6241e0cc819b25520f6c4794905877a54fa47ec37103a2117241fc6df107d233e3848ab2918f1c2458c48c5a2921652461c6430966198a3bec0ed05be1df45264251874e08b412848bd8242504245bc27d03cd22a6454870c916b0f4485048b38d622cf2171c13f10d1012602482e2916301246b048a580922292457c04929ed0b0602482c0915b01246064035809200d2434c04910d1018602480609153012446747c180921f0244cc049118d225e02488c4911b01244614867809222f242fc049113112b602484ac90bb012445b4837809222d240cc0491165205602488b08ffb01244574783809222b2263c049098d1df602488a88ef30124804402b809200aa03cc04900f119366a78c7b1d8118ee31888668bff14fc0bc45bf8662156c67343518c2e0d42024c049121223f42e389108b7708ac31d404b8ac6164a024c04b009216ec48245bda5aa483c38b45ad82fa546c0c045a985964db4001453f81ba02ba28bc43528a514464e0870085c703b41718696872708b41d383930715142645584d58596000a229c9f5145a0d8c56643c98d724a5a1bac15d0aea154c2a885fb0d2649b21adc633088e128c24e401da3ee0e842bb940902ba11549ca817d02f61a4c2658553014a02a400e901b021e4ee42298445033606644f081410b1e0f0405892a9261612840d085bf163a256469a87fd0ad6325a1a8c4bd089245321a4cae313f20d8c5184343905a227c441433d8892119219bc61b14290cd618c81d2808f03bc0919365008d0cce18a81d285e7010489442bb8efa2e92154c30b0d2d0a263c3924e848b0ccc0aa4209826a068a0aac12923d1054609b84352111047e09b952e816b14ec0a8400f87922b72001c00f00063d0c09b8eb68007003c0018e7b19f63adc09a812f1e6638fc07780b5001e3adc09a8f33000639ec0978e3f01de04940918a170692547c9af85130b7a19340c88f41112e2aea05ac50f008f141c351400f800639ec1448f43027e3adc0078e99030e3d1c0c18df30186493c3c387890ec61dbc0c2815d1e76011c4f592f5016a02de6778add0aca2b4205ac0b7260202d41478db100123c3c0b78173068a38fc79b92c91e65011e0018e7b001e3a640c28f3b1d6e056c1448f43030e3d1c0c18df3249e1e1c41a8763018613b444681211e7e125c05b833d0ae1003e1448f43048a16147a3800f1e8a14ec0a480031cf60aa42768155024215b441b8a450f02054a007cf4505123d0c12285851e8e14ec2208149000639ec09f804719f633e467a800f031e036479d82090552143c2838155023e04845f182bb06be21dc351864d26ae3c3c71f8a5516ce0bcc19a86ab0dce13548f642bb9e66339c2ff896085530a247a182450b0a000c73d813f2a3d0826220850d04f62eec97a8cef15b9003e7a282891e8609142c28f470a76052475b80031cf637cc0ce8085249e125c3c38f3f0efe1e742868bc304f605442d68329069a0d0c0078f0f041207a2122ceb705123d0c7a280031cf63d042c980d12466142c3c4878d0fc2201415481911be6225c97e914f07ca3cf4231824508560fec2e484aa85533adc7a092330f0e1d8c0688593000639ec8f289e485133adc0018e7b0a4e164452381a50f161f141448e3f11aa0ca40c3819303223a6479d8df305020a3c787834526b63cca144c4db1e89) (ReplayFast.packedGroup 6 0x14601885990b2e070412680570fe1006e09e822500a2006c21b843f1a523214112801b084204942ce859b0b32165c0bb8c0f01fa13b480d840f05e20c543f58ca70f2a084c0e541779a5a034402182250036108402d859b0b3200bc0bb8bad11da2f7c248840d1a9a1fa4327874104264d9c6534177820634b404b81c302ee2f7a0e1c49116950146696805b01ae036c6428bdf175a070c698843100a22eaa0e1c07d00b6166c2cc839b1a6e061c2858c6112d601768a78d2880a3017406d8bad01ae2f7c03e8c85017e04f4696812500a2303c3e38d37225a0bc40c3941f18c101460928b850b36166407e84ed203603b418480511a52103c3b592de824b0c9c662820d040e303c017836b1a4a08741938cc500820494698832900b616742cc81e90f4a0adc111833f19be0dec696843103861d321bdc43d01be006a19fc21d056e088c194859d0b320c9c66281e90f3a1e1c1038c0f005e0dac6928041024a34c402d93611a5a10f400d8c8501ba42c45d642b7824a34c421a83290b3a16641938cc503d21e7c3ca8597194e2d7c10e833f040e0c943d388550f4a303c017804100b61d342e882b70a5e337a103c21d064e3314194859d0b32165c077901b24760bc4653820724250bee2ce859705f6072a1b6c85506b90dae09283699a621364699435d8b32165c3728219086a174a193c345043b33f40928d310652016c2cc85970dca086421a85d310aa1f2c1b641c381a23212092c125043a33141a281c2843b0834092c3290b3a166410e8cc503d21e743c38c85024a2f7c02d924e824b0494129c18302f5087610e8c84849b1434694804300b607042149312843b0494607813f03de0874692843f171242cc3c387e9038108760928c0f03f3137c69941ef81a2033c6968cdf038f087443441c18b361664276850d1a5210a42074125824a07046424125824a070e10c8cfc8383406c0928cfd0652016c17883690f8a1e2c0d34125827e016c1a281212036331413f831500823494653935f0066081c6968b171909016e2ce859900b6321409781350252303c67e8c41024a0ca41a2901b198a48440e04125990a04a4620812f181e04d467e81371a6204945c28046838316742cb82f1062a072c65341b185e20daa0b6c6310c662b0a0abc22f0f6505362ac8639293d052e3838629132504160b687828103192c0fc8fbf117a0ac420a80bb113101b63ac9232802b041400a806d095e12f44a886ed029a1aec9e2815715f62be458e855b140626740a5808105b24ea453e4157895e193c0e3414d802a055c04b810500da188c1fb814d0e6e40f4a3c83a1140626744728a7c829b4a2c0a64157820a005403684af0c9e218c243840b15f60fdc2ad814c820b005403680390e1a02b457d8ac314fa2c74901855b110e04144e4414d94062bec0f7899c82972bec4d48a028217056c2454107857e08c4a654105857e08c41ed94cb064e54a2040c1c50b2e43e43bd86e30fb901b68998af4802b04140d884bd156611242ac8039002a08d41d8808100da49140a480cda2620b9458e406d87f220b403687f7279a0f0c3128b7c8103041400a80391566156425e81b1163a0b948988149248a01b45a14015802a29f2036c3f90d6e20b4415874721c6202c44991c909d20bf482f4015820a06c435b8539002a16940368889010200e458f8b07074a1c0a040c06d111220243fa80150b4e06c40e185a500620b6408282430d6e112412684bd0ab2470c3b6835909c211c406682fd086a041c3a58b47256a026c04087d4820f00e44be406d8362041400a8ab30892209c2d381c10b4a00c416c82430d6e165c37684bd0ab2214c92287dd02960534036810709f613cc1f4835109c2203440587f7111e470c12680cd256a25f4a25410780da06c408280151566209c922814d02960b6435b85970dda12f43ee88530ab211242d381c10b4a00c4121810706a21384219880d10161fdc44791c3049a033495a897d0eb61f6c39f83e9091e16bc208410783620b6400a85a50b4e2acc41388530d6e165c37684bd0fba01b42ac84490dc2041c23887f71122093457d4107886a06c400a81c300620b641c086b70216041c1ac813910221efc9018302821714c440e88350ae212944bd932480db00e408240159566042c00a85e90bba06c416c810504861adc2cb86ed097a0fe42ac876123921da493887dd00da211c27986e10ff2203c2388359019a055c6634015897a06c416c86b70b2e1bb408580150fb9042e08281b110824724085424d8aba0e9482f410b821600e458f410b85b20e9487c40159566165c37684490c2e21641fc855923921da49388015108e10d427987f908e2033432884930bdd041655983b9097a06c435b85970dda112430b83f90ab226740e2837b0b461da493880151082211c01680990ac6149c21a87f9101e11c43b6835909420ef41268253020a017c085882509e61b8466342538942239c1ae822d0ca22162126c5c906b904162d18847101e1db408286b706b2185c224855907f21fe423884bd038a005421a876901321d8403f802d108249c42cb923f00be1dfc403824d0952194c12987aa877b469c550897d05b210643de84f312ed0ee655981b1133a0dec57d83b52a7e41ea1aec40b0b19094e116814e849b209c92284490dda124c0a7822d10b1)) (q (ReplayFast.packedGroup 6 0x46078019038634c200dc78726f50006000801980360172000cd310002016c5d640018066017400c8d2500023104532816f1a52321463084270576015a02dc097017e329c0718cfd0066016c10e40e3a47603c40be40bf8032349402e843d017e083c1088cdf19fa037c45740bf80660004620805b086a087467e80bf0f1a20f464240bf81c60064692805d087a0004620803f00b61d4448d80bf115e337a071c0191a4a01740178c0f005a2eb40718d3101ba12042cc88ff087a00046208a6510c2324c69487790a4213dc67e86e51295038e06e843d0286218403c405d803234940008c411a5a0494698843f190a034402e802f005a303c5d6814302de3184036c151260501766968c8501a2006469280011882016c2cd805d1a6e01b460780e3034a1e1c3f4877512ea055470b406d9a5a32140368bad003234940928d31087e000462081431a6605444b2405d80ba062c08a406d9a5a321408a80191a4a01740b78c0f00023104071805b24661e1c3ba8e1703824b1a02ec11517be01b460780011882038c6428bdf1a5a0064692805b24661e1c3f487751c2e13b402e8425022501b66428d2d00b605bc5d68d3300da4c8a08acd2d0002310463080e703562f7c0428114835732140008c4118c234b406880191a4a06ac03f8bad26064b5c0e0c4ed00ba34b4642805b01a2006469281251a6210fc0008c41007e100c102821714c6337c9548145053a0a6c13641ab80023104073803f0b3a166c39e8789190a00046208d2d01a24dea0a8c4ed0a6d04960928c84822b031c00c8d250002310401f805b0b3a166c39e81510eee124408a815581c234a20a8c59d0b363e1a092c125040d00ce00c8d25000200cc62041259a5a034421880191a4a0004620805b034a1e1c3f480571a5220ec22c914f09da4c0c5dc812518c1015e2cd859909ee103a019c4ed09ee017200cc3690032166c2cb842f07f6006c69684631a6500662178c850fbe1dd40008c41003234c40fc8c0f028600cc06780d103de054466f8d2d198a3184458824519f900ce0fc8c0f00661f9c00c8d310002310401f805b00be081402b8cdf042a083c67e8ca7062a408202bc001188200fc02d87e70066017c10280191a6207e46078143190a1f7c3ba87e90fc221a4696805717be035c4698d29264e53041098d37198a329c0c5829b24c23184194815480af006469881f9181e050c3f1875b0fbe1fa401981131a52015c06d85011759044e2cd85990922103200cc11300310546064812582de2eb2089c0330fbe1f9c642811318c232143f08789000231040b7883d1759044e3ba8001188200fc02d859d0b36039c486873b1a6e01ec042807f17be2eb406a80bd032a348c0898cc50536337c067821700bd015e3f387e50002310401f805b0b32165c21d88d3040a017c0698cdf159220541108cc519fa015c65340f780fe039c39d401989ba303a000c0011a4a0da4092801901fa303c00081f91a4900660008d250b3213b4285850d1a6e34a421185f70fb620e400c8c6101ee15b429d8d3281ef34a42478d2d0037162c69d40198002349421185990bee1f6c642805b03064ce45ef40018036337c0008d2d01a6016c00c8183030a061c6428bdf1a4634dc14590c52699006600d8cdf000234b4069805b18c2006469b8191032632145ef8d23218a1e8a070c4ed229d006600080190ac6163a00cc01b19be000469680d3024a2e1409f8c85003231840708c0f01de03f480d851926ca141c023830d1a5233f46538043084a273200cc0011a5a006c66f81250b36061c07b81851796060c69b85191a4613b45ef8d2905164c143b5801881c300bc642843f027e006c66f80011a5a034c02d80e1000a021403f8bdf175a298c1029089084a0a0c69440e181ca321401780011a5a049402d859d0b3648cc3c3873b008609ec6944001990a006c66f80cf000234c409f812500b62e142ce859701c2303c07780fd26ca141c023901b19fa0bc41868215034a1e3c65340e182a234a4021801b19be033c0008d31027e049402d802f034a1e1c3f481c1024627ac070802718c2025403f8bac82a30004698850d07a5000621e800103560542009c59b0b32109c00941ab805e00b46078bad0276037403c4151886a006c66f821700023214067843d035634a41f5930b023601e406c8bdf007a05420d5c043019e049402d859b0b321d443a0878d0fd2103c27680fd2166303a000c01b19be321410280cf00b610d40008cc5043e33f40bbc35d01671fb48674001819e016c2ce859900022f7c0c78d23050a079c028d43303550006020859d0b320a1c0f3879d0f421d043b380010165006e00d82b719fa049402880fd181e093469882e3179608141108c6102ee329a126c12500a203f4103405180360adc67e843d00a20934698405181be04fc1718ac9040a08846628051194d0ade112837a849b006c21e820709da037c02d813b115e01e45648cfd040a08846628ca700a234c410ec6e5086a16841ae401b8036049410e88d50b1d08766988207981e070e26d8d3281c316742cd812301c21cec9d8401b990a006c67e8d2d087e04fc068812500b616742cd82190866070c653822100f2011406d8bdf175a00f4016923f00fa093439d80e10245070e10c8125006209345e580fd18c2303c0bbc2bd05f5) (ReplayFast.packedGroup 6 0x14605f93b08087000400c801300f6010c06080510a4e00b463e80cb185e00fc04a40c180020144a388459019204e4016800102e20304276914f034a4c6c3c58c772695030609c821c80bf15642af8b6880a301440b8805f01923134635801b817e006a02fc1710192162c1048c73026a032401687870f1602fc63f812480a30d7c016817118a6402c63e8c2f00fe02fc065803f02561d5c3a0809d0852116441d8c8e8087010c02880e319290146060813b005a10f409c817118a631f41ae80cb109e03dc5a3803d256a2f4412480d918ea086c03c4043818205c40288043026a03240d687890f162d1c3f6835d18d6248494f8cb704860cd2021c135019200b467680f7008608740708ce480a3032409d80ef087a406c17880ed06320c2c200821907de01441f5807901e2017c67240f1826a16742cb81eb035a0ca43c493650f2a1a5c0e58b8081bf04d40bb40c181820c6480d40c182760d7c21e822700a201e204acc95027203da028c4b128e1004e03d8013028621a4110844101be2b2404a80c1005a03c40288c8f1902322c63c8c7502e20a0c6298c2f00fe04ca028c0c10026050c4348221040a110406f8ac9012a166406481151a0e352c6568ccb00a2310c5cb879d0f0e20f2028c1350b3a16640778519065201440f44133808216742cd8599172e039c3a1411582e2162c08a8c730b1604cc1e98d6a826704d42768773024a0a0c6b54125988e230441d41159a1631741e9828309da1dcc61e40f180f60304009814310d2110404a80f11a0e2e0c64083ef019205c42c28c5d1a3a0a3461e901b01da0c2c34b850f0a6d03c602f80e38b16327a02fc429008600b4102859b0b32032409a805f0fe6103c2768a0c8183004c02bc58b1789004e04a801300ae2ea45de8bb3176e04e4071405781e2030409d80df022a19844c28171026604943728d071902317421e80ff1592015c66041338432084c6514125886a16642cb85d30fda21543c587cb024a04e410e84ed01fa406c19481b0824b320406482cc822b16446ae89db1ad5044e3728d1e81e3030409d80df1aa2344c21e82191592335464a80ff02e231ac6bc80578192198402b40c1805a03046b18d0b188e323c21a8c7b007e032405040c1805a03c46458c2f192a320432683eb007e0d7407b884d018202fc5e88c532616405c047829b274504266838c43007e03da078c0c901fe069407887870f1602fc3f68c4d06ba30f207bc435014103c607f81a50f161fb40b88c5d06ba31aa05fc03f005a16742cd80f680af16742cc81a5253e1e1c121879d116e0b2a009c09501be16742cd85990852037421e80f100262ea45de821906ba21343f4879d081e015c2768b95027603f4564832903d22e8a009c0ff0852010c06f802d019204240508013041a084c66083911945004e02184290142167400980bf09da30f409d80fd15920ca496c8cc082130324214804301be344c6bc8661130a273465b40ff826a04dc68940f181e22e7401680ff192a04e464040ff992a10a40218c810143086405040f1973a030464a84290b3616646408bd106ba21343f4840f00ae13c461781911939037621480431766341c6a8802d043204e41ae885500be0324645409581be16740b88311115e22c4112913d087a10e46a88329176631946a5802d1916032409b92d725b2310c1a28cca80f7304c5c8843d005a01ec41d83fd182e009c0788c0b012a302445882b7183e2ff45fb8609019202fc106821301b9025601680cb17fa085c021859d012a307c09b80bf00262fdc276813d142e048c602832925b103c641d8c17012a307c09c8427008600b410c835d10aa017c0648bfc81430db402f407b972201ec60480a117f902fe01f84f70025028622c80a1168e1e2406580bf0412302a05fc459042e00c46008223107a2fdc09e84ac8143032c01691a503ae0284990809d04862fe46008bc9000a002405f8c0b061e4a3205fc13506f206b43c387750852305c1f5930b030613b470b8bf680f70bbc05f8b9117fa032423f8459026e430c03d40e381c2087203dcb7f264202745e4807b053e4d1206ecc01226a3012018c59d0b2e09240e487970eb6028200cc001003200c2019c5fd04be1ed2018c03302ea2ff401880bf983e02562c58c26806705d46094031826e16742cb809514ca008c07f824304ca09ac0ba8c091802305c0678031041e010c21390ba8033000400c843d09020bbc04a8a65004603fc121826504d6097c01980bf09b62e2c6bc886511bd02fe017859d0b2e35d46788cb91ace32640998427019e083c02190ba8067006424080dd02e6025401180ff05de02fc072802f006632645c6812f01c6001c0788bec8067006404a802301fe00e42408c9302e60bbc01940f185da191c05e40bf98de136c635858b18e5006600c817318c900666aa84db1aa2006401780e51916038c05f8be081c716742cd803d010a1cec14440bf8b3a165c64580e3048609941358ce1195a02fc107923081c7322c0438b8701ba1d7c8f980f10f2202fc0718ce081e3322c8f98d55244611643af808701ca03743ec80f119c202fc3c387890efe1dbc08482f10b0a356429d856102a61be413340f1970e038e14f80bc817f033c859405da43e332a02dc041007e00f45e68bdb0b3e2f5a019c55505a100660978c8a8003))) (q (q (ReplayFast.packedGroup 6 0x38f471b82871ba103060ad839c817f0c7419282dd261102ce73484db28ed0286456939c813f1b2c26090d311121c142ea85db1dfd02766dc8ab6812b0efc8fb8008810f51c433540819422422203fc94f239101ee377893480db1214565405d8ab20d4202dc11109e900ce2fa803280af0f6c04040518d6a0d62023c0d308f5010e35589288083156413c403f898e09ca01ec693109100c63768caa805b3d743728f98804f3df43728fb880371b041e389d3292d00665178a2b0ad228ea006c68f0d32147a004c00d1f260024016400d801a3a3c0048e57024e34f40008ecb003600640d287870f121dd43b7886f258e0d9c25d86b905ae0d8494187b904260c0200ccecb0036003474780091cae049c00c84331f1e16147cb8f95034a137c3c38f890eea21bc27684fd07a63e2a00ccecb0036003474780091cae049c01792ec801300347478ecb004e3e4c0048ea700364c0c27684f71f163e548a784d91f110026765801b004e3e4c004800d1d1e04a469e80011f2a16540c58e05034a1e1c3c4878b0fd21d8c3ba8b47104205bc6df932112b601f4980845908da11bc230864101363e24115843d10760ff43a98f8b07ca006427b895d25ba045c20786ab01d603a48c64027804e3e2421f8ecb0036050c0068e8f006201b475340279d96006c0068e8f004e13b49818ea7006305bc0184027801216147c78f9508c610ac765801b001a3a3c09481a5166e1e243c687e1100a009c28a8f8b07ce17241fd4031801216147c78f951d96006c6df817d001a3a3c09481a50f122d1c991818b1c0900262c8800909da3e5c0068e8f09fa3e2c013c14300a500260068e8f1d9604a400d81a50f122d1c3c387750b224c0c70b8ea7001205bc7ca8dbf25de2ee47c4845928d1004e6778ac2801b009c2c980131f2604fc006935e8037034400d8f8e8027009c2938590801b00340138592801b009c2c88ecb00363e542868f8b09da0484006813f1d9634fc09a812f1ea6011c72b400d80263b2c0138f97034a1e1c3c688350ada14ec75381831c0a10a40064013804e3e5c009803d006214347c5849704a6381201ec0131cae009c7cb803d0306381424b8f8b229e3e2426f8f94807b004c0bd4031804e164200dcd3f019e03240618f371b7e381400d92a908fa120c14f4013804e164480d813b004e3e5c69f85131f16123c24b8f8f1c0a063c0c188d902fa4aa40098371008d009e0138f8b0a2600c2013c03f1ea600c401e8e571d9604bc01381a512e61e2a01fc031030e3a9c01e8e571d9604bc017813f0af6009c0d287870f1a1d8c2c28f8f262e0d2c4f782171c0a08147908f37008a0a6c1a29354807b061c753813f0af603bc0c980fd03223e0c1948e05007a285c80d827f1e420bc418a8f89051e3be42d385bc807b02147658f53026a2d349f08b4509220a3c79b8f8f038e3c82018c57b1d96009c7c981370062064c07e818703223e0c1948ea7034a38143c582810f8a0a3c790834526b63d4a018cf93005b395c26d8f94804f030c0c88e048037021c06a80bd2446006c00180d51a7e009c7c4939f042e11441768f8b1f263b2c067813725cd009e21e83ff11b9006e9118243010e03544f18ef9255209f415f829b11ba11447908f891f1606bc9a7920f248d004e7c18ecb1d4e4044178827d1ea604d469f801b1df200b4790801303462d3c01387871d1e000c3b182b90dfa090c1578e05010e06e415381910f92164a016c32f258a0dbc38b401b85e234fc00d8f37004e034406480c31f1e36fc702826326ce0a5c3af869c804f09f409a81a313d21e1c790876305361bf4702401b85e209f4067809f13d2090c8038f208033109c2168f8b07d63e22009c0c3019e381414d8f36800b000400c807b002600145d98ce10196009c6a88c8b005a05c41888c652036006c621402d99c2322c6838031188600b40b88c64805b03bc09a8217019600b42ce859928561e1c3c4878b0f3a2d1c9178921256a352c65682430a320c640e9805c806333846458d07026a032c0b8805118c9009e6458435176604dc0138d0702e20c440a08c6516a60dfc5a888770446332c6568041049203d2013c137086a149c5d980cb005a0d7c1ae80a101ba04244278041007a352c09d8b4719962f8421c80d900f2060c10d8c65124232b2002c0010032004c03d8005174e009c0188ba9173a033c06f4031974e05c45cc8311173a033c018901b172900c698184ed09ee453c5db40278032015c5de400580020064009807b0086009c00280311a26162c68f4005800a00c6188901a800b149c21e813b19ba320421a821701fe001403c80d917b60f743c68030800b320406582170a4e03fc21a802d087a16642cb806f0166174432780310f121e2c5a3811f245e001402d8d0b013a116422840319902149c07f85ca804f009c016803102e202fc065803f185e30ac21a8217026e4a7c8448243049201046198333186d00fe065802d007e04b403f851718a501fe096803f019600b42ce859b00fe039c39e8094817f31f462d8c3b01920b3405f8786812b10d410b874a806300b466e8c3d18f632040658217086a4bb2013c09502e2009c66e8c3d1902317409480bf0f0e032c0d240278b16050c18893b9004e4f2c22c84ad040a088c0018031197902566768c4d192a032c094817118d6) (ReplayFast.packedGroup 6 0x242c31882d907460c143e68acd02821f4c0a887ad0776271207cc0f9026603e40938039296504e62b4898c81f304e407c83b514f103e60938139076a03e209cc1392136228c0938135025a045409e8ad9128224bc2e28155a4522b5209ec12b0e4e0b6435c81392136228c3e983a1024e04d40968115097a04f40a881550ad205dca6b89b882ef1eb41d089c507762b8a0aad4dd02a7110c4e24151a136228c3e8805702a253746018aea82a31bac2b481f123562aea09cc12b024e04d43939263078e286c1d0812b025a04d43938115024e050409d955f113a33bc09c86b905b212f460188170d9616045718adf2936150a0a0c727027604f66778cf2827708b416c9263071e0f04a164139a3662b32096c455025a01249f988ce825b15dc08a873710ba0b9c22c8039025611540ae8553027204b430381db037904e603b806f141a4602096c85d03ee23d203ac19b033a406c03a412b826a00e409381150e6e04ec0958b01027104ae0968b012abe286c09583c701f104ee2bb954b244904ae91293f90bda171c50d8aa919a204aa09cc73700720b2c09381350c62045409682f114f2266456c88ab045a184c9fc8ae3155e165c0d48559098a405475a41358092552457c412d87a24cd2095c941113e171c56389930dbe0a4447a41278e6e04ac570859727f22ab4093804915ea2bc43608115160229dc01c8997045a1bac4e18bf511a218fc44f93d5157904ae39b804915ea2bc4360812b15ae04b4ab28abc825b045439b804915ea049c53b8af10d8200e44cb89fd07460b6490089c302562b5c1ed822d113a226c3e7838f0292500c56584c10b022b82095c73700922bd40938a7715e21b0401c899713fa0e8c16c9201138604540d0895f106d049ea4e81158e6e012458e8a61024e04d408a8af1025a2b84354859713fa0b5c1da87c102b63f8c8b58ad707825224468411582760ddc09a812b024e01245308b1d0282227409e88f715c623ec1a489f9158e04542e7813910661b9c29586eb0ace130422f8d1d0b1224aa0a0c049163a04d40938a610e6e40dc83183c1275e333209ec13b026a04ac0938049163a29843e0889b0dd6171c4ff8acd15b21304435413b8256049c0248b1d01da0ebc49f935d029204ec2e38aaf159a0cf43e08ad8827705245638aa9067a04e63e08ad2826b1cdc51a8a23146d04ae093812b025b056c49f412b824e15ec1da815b22d601ea093c049163a1cdc0938a79146e2b8c57883c516b2165c318889f11361f3c095812d026700e44cc412d897222044a984450a8a05246eb412b80922c740938a790e6e2bc451b8b59113a2b8c2cb82db0dd6298435a90c6824f1cdc48b9566824b012439c411f845a112c3759263296e426c44d85ea822b1aa435689f8821308ac1178988816301b4001407b82f605f480d948280e30b6435690c6809301c407f8d3500e203fc399873500921d74622860f0ee225842ba80b1003a22cc4448fed0212115403d4109946e29e4878909701eb0f844a340b18eba3114307877112c215d442e80ed05c2130c03d947504de1834571407b988a018c409875d0c1e1dc44b085291f6e157c07a404981fe01c4399875d0e6a311430786b10ac634d402489610ab612f42b2844b29f6204c448888f11121b5ca3087f71016209c7f6894727ae052403d93690c920f043d88109022a287c4c4817f0e46513c1db80b0822b08bc008885b146104263ae86b1146e29e44cc90f107424e84058d4e304dd01ee12e8a7915d6166403d4049a12e03fc03887330eba34d439a8c45009251d4137860d14e5012607f80710e661d7469a83e1128e1c841e0856310ba00849ca8735188a183c379937f0e46012425c80b101eb51d413740b18c1e1ac42af9371088e2244447888900f605743fb880b1fda51341d094e2814f2ad43b88ac480e315f4a39862d0bf61b6425f83df0e6a538407f9097021205240388af115ae140c5748abd138629dc35385990896029c56580b10aca42142509291155a45844168bf30f25029e0a486d9097e15f4a399443014e55b4556407182121ccc07f80708163112c204856512724a42038c15907be425c36c84bf29c215f408a80710162067ca2181112aba183c2e28ad9157e2b344e28a79045e206a053cb3b011e48d2038c57d28e617ec36c84bf212a0f7ca708329014e13b4a2181211676023c05e942909122a0c038806f16820b4412082690b8a2d4c07a8117155e289c54d40a78db212fc1ef857d00c6163c04785c5033e0444053411595da2b5455d860f0ae61dc2053caeb15b22afc56689c50d9e029a084c3df0afa51cc0ce8b3b02fa1b6425f90972806066c08e8179203616dc18884cd13ce008c0148d3903f903fe0ad83d90afa06740cd90732552519c80d817880b7016c7b48e8909e23a0207bc26527a503d62fe85ed04ea09da078c0ed055103be2cb83f90892185c11684bd0dde168c0e28419108249c4389885881d70b840e640e99fba264a071c9c9137218f481a86c11389030606e80e30cd20b7c06040e385be03640ad839d0472036c0be402b847e00aa070c97f130e26744c681e31329037e10f821b063d037616f86f7095e29340ad955902fa17d42fe887281b308942d540d586e20dcc03c405780ae22f47df823704760ba445d40cb9dee3bc417e8f4e8193)) (q (ReplayFast.packedGroup 6 0x18aa106c03916e9016601c805882cf00e40b3420980725472103c039222d081601c910a83fb00e45b941f980722cba092c039024907de01c8ae483eb00e448941f18072266a0f7c039156107ae01c8a3883d300e44ec41e78072271a0f2c039150d078e01c8b2483b700e45bc41d780722c6a0e9c039167d073601c8a9c839700e454641c980722dba0e3c039152d070e01c8aec838300e45bd41b98072299a0d8c03914f506be01c8ac0835b00e44e841ab80722d720d4c03915f5068e01c8b42831700e4579418780720efa0bfc039140105c601c898082b300e42da415580721ff400e414d80722b6a0a5c03915ed05060249236827b1c8c16c83a509761ae409e86c5028605340a0814a829b17742f3887482971ba43a4838f0bae3fba0a1c2d90dd2227444d90c70e8a4dda0a0c141163a04f439183a505b21b140088141028605240a584bb10ea177c2cc9201265641042b1885d0aa2154c4d988d70d260d5a0a5c5d50c361874307898702961c548208563252628f20a5ca41282615220a1c141027a1b1439182d9074a1ba425d86b90286175c2ec90c7111e1c042ad80988287050409e86c50e460b641d284bb24ae21d444485e71fda0e2c04c8e131639050609e80110a521b1439184bb09da01240a1857d0281050e01c872309da1ae425d813d0d8a14a40088143074a0b6437485d7218e21c4447887f0e0216fc9dd414380920b641d28575028217641e0872d0e5617ec9964141a2c60b641d2925710ea22242f385991af23fb41c58063078241a452e413d8e460b641d284bb0d7204f402481410aea458c0a186d3029621d42cc896e8297183c2ec918515e1050e25d8a5f0b321b3c43a861b0c1e28fca8c8af082830e940a08a570ab646b44448827288e29220a0c04915b21b4c16c83a50dd21ae42ad871f235a50d428885630aca223c1e0872d079219da09ec723028204f45348e1314ad050639186b9028229a49f98a3f29e229220a0c723027b24f458e40cb81960bda018c4c10c82159401886710d02138a09ac04906e9047e01c90be822b00e42278afa812b00e404a410580721d7207dc039159d0386070898e81f30f6c29181f3098e056405d8fe681630b2c05840d38c3e16ea067c2131bc502ce09f80fa81430414a50402b85d600ac1cf409992d22b72043c649009241f2040c643014101b624f8ab680bb1bac7e491830fb9011e4978a708087262415a89b48073010c07c9563008e021c57880f9007217b4a3c88f2807303e4043805d008e00e40368c45076a51ec634893080db03e40219533010e011c83e8081000600e48ef806d1dba3112036c377187e3484099806d09822bc4362953706ee045451a8c3f05ae347c6de87dd132e2b843dc824b00c902360a1935e810f021c021408180860204043d575197d0206021803915560b2a02ec04301f2293a027cf791efa136c726404780862fbc021864f01f200e403190ed0596000c50485c71155010e05980f9008e116401c80430b2a51a44d59223009e164c02e8135027a05d468887270af62f7450680af03b6408468d80231642170497e8b630ab202045a4405d808e116401c804301f2188404389ab0b2a164c046857b1419011e02180f90b2a03e4021859300ba011c2bd8708808f03e40218593007204d482e903d05421a1c0ba80ab0e4e15ec50681db2042026468d80031642047c53f80d317e2172c067878d100a011c7b981e51e09034e7308e2d1c6a38840698afe823f283409f8079087e4f148df88f4813300e407c80430b2615ec04c866a81df3dfc752853b1ef902cea9f80f9207a00e402181350b2a164c2d6857b17ba229c0aa83f2811b1bc4310866b27b2036c0468647059102665068bdd05a64f0c1b2853680bb04d40bb813c8087050401c8135027a05dc250813d008601745398a77095e29ac0a68a6c80bb2814021c05d00862ae42e38abe80bb01740218135027a2af42578ab9154603bc4f9405d931a010e09e80431332264c25094b3029a265c257898a808704d4393822d0c7a04f4225856909421bb416c83a300ba0f1c1e280990086165c0e2875510b21d1c84f87a910a612745f582568087010c352813d146226fc25e922909a62b7a04cc6190c26187c55484af15c101761d1863d0ad2498c02e909b0c32228c38e86c115c5017631e811e8087010c07c905d28e203e438581350e0e18a465f905d027a05c480d817702ea2cd4224855914b63eb46e58e951d52306462c8099281e4c0a021c0b30a4e04d402180f90e1632fc82e84a1027a1bb425e83b502ee2cd4224855900ba35fc4fc8ae3029649f453986c10c620b64aa240b381f24174a3880f9016639a46418fa882ef005457340779b7a3df42368f6480df01dc03784b682ab050c462413d81f23f2c56e813d028303e41da815b126104f607c95330e4e04f4538813d18722b4c01c899115b205040a8c5c302a9050636083a305b248044de413d81f23f2a09ac0f92a65021ea51840526a2021a099c2cb1a0a000a096c67b104e1532095c6cb0ad618ea093d3a324ea07d445d41158d521ab450740f9822a049c095812d026a03e401c8133293a52cc36087270b8e2b4c53982d90746000442187d1113a0502099c127025604b401c8043026a045456c899915c612f4099949d14f104ce56c89ff121e) (q (ReplayFast.packedGroup 6 0x24f4517413d8c362c9a01cc1a1026a00e4112828f034203fc168870111123fb4391813d1a2a114ca308d2f11b6099a09ec2250e4604f468a41a185a6068458e8c2513fe089422a845314a212ec820814311361d147ee8a79111a2662169ca6103422c741128c2508aa0b8422984bb208214a42b5889d1136205c3a284ff08ce4dc420382d31942454c349916682ab0e840aa41a1963a08946738a61194a45a20c5c1a103150196032818a854f193c1534287850e062a122c2450315097e12f818a8163193c05843a39952062a060c0c10315092e327824a8217042c0c540818102062a037c64f00dd04ce327813281bb03740c5439f8b62062a1cec8c30315041e083818a8737193c2d443979662062a1c8d4d503150e3e442818a870b32340c5438397fe062a033c06703150dfe853818a86f721940c543799046062a1bad39d03150b06160818a86e7193c81f43718c9e237a176c64f05d90dbe475818a80d301a40c5436d8cca062a1b5c41303150da6a2f818a86cf4ca40c54365a73e062a1b1c3cf03150186030818a86c3247c0c5435faade062a1aed56103150d6e282818a86b30d940c541e183c2062a1abcff103150d4e1d5818a86a3218c0c5434b9192062a1a4d3dd03150d16a94818a867f4f0c0c5433daa32062a19cd11d03150cd6387818a86674a240c543319032062a197d38503150c9e34e818a840f193c1034323a1d2062a18ed0a903150c56417818a824b193c09243138cbe062a188c65d03150c3e32d818a861b19640c5430b8cae062a184c64703150c16322818a85fb18940c542fb8c46062a165c64f05950b1e163818a857f0afc0c542f98cc2062a17bc4af03150bbe25a818a858b0b140c542e98966062a173c66303150b8e335818a85c334bc22a8453044a30943208577026a4fc40ae8b1d00f601d4528856b07420f0438e889b0e8a2f3c65042d393f628cc1b18aea85a3089439383a51a290a3e359828e80c7018c15b42b985720f0407f81e7138a038c353889b0e8a0b449c6886712fe26f42ad919685a303fc15c83c101c6226c3a281e70e4e3f744bf888d0e1a07ea15cc1e728aa42844bf82b90c3a2dc407f8727139227144de89b90d661b0431e8b1483f727244de89b920a626da035c1fb00d5050e3598142859f012457342cd80922b4215ec0491585057e1d6815e80cb4e9c03240f781b603da019c605006503a63a286e910d603a215dc6e91fba4a0c44442b987521c9a15bc0491fe9062e15b8af503162af415c8acb08aa2b5c8a08ae085732bd40c582b91c262b5a15ccabd15ea062c35893f329e22ab215bc0ff0092558c62242b18af601f61ed807c855f0124ab142478aee091a143c4af0b2a4f0c40a427384121c72123c15d0339087e224844b1605046e36086cb159903e68f8814a817316149a2819c8137061c0be407d85ba0c8c09086df0a4603e410f8373033e149428f80b911a5015603e872f00aa026a078d51702f101961ea815b22761a547e186f70d42042c0b280650af6046c0ce922301e101961ea826700ca03ec143810b163a1b2c0fc81af03de1e140a64065848e0194143916b1f864f7c085815b22760b541d0827315a61abc5f98a2f156e1b34300427397e6153c139872707420abc551898d0aba30943bd42af8d9a313a139c3a109a228a2123c065050e3f0c9ef810b02b644ec16a824704e60abc2b48711154626342ae8ca50ef50abe2b48ab884e70a1c08593df1f86259a123d3df050e27dc03293df0ad227ca032c0650c8e056c89d86950ac60b3c58e4065a2d64f7c0858287048e2224032827307422b7487b8a1306a62c3a032cfc322d62fcc03283a1244e2be2123c82702160a1c123827315ba41645594247963a01967e1916b27be056c89d8bf30d2a0b541d094630b062b3450584530dfe223c3dd8065130e277c1238a3080cb27d44c78065158d0a1e0ad83d516b5046e08d819a8193380c06482f91bfa3c641438f308553225c1cb421d843a06c2153c125000504de09b81a506261e32150d3f327dd0a7e2b48db885170e9c61641018946111c44888890fee1fec42b8fc9267e11d41ad81010d0a41ac849828b0e5e1dac5e9429d870a0e0c27541a182ba15dc2a985fb0c0e5024265883727e206840f9939b07b641fc158923b17d10a5e1d6800882bf057c9c44291952a2a7c2b48a84851f1a9c4ff428d8046443a144c9bb238a28b204fc567013d0a169f488f127750a0e19c889b074a47ac84c8fda8247007c0b4812284ef09dc4ff814b04c60acc8378aaf0d660ec481590a128ca28dc1e08b1d29da09e62ae87fd15b109de9c6826284eb090c131c64f04c5049e325816507aa40cc05d812684e70f5c133c14104cd09a61d3841a84cf012435e857d0e56558c2c8859304ce2a446594267811e4d140cd801f26c903c60bc817d01e2043a058c1330162092c5cd860f12450996024857884c7049428440c1875a030212fcff72a4102c609280b084af119c53a42538a4e351a126cba103d5092e10384d48493156c2af8b04848b21740108553252605e43af93d9191909063749192807300e42df405f8072017a11fc0392405007601c801c844f00e44c1422580720cc2111c0391495087601c90ca843700e467142198072325a10ac03923ed084e01c8b76842300e4168420f8072) (ReplayFast.packedGroup 6 0x69c16b863f206a1e1c44e877f0f86053c073833a811b085404680a0815f27c45d781ee81434aa4625408da2d60852043c0ff042901ee012804c80df046ca6f406394fa27249bf8a02809315dc012c4550092009442e802100c64d146814063804a217401080490b1e05740438198804b217411b8025272a012437a815d281202842a9819b03321a2c350869307b60a942dc81bd083e018c91d807b021e03cc037407b84660c64099406f821a00e402d881280c705740bc817b04d60a82024c6f500924fc4a04868b0d26018c037858f00f602ca037d4090d261a8434588370042057437a8c930b1601ec07e88bf00de0bfc01c8e4280f704940c540638b26018c2c84049809220dc010858f00f6091c043cbdd017901eea0486930dea01242c7868b0166217c41b815d0aa617ec30385f30d424fc40c7834d037a01ec043817d17ba1ed2043c18700860c64122407b839e01ec13580f080930124031c13f26bd012641b859100424d1412381850aa6181c2a886a1252620dc01289dd00920084031834d023206f4037901b063203ac4998043066101be0bc817b04d614fa031c3e301fa2174010888d02c6524c2ff405587f2157c238404d80c6021c02680ff055e0972026cad9029601340318abf0c1e03fc22586b103b2156c25e888f1112202c41393b30092099c13281490256149c2728103015a05e2026c063009a05043178275055e15f4024814b01fe09942ad8533157e112c0378bb100a901be037837106e60bb46e5820100063864392845a80ab183c1028fb515d606d44a38a3714f2150411786b105b6250a026c08700c500c6341894d120608d2005c28f0e01001e0f08049056e15f42c9808d0afa01240f09523000e03fc0f082670302002c1db835d07be0e8435f8353026a084407a81051a6a204c4b0826f0212186c018400b809203fc0f08267000e05e40c481850afa164c17482ef056e0d7436a835302820f7c09a8305007206040c38bc3141a080400584050099002e13082110015013653f8375015e01340678054815f3b147378d9f1bba3af47138ecd134101566a281b3009a189c8368d84809b030c0d287870f121d8c5a380551b2236646db83411b75001e2be804901fe0784133859305de0d7436a82b70d2a0d4c0a083df026a0c1437992a92a4602bc00381730642013412f872301622f0410880ca8163084406480f4800f0d3c0bd9111000d02be34f80af003e0d3a026c20d009a0dd4058424b874a1c9a11aca6b05b2255a04dd2230135024e15f82ac8123024c9a2809106f5083610681871171083612c825b0301076e0c388a683af05e45c793d88373415482990510c3a06e40308689133106e63448aae816f34d44b08b1d17f60412009c0b70025024e0499344836f3afc5c9924e819b4e34a3280cc8227019415c40cd911a1c34066814b02260b948988149036b2abcab68ad88227044c44680cd02960a3c386824915b212f4850955907820b5453091ee819b1c340da81ef019a01940da8113111a22d4aac82d504360534104837700721b0435590351136156468b93ac836b044c36080cd076206d40db937111123f2412589cf057106de3559371111e20cc44887f70c361bdc19a8363224e111404b80390dce0d5c250847309b211d20dac88d0e1a044c12586c12ab20b542758aa6822708d457c93a9036d03360ad80ff019a044c147870d036a092c1d888b5155e09e4a768a36836b092c14a83b102260a3c2e3894111361d1476887fd15a5044e11a93a905322234393870d022607240eb81b9036a15a40e941b58d9a22340e4863101fe07f438a889f113a215c0ed820d0c16130456686db03a606d4342864b04ed044e01c82990d821c9c356863101fe22340fe90a11f860ae41e0812506ee5564a4b8d4702260b5444d852710e221e42c880fb032613bc745429981fe06a214ac5c70e1a2aa2125c3c12141092612481c90ab2075a01dd255111e202c01d412b80860252058c1870301020617e839d010101361b482e306ea31a2021c0b1009a04ac1258263024a010a131c12507a20ae4165860f07820e6c00182b5130e4a3c44d874504c611540ec903084c70b2c001839b090a219c709903080870b2c021800284970f54095804d0162092c53e826327e629ac3588a6f29e229b2131c04d07aa02c409583db04a3287c53e8a7114da1b347e9424b88aa0f543078a7d14e229b482882078ab629c2095c04d02560f540d8412b824a092a026c04d070204ac10383db020904ae02680b103520944116804d0dde0f04318812b029a06bc22593fd113e394c0fb412b8c2611549f981ef01f606bc251812a84a301340f8413382ba15dc9f98b0d0331013605883c104a20a54318804d02660b444c3413387b60a5430783c104c604944a08b1111360e843a2952524aa156c0994295878245441ed899d29fa28ea128c0b1054e267405882a707820494001839b052a0a641ed825107260b6c51d42518d6253a42ad825105aa2b740df81bd106d0a9e31883c1009a0b444c383db05960a9a168d28f11361d1416d86cd0c6201341c086b109d64dc4a82898b27e62752058c3e107be04d4131812501fe0b2c00180b1010e0972014c3b705ba00a40128933039e08cc1928347099a1a8a112c68305aa19f447c405d80ba21f20d0cadd14e2))))) (q (q (q (ReplayFast.packedGroup 6 0x2a3a080c00716a903fe00383e281ef001c57c40f5800e29f2079c00715a103be0038a5281d7001c0d440e9800e267206dc0071531033e0038ae6819734640cd40c3a2d6033404340bf944236e451240b3800e2b0a057c0071391024e1848092814f157482f901f2071020e06681b0808b05340228971019a29c2040c215030e3d4203ec55b133d017e116822f02e1014e06d805e8053000c0a2807d141a2f749af80530a6e0e7c171843f186a0a1c1be80ed009a01244d59359010600a402fc0a727a500a619482f1073e090c17e808105ce17e40148315015e017c1138f270b4e2382057cf0b1e560b0c39440a786120d941ed922302c1020e171817501ee2fa40eb8309051a0b9c2f883db0e9e065a03ec003028a28345ee935f0a6e0b8c21f8c35050e01344d5869f014a278c0b9816f017d01ee4ea814c808b31240a6404388d2013201ac1f9034606ac2b28adc80330ae44da401799de19b2001c0492abe030c00b8003003229f4536860f0ee2158c03d40198186005c00180191c2629ba00cc017000615ec00c80c30a7204941038fba8033005c26b80038006006409280350ac6056c7e2803906ee03ba01ac0031f8a0064092800300720ddc2bd8f7e8033030c06693df01fe032a001c0ff00062b0c29c80130186183c3b8400381fe14e400980030186183c00c80a70166112c45484650292010c8ce401980321c9c06180ff02da1f3444d8745113e130436580030e1a1ba47ee8b6b131a0e842258465029203a44c989871ca60b948dc401980061c3406180ff0a72004c0b68ab5131e27d422586b31fba0ea402288910aae052433c86cd0f5e0a2200bc0070702000c061860f02da005c89c807d0106092c55c81d9003222242228fc9006a03aa041c0c30d6201f406191390c1e20c44dc86e9124e2cf4515888f11123f2491494d915762ad42cc86c905622afc39384bd00e101f606191390c1e49fa022c0450ce619bc823854c808b2cf42ab812d1111006637488911112394c41383872765005e061801915860e0408a899d123a24640b6844b0c1e156c0ec80171122052405788808033030c3078019074e49fc4c640198186183c00c86b103b2384c3cc8927111226345158ab51fda15ec03e813b0e4d0066061860f10621e644dc4003800e00640228003018601342af86b101063f1445a9065274e0e8415c8635133a17844c7408380320134061860f0abe49544448827008a49140a484490ade3f2444880490026500c1e083db01c6020c829892d14d9020e0678ac280330134061860f0abe49544448827008a49140a488910fee000c5b6856f08f23f2442b804902da006432a821701e609445ac891d158602bc04140f381860134022860f0abe49544448827248a0524079919d2716010a079c0c30c1e000c026855f24aa224442b816d0caa0acc022856f0092006400984bd111e1ac43938241163a414c18b8abb024e26e2022c0c30c1e01342af925511123f240248add008a2b140099082808b030c307804d0abe4954448800300922b744448fc9008a03cc56a85c515b103ce42b80c30c1e012456e86310caa085c15987f7009a2adc223847501e640dc07a8969024e003a07ad2291f8a011a079c04915ba2adc318804d018619e436684a70106006411493a914e101162768049009a030c3078101156d000e0248cff009a128c561804d0186183c2af92551112209c92281490ade158c25184a11f921ac42f0858f024a2ad42998535157e17144a08abb0782194c36d819d0336000c28992990089020e22386330c1e1ba444084a70106055a075ca2b16b229b2067c0c30c1a2b9a01ac3b70c2223f401a40c98ad206ba061c14b0b8e07da059ce13158502be2ce859b18de522c64c40078092001a026c04d156603fc157826e809b013444d88290092033a026c04d015e0f441e080b300ca0ae44e79063147d02be026815b0166019438880af01d633a42b18fc51116030a057c0af019201340598065292e0ae2064c04d0d9a1b2c0648a28815f07bc026815b233a226c3a2852d009a3f448ce81ef015e2c2c4c540eb83de01340ad8fd1233a02bc0598065057218fc3888ce913e226c47e286b315fa2a92059c04903de18c405980eb07824f9c55340eb809a02cc0ad81ef0d62183c3188fd1233a02bc995866d0d9a1b2c5528fc5147d02ce059804c8197098ca2a40b38ac6056c37b80cd024a164406583d502ca4f7c89d819d03361a3434a922305da4e9c6508377016614646de8f7309da4bcc7b640cb8596032a067c211154e527c55140cbaa86000a064cfc515490136024804d14d607bc55389b7155e18fc1e3832b1551030e5528567154d00fe36f834503e607b428e803f20421a6c19a404d809a0124553404d954601340f780c30562384c55240c394d607bc058c24b180d01360268a28811b0124108404d94d613245574007809a001a043c21502b64194046817b010e0f040ce80a191aa065a043c21520ca021c04682b9014208540aa803906ee056c3938b1d14c2093416b863f206a22743e190ff2a7a0cec0ef8111033215ec2c3858918ce02c42758c48816320cc16b8a6103fa052c0fa814d01f61ab449b84c1218e10d468791871901028610a9065010e02340ad803906ee0ae47528e011d8e021401c821507021c9c58e8a61049a) (ReplayFast.packedGroup 6 0x92c5384069998629b2008c109002203ba030c00307420304061405f8006047c032813a80bb000c068813680ab0e84043403d8006001c0bf814b029a1ab401e80fb00aa00e4020821105ee000c082814b01d601942bd81130b1e04ec31f825280ab00f407d800702fe015416c8fc50361015601e80fb1f8a000c01e80fb029a12f4075814b000e05fc35681250362010410882f700aa015c0e18357180646ac10a81f10a761f448bd405580060bec0d880eb02fe079c0b694d320c208540e180ad06d62f9a020c14b01d61a240d7403d8006053425e80eb0296001c0bf86ad0ace14a402081eb00aa300c0e186dd24520e5c01e816c80ab052c003817f029a03ac25e85670a5201040f582d9007a06c2020c6c10d5a0b5c02e8936807b03ac2b384ed02961b0404e80eb0ace1c5431f93a703cd001e020814d008201840828007008200f425e8068807b00f40208055000e084402f82b100aa14ec02080eb000e046c04e871880bf14ec0a480eb04121c6c44e806f00060bdc41f857b1a4e180a01ec00300c2010402a800704220bdc0d080eb097201a40a4853b007a082438d889d1136202c3e781b100be03242bd8d270b1e05e40be84870a4e040c1d083f7071619d427340c981d6082438d809d913a01be0018817029603ec1c882130a8500f602a8041000e12e4034853b0d2601bc15880eb27fa227429d83db245203ec41988170d2600f492d81c080df03ac0e991c1113a205c41982b107b6496c0f1406981d606bc2b4844b19a5018602a8211266e000c1d682df05ee06840328a4d047a25b403340078082001c1e0804100c2467c158811e80c30f04076816d02760eb415440078782001c030945502d9018625e83c101d6467c0d7844b00de226c414854d01d601bc44d811f00c20e240a593ed2452070a030c0eb00de227440b81cd039614a4914825680ab000c02080eb00aa0194030811f0562046c33381ae80c3000c02a8065008203ac178806106520ac425e811b000e01a438c90d303c6074c44e88090a52205c1d993e880c303ac348822280ab0184020945502da01542bd80eb01923e6a034c69101d501861e080550af613b402080eb041201a407f8061065204842b4844b06863b6474987fb1666045a034c0030af60eb40ad815f01ba312c97b877d069e163a030c041035d015602080eb097a046c028d48d035d0106001804100a24cdc0b08ad900aa2644030804d15a64dc444481511f9226f401a89ce80ab01040b08051266e29c44d294c5137a22241588fc9158a06d40884051800601040b0805512c228bc06680dd05be2934089806502b6492c83189910bfa226c30e8745026a4952020c0410ab601a2020c003008203dc0939337022a018402682cf26e20cb4028827d013901a602086b101ee015417891cb111e222440588331fda01a42938ec9024e0b7499b80f5097a0a142728225013a4054a63406980820154093800301ee472c4448827057a404c166857b089622440008611266e21ec1588121013a12e434c87af0a9603a40a482fd11fa032c0a7833100d20c343634051809a186c447880b112203dc07a80af045e0142020c003021e075c030804d034206e402a93711122223c40587f72ada05240208ab883af26643608fd31319043e00180550c3a043c99b811302b60e641e08145292e226c3a281d8826b08444b6835a821f043c35386c103ae077c1d389a5161622247e49565026a34d20efc2071b8229ba0ebc10f03ae081c3448a6c83af043c36086a7074e269458588891f9255940de8d34821f29e44d28e130d62271456682f5056228da04ec127059a0ac40574055821e03dc1db80e907420eb404e80550c3a1a9c585889101ea08b409380af245204644d182bc82732a040088a42821f02741db83a1021e266409c898d0c7a2fcc995410f813a0eb41d0810f0d4e2c2c4448fc9053e29b4087809d07421a9c58588891f920a7c0088a2b0742027408786a7161622247e4829f00aa04d40dec2b1137104d67e489b9156a33bc088d2291a11043e02a83ad0742271453c810f11123f244d38a3705622afc09a806e821f43dc5714055875a0edc0de80f714f226944cc40518006156c088810f0fee013422482cf00a2216c1fc80550b9a55ec23b41bd874202741db81bd01d21a9c5858891045618740678597039f126405941bd875a0edc1d081bd13122fcc41841bd875a0e8430e89a509ae533204ec3b713220eb41d08ad90d4e2c2c4448fc9013a06d60b0896114e233bc4d281b3856226f204ec09d02c1029e56c84c10ace029a0d5c63d0c6e2ca20d4c0030181068e00182f705f60b9c1ac80ad2469024e17e8231200a024a0d0c0490422000c030412d92c215740824047825a29bc0798219063626ea01ac04702c1001e00380348027001c00940b7800e02da031c00700c5062e003825082ef001c0fd4171800e06820b6c00704390596003821e82c7001c1484161800e2b7208ac0070229038600380e0823f001c08f4099800e02620aec00702ed038e00380e2802b001c00a4157800e08fa0a7c0071671031600380c4828b001c5304141800e33da007c007001d04ee003821a826b001c5914133800e2452096c007135d04ae0038948824f001c58e4125800e07f208cc00715dd0446003891c821f001c48c4109800e)) (q (ReplayFast.packedGroup 6 0x2c245df4037806e3a846cd8e9f1d2e39ac2ae8433025250ec4b240378d66150429d8f6f1a2e3b0c3808e8701a22224981928325ad00ce0b089910c7e18744228ad8806300942c9803d0d663a6c75c8e7d1ea23d3c0008f4b01a24c0c96b853b09f20aec4c8402d802200340bd817925ee007e001800905e203fc1ab81868023009400482f100720ddc00f81990b2600f480d80111ee23dec7518dff1d8a392c042812f01ca48cc2ad81ba8023000c0088dd91d3e3a5c71180c7092a04bc21990e08023000c01680311c8a031c24a80111a8100c604280e500623dbc0db853b037500c607280851a82093c3b28ec30f0202d2016cdfb1bfa37746e692e30866000c09792330abe27b200fc003001a0024178803906ee056c07f827d06ae08540c380811bea3d2c24a80c7269a00462198fce801b000c00482f10022007c1d1819d02b604cc006401f8006004401282f1005a007c0328074805b0044012815b003f000c00482f100720ddc00f92a902660e0c7ac8f55008636ca00fc00300120bc401c837706120d5c1b08187042a01340968f4e8023000c012800905e200e41bb801101ae007ca42818302b6164c1ab829b030e0854040803d1e9e3d2475c8f4b04da39f404c80d10866045c094855d2875007e00182f10012004406b819b0b1e04fc00f80bd06ae0194160809b0a6603f4107401f817601d2008c19d00720ddc0ad819f0b1e09ec3db812700d2003601c83771eb63d546fb84951a69002600182f705e200e41bb8009001a31a406680110b120d9407f81331eb90046001800905ee0bc41bb800d18d20bf40b781730022023c0c4818306ca0d14118858b200a007a008c00305e20ddc01c8009001a05cc17b8c69019a00940b7802d030a0c740998f5d1e92004401e402d800603340cf80ff06ca024c2c5801f828e0cc2006c00300120bdc02682f100720ddc00685890092007a006c003004a002417b804d05e200e41bb800d003f3df40ad812c801b009401e800905e2056c006801180060bdc026861b008a055c09690511a6900360018025007a1acc004814905e20bdc0ad8031009a186c2c582ef00720ddc37f888f0f760c0c1808103037e06040ed8107018a04cc7ab84db03fd002600182f7009a0bc401c801f009200240be81790742040c006803d0d66186c37f888f0f760c0c18382d7037e28c40e28987019a041c07f400d800600240bc800d05ee0134178803906ee004407e81990b0a214403b8ea51d8e3a2c7bc9303229e455a008c57b01e10026001800d003e0bbc17b82f100720ddc00880090af621e40cc827b2036143c1b3802d01fe0d940ed402d80060bbc17b817b00661bdc066811300ca1d7c29f83270042080c01b8e011d4a3dfc7b68a11092e2d32004c0030022007c17b802d019a14fc0048193024604fc2c84009802200b4030800d05e200e41bb81990b0a00240ba804e805b000c006801f05de0bdc178803906ee03fc13e8365030e08540ed8e9b1d7237d407e8023850204a473e401180060034024801f05ee0134178803906ee00f42c4858b0332008c07f801104fa03f4246855f1d863a841408dfc8047000c17b86f7019a0de2008c003001a16240cc834b06220c2c17b82f100720ddc0088187042a340443940118006007c07f800d05ee0134024803d01260e842af80b6801b000c024801f07820bdc0ca818f00464bdc91192a905460d94152858b00224204006834926860dea008c0030b1600f417482f705e200e41bb801100b6107420b832307e21a3c1c7401180060bdc026861b0d660bc45668011027218f482980451089008e0168179003e063c0ca82f100720ddc01185911d4a3b1c7458dbd04fe13b43b94023800605e4081817d0742012400f82f7009a0bc401c8022805b000c0bc810302fa0e8400f804905ee0134178803906ee01dc011c03d005a1acc30d86ff01fe026c44781070f7646ea00fc003003e009417b804d05e200e40ce8023007a1acc30d802d0136017c1d086ff111e22243dd8fc900d605e4081830305ae0b644a6812b144215a405f406b80060bdc026801f004a008c01e861b0d660bc40ce802d0136017c1d086ff11221fdc250809716da05c202fc00302fa0cbc954402d80061bdc03280908047000c0ce82f705e201d41b280650135007e00182f7009a0bbc17885890b0a007c46a817b02f200cc0c8804910f2008c0ed875f0a7e1bdc089806505d60c9c0918073042201aa011c00302f205ec178837706ca03341358133025a07fa00fc0030b120bc401c8377032e007c1218365019a04cc9548e9d1b6639fc9bc8eba803f000c1788377032e16142c488790092158c17b804d244605f41d08187022601949a28023003e4c2c015869506ce049c070863f0c3e043c016932b00bd043e00182f7009a052c55f8ad90a362b32085c9cf15290426a5e809c81f713042a3405780060bc45368d3505b2092c18d8a8913720f0402b857b02425454a01803f02920a2c0eb40b1800603dc3758acd02962afc22a86b30c7a2b6422590530ad2013405880cd133218741d48fdd0cda224433c8fe502162712058c45515b2052c17880b114f103be0bb81e681db000c0ad806507a205a410540cb830e3d22064c0c3042903062ae8160813b2cb44e789ca803b00740a64087800608ec05d837e80df) (ReplayFast.packedGroup 6 0x22440b0800100160134538822d00d9002e001830906c20acc5388fdd11221eb430e86b305b20a2c116814928b60952002c003000a0194178800b057e003c17c8094801f000c00282f100ca002c15f8215030e3b240d3878d100a3e3421980d109520254001800504fa00241ed82f100ca002c15f8215030e3e041948ec9034e1e1c3eb83cd0c7a0f2c007804d0002012401e918b20a62244a728990801f000c22c82f71d923e340d380d1086627b2005c003000a0c24007804d00ca00241ed92290092049400580110d6646544488889109600545388ad5156e06ac16c85990d92129ca7287dd0452264425c82ab06ca0d5c0ee858b0b660a4a00ac011002a414c001800500ca007a00ac6b300321cc2008c049006e0532007c00306c1002e001800500120f6c04380650612012417880eb02c2055c00586b306c21d1c02688930279002e00180eb0d6601240b0800500ca00241ed922905e203dc07a80b302320b6480986c304d203cc074857b024200fa002c00300920bc4007800501d60584359800b02ae0044276857b067a013409e88891fda005416c80af1c1e00c200ac04902c20bc400a80da802300140798003000a0bc4005815701d61acc0248161001e004419e8013809a464402480128023000c00282f10016055c07586b300920584007856323220134016835e8017000c024800502c203ac0078009116a3f149d4816907a2056c08980e90bfa0e7c1b6918f06660bbc9a28239112222240268165033a0dbc06988270ac603ec08040058006003c00482f1000a002c45a8fc5275205a41e8815b073e0db456680b927b6423c013400b800a012401c8ac50006003c0248005002200e401586b3006a0bc42bd800b067a22240268fc90c36027431e8845016100e601c8036808706b40f294d303a500e601c8a6d127626e201cc00517f60046024800905e20e8483280110072092c5368689016100e602482f100120e848328011006f06bc344814a800b012400482f10d9600141d090650022130400c816d00a1006602482f100120e848328901002301bc00e400580920bc40028011006a0064015c1e9038e534c0e44019801622247e481088023027ca1e81ae800b000c276800f0092049400482f1116a0b949d4816907a2056c08982290bfa181c1cf836d0c7e0ccc25082ef05d203b429f93db0592423c564804d023a0dbc1aa928100561a4c0bc83f511de040c1fb800502d6238c55b400f80920bc401e801100aa002c4448fc90032003c04f8033a0822ada007c019009200f4178801100aa002c4448fc90012003c7e2811b158a559455a400f8032003c024803d05e2004402a803517f6007a00cc011009200f40b0800f05e2015400588891fda209c4478009003201240b080f705e2015401e86b3024a061c07a803300020b649b9400f809200f41788011001e03a430e806305e2004402a8049007a002c00781611112209c00480199f8a00dc079400f80720064024803d05e2004402a800b11123f24004949702363f14024803d05e2004402a800b11123f2401c8019001e46ba01cc049007a0bc40088055001622247e4849b01c5008e024899124c6008a008c04905e203340088161137a29c456c804529a5008e024810b003100460668049007a0bc4008802302ae002c44488271fda00cc01bd013016500ce1e0803185e2055c00480af01ea03cca1694c88047000c00883c1019a012401e86b300120bc42f0802f0af6048401182f722c250a41c2402f8236011a011c049007a01340049571280500460668011009200f435985e101621b04333801f81621b04359805715690046024803d015e126c07a400f809200644e78162801b0bdc189830f10e500260068011003e008c004815b18964aa4050817a8013008c008801f16e20334006856300120bc401c8377074200bc0078141027618743598033009a00c40ba855b1ede1c0c761813108662224926882721e500ce0118011003e2dc4017813b001e0e84006856309a100be011801f019a0044006800905e200e41bb8f59005e1164046402f80063d542198f59009a00c405581751c823aec017812f01a212ac40182f309b63c4c7ab94810b0e0b8a018c00305f6056c45240238006019400fc0030022003400482f100720ddc00f830906ae08540c38f491e9e3d2c08f80491d7202642ae804d00ba3d34199401f80220bc401c83770266007c10a80ca803f000c178803906ee004400481331eaa10cc7ac82431d76034400f8459015a12ac6d98801168e2e7a00fc2f106ee00e409980111eb20134024812c8023000c004801106ae033407f40118782003400482f100720ddc00880ff00aa056c0c9857b032a007c00184590702008c2c3802d83460cfc29b402398ce008c75f8e9f1d0637ec1ca81a501ce021484640238006319c971843309561ffc403877f0f2248cc6ee8e97176a39ba00fc003022601240068563009a007c01e86b30ade00ca00fc2f100720ddc0468f7c80230bc400882150742030a008c00d032a000c1788377007200340c6827d0022044c00f40119d3637d40c980231d71003600680110312000c00683c100120bc401c8377005a406c01b80ff003e0d5c10a8030806f000c0128593007a1acc09282f1019a044c0328055006205d401980371ee23dec7518ec51b76))) (q (q (ReplayFast.packedGroup 5 0x1340028049014e03da004c04d000a186c024800901ee2b643cc8abe80130014024804d001229c407a905314d900260028009009a0004024800d0abe003c0b0801b0365003e00286a7009a186c000855f0e062244004800f066e05241589403015e0f04117867f039d003e00286a7009a186c000855f0e0622247e488270012006c44181bc801b0134002804901e62b148298ab480130124000800703522584093804d000a186c3cc8d34800b012410880410299000639382f1001200041d08005042a449c00740058006001400082f102aa003401e80450aba013437d86b300220e84066815714f229cc536833922020a7a007c00105e20152006c00300020bc40aa8005002a01142ae804d05ee007c00782e3001a085200ac00105e20e84064800105e205540418011800600041d28381007a0164008836502d900460018001074a00f4075838105e2007402c814b06ca007c36080ef009a06bca95889f128a07da000c0030002004400a82f722c202b422684870b1e2494200401580220094002804d002a03040754015809a00142af80030022009400080cd007a0d9400a8017005500560088025007a001400a8248802f000c0008011004a00f41b280cd0ad2010a008c003000a00040668563002e16241ab801900460134024803d0022157430d8161299a0a0c4da40238006000400b858906ae45f48b0803d088a008c01780af016608bc32087ef019d00be0008023019a03d2011c003002e1624000917d007a00641ab8563019a008c4da94cd0c2a29ca011c00300321b0400b80010b1245f401e83570ac6033417882d90506110c01a89b90af60a7c01784c1028500660018001002e16241ab8563019a03dc53c82d902a5005e000801f002e006200fc0ad001d00660758005009a15740248160802f000c00083650ac6001400c800f002e007c0024019800200140568019003f012412440198006000405683650ac6001400bc015009a157430d94cd26560124a9d401580061b040008365019a05b4139889d11361f3c0d88005000203340b686c10dd60b642bf944d00e20e3429e804903d100460b6855d0069003e0018350801748d4199400185e2000404a80490015003600180090dee003c001800c8017000c00480010016003e1cf93a88017000c00282f7042100060248001007a0bc40c3800b00121acc0ac8bf3112a057444888890f5a3f249d48003000a157402682f7001208a491e8067112e025c159811b04aa559403e400b80061acc0048161132218747e28113023618fc00b40018012419401e80050ab600f40b089911fba22247e48fed000200d401140019fba) (ReplayFast.packedGroup 4 0xfb4198400d8092000c00283a10002004c06e80f9022a001c026800d001e04148298d34801f000c003804d000a0e84000801301ba0034224811505d20bbc16e800f01aa040c18f82110d5606fc00a8527182201fc2b48166802b0044013401380060044171400d80f60012005c0110b2900260018011000a0e8400080090c22002c47e833105c6000c000800507420024308800b015223f403c8331014a001c00889e30b2a117429980288017000c00080050742002416e80070022002c9ec80d90042022404581d500a61172005c00300220b8c0018001000a0e840058089000e0124108808b225e028c004861105ba0044174833101aa037c85e80f9141a009a005c0030022001c29f82e28013004400081a9020a01240c58011000206a40248961024e05140828007009a001414e956c800f00440028001000e06a4082800b015a002402489d48017000c17b80110015001e001801106a2000c00080050742184416e82f7002202ac003807901b20b8a003c003067e0d7a002c001000e000c006800480230004003c049000d003e06a8c86801b0bdc2c9835f0af600b2004c003000214e400382f7024e05140259168800b00040248007052e0034004804d000a012400781611f9a22247e48032801f001400686a7001213b4009400d8012)) (q (ReplayFast.packedGroup 2 0x1340088537009226ac10883f722ca360c7d98dcb107e11ac0d4803b0209002e0048007009a0044009800a801f000c006801100020b14007810d06621654001800d058a0b1c000800f021a01e41988009000e01340088013887e26aa007c005074200240c0400d8006002400283a10002004c006827103a2) (q (ReplayFast.packedGroup 1 0x141d0800100160ba406e88b9021a0cc416080d904420b745ab813301fe370a005c0110b2a149c00080050742001c006800f001622e408681030012) (ReplayFast.packedGroup 0 0x3001e003400480070022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30643 : (runProg 6 (evenMask 217) (s30643,get4 s30643 0) p30643).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 18] [48] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6637 := (m.poolC false [34, 45] [48] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h32 h42 h52 h64 h78 h79 h96 h103 h110 h112 h114 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u80 := (R u112 (R u79 (R u78 Z788 78) 79) 112)
  have u106 := (R u42 Z2136 42)
  have u48 := (R u112 Z2454 112)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30643 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z968,(R (R Z5350 u32 32) u96 96),Z968,Z968⟩,⟨(R (R Z1762 u106 106) u114 114),Z6113,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u117 Z2748 117),(R Z6991 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3860,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1131,(R Z5533 u103 103),Z1131,Z1131⟩,⟨Z1963,(R Z6305 u80 80),Z1963,Z1963⟩,⟨(R u57 Z2927 57),Z7241,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z436,(R (R Z4450 u32 32) u96 96),Z436,Z436⟩,⟨Z1310,(R (R Z5657 u103 103) u114 114),Z1310,Z1310⟩,⟨Z2212,Z6496,Z2212,Z2212⟩,⟨(R Z3181 u64 64),Z7540,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),Z5071,(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨Z1447,Z5898,Z1447,Z1447⟩,⟨(R u79 Z2443 79),(R (R Z6698 u64 64) u110 110),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3443,(R Z7737 u110 110),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3727,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),(R Z5420 u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1818,Z6150,Z1818,Z1818⟩,⟨(R u117 Z2781 117),(R Z7052 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3885,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1167,Z5586,Z1167,Z1167⟩,⟨Z2030,Z6350,Z2030,Z2030⟩,⟨(R u121 Z2944 121),(R Z7349 u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4470 u103 103),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1337,(R (R Z5719 u103 103) u114 114),Z1337,Z1337⟩,⟨Z2239,(R Z6531 u64 64),Z2239,Z2239⟩,⟨Z3244,(R Z7596 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5142 u103 103) u114 114),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1500,Z5974,Z1500,Z1500⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6787 u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3501,(R Z7802 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3775,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1070,Z5453,Z1070,Z1070⟩,⟨(R u68 Z1862 68),Z6193,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2822 53),Z7119,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4264 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1215,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1215,Z1215⟩,⟨(R u57 Z2095 57),Z6405,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3000 57),(R Z7439 u80 80),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4599 u114 114),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1372,(R (R Z5751 u103 103) u124 124),Z1372,Z1372⟩,⟨Z2308,Z6570,Z2308,Z2308⟩,⟨Z3323,(R Z7677 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z873,(R (R Z5242 u32 32) u96 96),Z873,Z873⟩,⟨Z1553,(R Z6014 u110 110),Z1553,Z1553⟩,⟨(R u52 Z2667 52),Z6850,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3808,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1113,Z5502,Z1113,Z1113⟩,⟨Z1933,Z6253,Z1933,Z1933⟩,⟨Z2905,(R Z7162 u64 64),Z2905,Z2905⟩⟩,⟨⟨Z387,Z4374,Z387,Z387⟩,⟨(R u121 Z1270 121),(R (R (R Z5639 u32 32) u96 96) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u42 Z2157 42),Z6461,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u52 Z3060 52),(R Z7500 u64 64),(R u52 Z3060 52),(R u52 Z3060 52)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4680 u114 114),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1396,(R Z5824 u114 114),Z1396,Z1396⟩,⟨(R (R Z2372 u14 14) u48 48),Z6630,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨Z3380,(R Z7708 u110 110),Z3380,Z3380⟩⟩,⟨⟨Z928,Z5319,Z928,Z928⟩,⟨(R u79 Z1599 79),Z6069,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u53 Z2728 53),(R (R Z6945 u64 64) u80 80),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3707,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),(R Z5371 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1782,Z6121,Z1782,Z1782⟩,⟨(R u117 Z2752 117),(R Z7005 u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3873,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1136,(R Z5541 u103 103),Z1136,Z1136⟩,⟨(R Z1974 u110 110),(R Z6314 u80 80),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2932 121),Z7245,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4456 u32 32) u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1317,(R Z5693 u114 114),Z1317,Z1317⟩,⟨Z2220,Z6502,Z2220,Z2220⟩,⟨Z3206,(R Z7561 u110 110),Z3206,Z3206⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5102 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1459,Z5923,Z1459,Z1459⟩,⟨(R u112 Z2488 112),Z6725,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3470,(R Z7747 u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3735,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R (R Z5431 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u52 (R u4 Z1828 4) 52),(R Z6166 u64 64),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u117 Z2788 117),(R Z7077 u80 80),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z268 78),Z4142,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1175,(R (R (R Z5592 u32 32) u96 96) u114 114),Z1175,Z1175⟩,⟨(R Z2055 u48 48),Z6362,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2948 57),(R (R Z7394 u64 64) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4492 u114 114),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1341,(R Z5727 u103 103),Z1341,Z1341⟩,⟨(R u42 Z2245 42),Z6541,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3259,Z7615,Z3259,Z3259⟩⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),Z5183,(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1518,Z5985,Z1518,Z1518⟩,⟨Z2577,Z6800,Z2577,Z2577⟩,⟨Z3527,(R Z7811 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3787,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,(R (R Z5461 u103 103) u124 124),Z1088,Z1088⟩,⟨(R u53 Z1879 53),Z6206,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2843 117),(R Z7124 u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4302 u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1229 u96 96),(R (R Z5620 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2126 121),Z6414,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3010 57),(R (R Z7449 u80 80) u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z599,Z4606,Z599,Z599⟩,⟨Z1377,(R Z5802 u114 114),Z1377,Z1377⟩,⟨Z2318,Z6582,Z2318,Z2318⟩,⟨Z3341,Z7688,Z3341,Z3341⟩⟩,⟨⟨Z887,(R (R Z5246 u32 32) u96 96),Z887,Z887⟩,⟨Z1571,Z6029,Z1571,Z1571⟩,⟨(R u52 Z2679 52),(R Z6873 u64 64),(R u52 Z2679 52),(R u52 Z2679 52)⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3827,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1118,(R Z5507 u124 124),Z1118,Z1118⟩,⟨Z1939,Z6270,Z1939,Z1939⟩,⟨Z2909,(R (R Z7169 u64 64) u110 110),Z2909,Z2909⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4422 u32 32) u96 96),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1277 121),(R (R Z5643 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u42 Z2161 42),Z6470,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7506,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4688 u114 114),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R Z1415 u32 32),Z5830,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2415,(R Z6638 u110 110),Z2415,Z2415⟩,⟨Z3386,Z7713,Z3386,Z3386⟩⟩,⟨⟨Z941,(R Z5329 u103 103),Z941,Z941⟩,⟨Z1680,Z6078,Z1680,Z1680⟩,⟨(R u53 Z2735 53),Z6965,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3715,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z984 4),(R (R Z5405 u114 114) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1790,Z6130,Z1790,Z1790⟩,⟨(R u53 Z2756 53),Z7013,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3877,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1151,(R Z5560 u114 114),Z1151,Z1151⟩,⟨Z1984,(R Z6322 u80 80),Z1984,Z1984⟩,⟨(R u121 Z2936 121),Z7259,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z493,(R (R (R Z4460 u32 32) u96 96) u124 124),Z493,Z493⟩,⟨Z1326,Z5698,Z1326,Z1326⟩,⟨Z2228,Z6510,Z2228,Z2228⟩,⟨Z3211,Z7578,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5119 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1473,Z5957,Z1473,Z1473⟩,⟨(R u112 (R (R Z2503 u80 80) u110 110) 112),Z6737,(R u112 (R (R Z2503 u80 80) u110 110) 112),(R u112 (R (R Z2503 u80 80) u110 110) 112)⟩,⟨Z3475,(R Z7759 u110 110),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3741,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1053 117),(R (R (R Z5437 u32 32) u96 96) u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1836 4),(R Z6174 u80 80),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2808 53),Z7089,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z281,Z4194,Z281,Z281⟩,⟨Z1181,(R (R Z5596 u32 32) u96 96),Z1181,Z1181⟩,⟨(R u112 Z2071 112),Z6374,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 (R u42 Z2952 42) 57),(R Z7423 u80 80),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4534 u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1347,(R (R Z5738 u103 103) u114 114),Z1347,Z1347⟩,⟨(R Z2267 u48 48),Z6549,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3292,(R Z7639 u110 110),Z3292,Z3292⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5209 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u78 Z1534 78),Z5994,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u52 Z2623 52),(R Z6828 u64 64),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3540,(R (R Z7829 u64 64) u110 110),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3795,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1098,(R Z5478 u124 124),Z1098,Z1098⟩,⟨(R u117 Z1907 117),(R Z6218 u110 110),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u52 Z2865 52),Z7131,(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4318 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1233 u96 96),(R (R Z5624 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u42 Z2140 42),Z6425,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u57 Z3014 57),(R Z7465 u80 80),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4626 u114 114),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1387,Z5807,Z1387,Z1387⟩,⟨(R Z2344 u110 110),Z6609,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3355,Z7694,Z3355,Z3355⟩⟩,⟨⟨Z901,(R Z5266 u103 103),Z901,Z901⟩,⟨(R u79 Z1591 79),(R Z6041 u80 80),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u52 Z2689 52),(R Z6897 u110 110),(R u52 Z2689 52),(R u52 Z2689 52)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3835,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1123,(R (R Z5513 u32 32) u96 96),Z1123,Z1123⟩,⟨Z1945,(R Z6278 u110 110),Z1945,Z1945⟩,⟨(R u57 Z2916 57),(R Z7197 u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4438 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,(R (R (R Z5647 u32 32) u96 96) u124 124),Z1288,Z1288⟩,⟨Z2194,(R Z6477 u110 110),Z2194,Z2194⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7518 u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4705,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1422,(R Z5836 u124 124),Z1422,Z1422⟩,⟨(R (R Z2426 u15 15) u48 48),(R Z6658 u110 110),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3417,Z7720,Z3417,Z3417⟩⟩,⟨⟨Z952,(R (R Z5340 u32 32) u96 96),Z952,Z952⟩,⟨(R u65 Z1698 65),Z6090,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2739 117),(R Z6978 u110 110),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3721,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u52 (R u4 Z990 4) 52),Z5414,(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨(R Z1814 u103 103),Z6142,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2760 53),(R (R Z7033 u64 64) u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z244,Z3881,Z244,Z244⟩,⟨Z1160,(R Z5576 u114 114),Z1160,Z1160⟩,⟨Z1998,(R (R Z6333 u80 80) u110 110),Z1998,Z1998⟩,⟨(R u121 Z2940 121),(R Z7342 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z525 79),(R (R Z4465 u32 32) u96 96),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1331,Z5704,Z1331,Z1331⟩,⟨Z2235,(R Z6518 u110 110),Z2235,Z2235⟩,⟨(R Z3234 u64 64),(R Z7584 u110 110),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R (R (R Z5124 u32 32) u96 96) u124 124),(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨Z1496,Z5965,Z1496,Z1496⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6753,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3493,(R Z7790 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3753,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z5441 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1851 68),Z6182,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2818 53),Z7108,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u79 Z315 79),Z4254,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R Z1203 u32 32),(R (R (R (R Z5602 u32 32) u96 96) u103 103) u114 114),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2083,(R Z6385 u110 110),Z2083,Z2083⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z7434 u80 80),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4548 u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1363,(R (R Z5744 u103 103) u124 124),Z1363,Z1363⟩,⟨Z2295,Z6558,Z2295,Z2295⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7656 u110 110),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5236 u32 32) u96 96) u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1544,Z6002,Z1544,Z1544⟩,⟨(R Z2661 u116 116),Z6833,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3563,(R (R Z7845 u64 64) u110 110),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3801,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1104,(R Z5494 u114 114),Z1104,Z1104⟩,⟨Z1924,Z6242,Z1924,Z1924⟩,⟨Z2894,(R Z7141 u110 110),Z2894,Z2894⟩⟩,⟨⟨(R u68 Z367 68),(R Z4346 u114 114),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1242 57),(R (R (R Z5629 u32 32) u96 96) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u42 Z2147 42),(R Z6434 u110 110),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u121 Z3038 121),(R (R Z7483 u80 80) u110 110),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4642,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1391,Z5813,Z1391,Z1391⟩,⟨(R u42 Z2353 42),Z6617,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3373,(R Z7701 u110 110),Z3373,Z3373⟩⟩,⟨⟨(R Z915 u114 114),Z5290,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u79 Z1595 79),Z6050,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u53 Z2723 53),Z6921,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3841,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1127,(R (R (R Z5518 u32 32) u96 96) u124 124),Z1127,Z1127⟩,⟨Z1950,(R Z6297 u80 80),Z1950,Z1950⟩,⟨(R u57 Z2920 57),Z7232,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4446 u32 32) u96 96) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1300,(R (R (R Z5651 u32 32) u96 96) u124 124),Z1300,Z1300⟩,⟨Z2202,(R Z6491 u64 64),Z2202,Z2202⟩,⟨Z3158,(R Z7530 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R Z4726 u124 124),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5860 u114 114) u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u112 Z2433 112),(R Z6685 u64 64),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3425,(R Z7726 u64 64),Z3425,Z3425⟩⟩,⟨⟨Z961,(R (R (R Z5346 u32 32) u96 96) u114 114),Z961,Z961⟩,⟨(R u42 Z1729 42),Z6105,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u117 Z2743 117),Z6985,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z969,(R (R Z5351 u32 32) u96 96),Z969,Z969⟩,⟨(R (R Z1763 u106 106) u114 114),Z6114,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u117 Z2749 117),(R Z6997 u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z182 1),Z3861,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1132,(R (R Z5536 u103 103) u114 114),Z1132,Z1132⟩,⟨Z1966,(R Z6306 u80 80),Z1966,Z1966⟩,⟨(R u57 Z2928 57),Z7242,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z440,(R (R Z4451 u32 32) u96 96),Z440,Z440⟩,⟨Z1311,(R Z5662 u103 103),Z1311,Z1311⟩,⟨Z2213,Z6497,Z2213,Z2213⟩,⟨Z3183,(R Z7551 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5075 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1450,Z5910,Z1450,Z1450⟩,⟨(R u79 Z2446 79),(R (R Z6700 u64 64) u110 110),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3445,(R Z7740 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3729,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),Z5423,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1822 4),(R Z6154 u110 110),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2782 117),Z7057,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z256 78),Z3886,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1169,(R (R (R Z5587 u32 32) u96 96) u103 103),Z1169,Z1169⟩,⟨Z2033,Z6357,Z2033,Z2033⟩,⟨(R u121 Z2945 121),Z7350,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z543,Z4480,Z543,Z543⟩,⟨Z1338,(R (R Z5722 u103 103) u124 124),Z1338,Z1338⟩,⟨Z2240,Z6533,Z2240,Z2240⟩,⟨Z3246,Z7599,Z3246,Z3246⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z5166 u114 114),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1505,Z5977,Z1505,Z1505⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6792 u64 64) u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3503,Z7805,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3778,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,(R Z5455 u103 103),Z1076,Z1076⟩,⟨(R Z1865 u116 116),Z6201,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u117 Z2833 117),Z7120,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4266,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1218,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1218,Z1218⟩,⟨(R u121 Z2121 121),Z6406,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3001 57),(R (R Z7440 u80 80) u110 110),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4600 u114 114),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1373,(R Z5752 u103 103),Z1373,Z1373⟩,⟨Z2310,Z6574,Z2310,Z2310⟩,⟨Z3325,(R Z7681 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z879,(R (R Z5243 u32 32) u96 96),Z879,Z879⟩,⟨Z1564,Z6018,Z1564,Z1564⟩,⟨(R u52 Z2668 52),(R Z6855 u64 64),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3809,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1114,Z5504,Z1114,Z1114⟩,⟨Z1935,Z6254,Z1935,Z1935⟩,⟨(R Z2906 u116 116),Z7164,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4398 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R (R (R (R Z5640 u32 32) u96 96) u114 114) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u42 Z2158 42),Z6462,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u52 Z3061 52),Z7501,(R u52 Z3061 52),(R u52 Z3061 52)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4682 u114 114) u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1398,(R (R Z5825 u114 114) u124 124),Z1398,Z1398⟩,⟨Z2401,Z6633,Z2401,Z2401⟩,⟨Z3382,Z7709,Z3382,Z3382⟩⟩,⟨⟨Z935,Z5326,Z935,Z935⟩,⟨(R Z1601 u96 96),Z6070,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u53 Z2729 53),Z6948,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3710,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z978 4),(R Z5387 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1787,Z6125,Z1787,Z1787⟩,⟨Z2753,Z7009,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z207 65),Z3874,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1137,Z5551,Z1137,Z1137⟩,⟨(R Z1975 u110 110),(R Z6317 u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2933 121),(R Z7247 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z472 78),(R (R (R Z4457 u32 32) u96 96) u124 124),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1320,(R Z5694 u114 114),Z1320,Z1320⟩,⟨Z2222,Z6505,Z2222,Z2222⟩,⟨(R Z3207 u110 110),(R (R Z7563 u64 64) u110 110),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5115 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1469,Z5934,Z1469,Z1469⟩,⟨(R u112 Z2497 112),Z6728,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3471,(R Z7753 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1027 53),(R (R (R Z5432 u32 32) u96 96) u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1831 4),Z6169,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2789 117),(R (R Z7078 u80 80) u110 110),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z269 78),Z4174,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1177,(R (R Z5593 u32 32) u96 96),Z1177,Z1177⟩,⟨(R Z2056 u48 48),Z6366,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 (R u42 Z2949 42) 57),(R (R Z7407 u80 80) u110 110),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4496,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1342,(R Z5728 u103 103),Z1342,Z1342⟩,⟨Z2252,Z6542,Z2252,Z2252⟩,⟨Z3260,(R (R Z7629 u64 64) u110 110),Z3260,Z3260⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R Z5190 u124 124),(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨Z1531,Z5986,Z1531,Z1531⟩,⟨Z2585,(R Z6805 u64 64),Z2585,Z2585⟩,⟨Z3530,(R Z7812 u110 110),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3789,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1090,(R Z5462 u103 103),Z1090,Z1090⟩,⟨(R u53 Z1885 53),Z6210,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2845 117),Z7125,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4309,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1230 u96 96),(R (R Z5621 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 Z2128 121),Z6417,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3011 57),(R (R Z7452 u64 64) u80 80),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z618,(R Z4609 u124 124),Z618,Z618⟩,⟨Z1381,(R Z5803 u114 114),Z1381,Z1381⟩,⟨Z2320,Z6601,Z2320,Z2320⟩,⟨Z3351,Z7691,Z3351,Z3351⟩⟩,⟨⟨Z888,(R Z5260 u103 103),Z888,Z888⟩,⟨(R (R Z1574 u15 15) u32 32),Z6030,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u52 Z2680 52),(R (R Z6880 u64 64) u110 110),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3587⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3829,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1119,(R (R Z5509 u32 32) u96 96),Z1119,Z1119⟩,⟨Z1940,Z6273,Z1940,Z1940⟩,⟨(R Z2910 u116 116),Z7177,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4426 u32 32) u96 96) u103 103),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1279 121),(R (R (R Z5644 u32 32) u96 96) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u42 Z2162 42),Z6471,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7511 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4690 u114 114),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1418,Z5831,Z1418,Z1418⟩,⟨Z2418,(R Z6649 u64 64),Z2418,Z2418⟩,⟨Z3390,Z7715,Z3390,Z3390⟩⟩,⟨⟨Z942,Z5331,Z942,Z942⟩,⟨(R u65 Z1689 65),Z6082,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2736 53),(R Z6967 u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u52 (R u4 Z986 4) 52),(R Z5407 u114 114),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨Z1799,Z6137,Z1799,Z1799⟩,⟨(R u53 Z2757 53),(R Z7015 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3878,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1154,Z5562,Z1154,Z1154⟩,⟨Z1985,(R Z6326 u80 80),Z1985,Z1985⟩,⟨(R u121 Z2937 121),(R Z7287 u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4461 u32 32) u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1327,(R Z5699 u124 124),Z1327,Z1327⟩,⟨Z2230,Z6513,Z2230,Z2230⟩,⟨Z3228,Z7579,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5121 u32 32) u96 96) u114 114),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1476,Z5958,Z1476,Z1476⟩,⟨(R u112 (R (R Z2504 u80 80) u110 110) 112),Z6742,(R u112 (R (R Z2504 u80 80) u110 110) 112),(R u112 (R (R Z2504 u80 80) u110 110) 112)⟩,⟨Z3488,(R Z7762 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3749,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z5438 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u52 (R u4 Z1837 4) 52),Z6177,(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u53 Z2809 53),(R Z7091 u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z302 u15 15),Z4198,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1182,(R (R Z5597 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u112 Z2073 112),Z6377,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2953 57),(R Z7428 u80 80),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4536 u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1349,(R (R Z5739 u103 103) u114 114),Z1349,Z1349⟩,⟨(R u112 Z2273 112),(R Z6553 u110 110),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 Z3293 112),(R Z7642 u64 64),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5211 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1535,Z5997,Z1535,Z1535⟩,⟨Z2639,Z6830,Z2639,Z2639⟩,⟨Z3546,(R (R Z7839 u64 64) u110 110),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3797,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1099,Z5480,Z1099,Z1099⟩,⟨(R u117 Z1914 117),(R Z6233 u80 80),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u52 Z2878 52),Z7132,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u4 Z353 4),Z4322,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1234 u96 96),(R (R (R Z5626 u32 32) u96 96) u114 114),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u42 Z2141 42),Z6426,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u57 Z3015 57),(R (R Z7467 u64 64) u80 80),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4630,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1388,(R Z5808 u124 124),Z1388,Z1388⟩,⟨(R Z2345 u110 110),Z6610,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3357,(R Z7696 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z911,(R Z5267 u103 103),Z911,Z911⟩,⟨Z1592,(R Z6042 u80 80),Z1592,Z1592⟩,⟨(R u52 Z2690 52),(R Z6900 u64 64),(R u52 Z2690 52),(R u52 Z2690 52)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3837,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1124,(R (R (R Z5515 u32 32) u96 96) u114 114),Z1124,Z1124⟩,⟨Z1947,(R Z6289 u64 64),Z1947,Z1947⟩,⟨(R u57 Z2917 57),Z7217,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4439 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1294,(R (R Z5648 u32 32) u96 96),Z1294,Z1294⟩,⟨Z2195,(R Z6478 u110 110),Z2195,Z2195⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7519,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4706,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1423,Z5837,Z1423,Z1423⟩,⟨(R u112 Z2428 112),(R Z6670 u64 64),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3418,(R Z7722 u64 64),Z3418,Z3418⟩⟩,⟨⟨Z954,(R (R (R Z5341 u32 32) u96 96) u103 103),Z954,Z954⟩,⟨(R u65 Z1700 65),(R Z6098 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2740 117),(R Z6981 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z999 68),(R Z5415 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1815,Z6145,Z1815,Z1815⟩,⟨(R u53 Z2761 53),(R Z7038 u80 80),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3882,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1161,Z5583,Z1161,Z1161⟩,⟨Z2000,(R (R Z6334 u80 80) u110 110),Z2000,Z2000⟩,⟨(R u121 Z2941 121),Z7343,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4466 u32 32) u96 96),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1334,(R Z5705 u124 124),Z1334,Z1334⟩,⟨Z2236,(R Z6519 u110 110),Z2236,Z2236⟩,⟨(R Z3235 u64 64),(R Z7587 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R (R Z5125 u32 32) u96 96),(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨Z1497,Z5966,Z1497,Z1497⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6768,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3495,(R Z7791 u110 110),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3754,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z5442 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1853 68),Z6185,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2819 53),Z7112,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u79 Z321 79),Z4258,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1205,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1205,Z1205⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z6386 u110 110),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z2979 121),(R Z7435 u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4550 u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1364,(R Z5746 u103 103),Z1364,Z1364⟩,⟨Z2299,(R Z6565 u64 64),Z2299,Z2299⟩,⟨Z3317,(R Z7659 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5238 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u78 Z1545 78),Z6006,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2662 u116 116),Z6836,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3566,(R (R Z7850 u64 64) u110 110),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3803,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1105,(R Z5495 u114 114),Z1105,Z1105⟩,⟨Z1926,Z6245,Z1926,Z1926⟩,⟨Z2895,Z7146,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z372 68),Z4350,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1248 57),(R (R Z5630 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u42 Z2149 42),Z6438,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u121 Z3039 121),(R (R (R Z7485 u64 64) u80 80) u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4646,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1392,(R Z5815 u124 124),Z1392,Z1392⟩,⟨(R u42 Z2354 42),Z6618,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3375,Z7702,Z3375,Z3375⟩⟩,⟨⟨(R Z916 u114 114),(R (R Z5314 u32 32) u96 96),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u79 Z1596 79),Z6057,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u53 Z2724 53),(R Z6934 u80 80),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3620⟩⟩,⟨⟨⟨Z175,Z3854,Z175,Z175⟩,⟨Z1128,(R (R Z5519 u32 32) u96 96),Z1128,Z1128⟩,⟨Z1951,(R Z6298 u80 80),Z1951,Z1951⟩,⟨(R u57 Z2921 57),(R Z7237 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4447 u32 32) u96 96) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1302,(R (R Z5652 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2206,(R Z6492 u64 64),Z2206,Z2206⟩,⟨Z3178,Z7533,Z3178,Z3178⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R Z4727 u124 124),(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨(R Z1444 u124 124),(R Z5866 u124 124),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u112 (R u79 Z2434 79) 112),(R Z6686 u64 64),(R u112 (R u79 Z2434 79) 112),(R u112 (R u79 Z2434 79) 112)⟩,⟨Z3427,(R Z7727 u110 110),Z3427,Z3427⟩⟩,⟨⟨Z964,(R (R Z5347 u32 32) u96 96),Z964,Z964⟩,⟨Z1735,Z6106,Z1735,Z1735⟩,⟨(R u117 Z2744 117),Z6986,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3692,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z970,(R Z5357 u114 114),Z970,Z970⟩,⟨(R (R Z1764 u106 106) u114 114),Z6117,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u117 Z2750 117),(R Z7000 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3866,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1134,(R (R Z5539 u103 103) u124 124),Z1134,Z1134⟩,⟨(R Z1971 u110 110),(R Z6309 u80 80),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2929 57),Z7243,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u42 Z450 42),(R (R Z4452 u32 32) u96 96),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1313,(R Z5684 u124 124),Z1313,Z1313⟩,⟨Z2215,Z6498,Z2215,Z2215⟩,⟨(R Z3184 u64 64),(R Z7556 u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u79 Z743 79),(R Z5077 u103 103),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1453,Z5914,Z1453,Z1453⟩,⟨(R u112 Z2485 112),Z6720,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3446,Z7743,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3732,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1013 68),(R Z5428 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1825 4),Z6158,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2783 117),(R Z7068 u80 80),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z262 78),Z4122,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1172,(R (R Z5589 u32 32) u96 96),Z1172,Z1172⟩,⟨Z2034,Z6358,Z2034,Z2034⟩,⟨Z2946,(R Z7352 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z546,Z4482,Z546,Z546⟩,⟨Z1339,(R Z5723 u103 103),Z1339,Z1339⟩,⟨Z2241,Z6537,Z2241,Z2241⟩,⟨Z3247,(R Z7601 u110 110),Z3247,Z3247⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z5178 u114 114),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1507,Z5978,Z1507,Z1507⟩,⟨(R u52 Z2573 52),Z6794,(R u52 Z2573 52),(R u52 Z2573 52)⟩,⟨Z3505,(R Z7807 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3780,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1082,(R Z5456 u103 103),Z1082,Z1082⟩,⟨Z1871,Z6202,Z1871,Z1871⟩,⟨(R u117 Z2834 117),Z7122,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4290 u114 114),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1221,(R (R Z5617 u32 32) u96 96),Z1221,Z1221⟩,⟨(R u121 Z2123 121),Z6409,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3002 57),(R Z7441 u80 80),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4602,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1375,(R Z5793 u124 124),Z1375,Z1375⟩,⟨Z2313,Z6577,Z2313,Z2313⟩,⟨Z3331,(R (R Z7684 u64 64) u110 110),Z3331,Z3331⟩⟩,⟨⟨Z882,(R (R (R Z5244 u32 32) u96 96) u124 124),Z882,Z882⟩,⟨Z1566,(R Z6025 u64 64),Z1566,Z1566⟩,⟨(R u52 Z2671 52),Z6860,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3583⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3823,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1116,Z5505,Z1116,Z1116⟩,⟨Z1937,Z6261,Z1937,Z1937⟩,⟨(R Z2907 u116 116),(R Z7166 u64 64),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4406,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),(R (R (R Z5641 u32 32) u96 96) u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u42 Z2159 42),Z6465,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u52 Z3072 52),Z7502,(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4683 u114 114) u124 124),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1403,(R Z5826 u114 114),Z1403,Z1403⟩,⟨Z2412,Z6634,Z2412,Z2412⟩,⟨Z3384,(R Z7711 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z938,(R (R Z5327 u32 32) u96 96),Z938,Z938⟩,⟨Z1659,Z6074,Z1659,Z1659⟩,⟨(R u53 Z2731 53),Z6953,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3712,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u52 (R u4 Z980 4) 52),Z5389,(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨Z1788,Z6126,Z1788,Z1788⟩,⟨(R u53 Z2754 53),Z7010,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3875,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1143,Z5557,Z1143,Z1143⟩,⟨(R Z1976 u110 110),(R Z6318 u80 80),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2934 121),Z7248,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z478 78),(R (R (R Z4458 u32 32) u96 96) u124 124),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1322,(R (R Z5695 u114 114) u124 124),Z1322,Z1322⟩,⟨Z2224,Z6506,Z2224,Z2224⟩,⟨(R Z3208 u110 110),(R Z7574 u110 110),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5116 u32 32) u96 96) u103 103),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1470,(R Z5938 u110 110),Z1470,Z1470⟩,⟨(R u112 (R Z2501 u110 110) 112),(R Z6730 u64 64),(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,⟨Z3472,(R Z7755 u110 110),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3738,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z5434 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1833 4),Z6170,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2806,(R (R Z7081 u64 64) u80 80),Z2806,Z2806⟩⟩,⟨⟨(R u78 Z274 78),(R Z4178 u124 124),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1178,(R (R Z5594 u32 32) u96 96),Z1178,Z1178⟩,⟨(R u112 Z2067 112),Z6369,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2950 57),(R (R Z7410 u64 64) u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4504 u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1343,(R (R Z5729 u103 103) u124 124),Z1343,Z1343⟩,⟨(R u42 Z2256 42),Z6545,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3261,Z7633,Z3261,Z3261⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R Z5195 u32 32) u96 96),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u78 Z1532 78),Z5989,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2613,Z6812,Z2613,Z2613⟩,⟨Z3531,(R (R Z7814 u64 64) u110 110),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3793,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1093,(R Z5463 u103 103),Z1093,Z1093⟩,⟨(R u117 Z1903 117),Z6213,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2847 117),(R Z7127 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4311,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1231,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1231,Z1231⟩,⟨(R Z2131 u106 106),Z6418,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3012 57),(R Z7461 u80 80),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z619,(R Z4610 u124 124),Z619,Z619⟩,⟨Z1384,(R (R Z5804 u114 114) u124 124),Z1384,Z1384⟩,⟨Z2321,Z6602,Z2321,Z2321⟩,⟨Z3352,Z7692,Z3352,Z3352⟩⟩,⟨⟨Z892,(R Z5263 u103 103),Z892,Z892⟩,⟨(R (R Z1578 u15 15) u32 32),Z6033,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u52 Z2681 52),Z6890,(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3830,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1121,(R (R (R Z5510 u32 32) u96 96) u103 103),Z1121,Z1121⟩,⟨Z1942,Z6274,Z1942,Z1942⟩,⟨(R Z2911 u116 116),Z7181,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4428 u32 32) u96 96) u103 103),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1280 121),(R (R Z5645 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,Z6473,Z2189,Z2189⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7514,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z641 79),Z4696,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R Z1419 u32 32),Z5834,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2423 u15 15) u48 48),Z6654,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3412,(R Z7717 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z948,Z5332,Z948,Z948⟩,⟨(R u65 Z1692 65),(R Z6085 u110 110),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2737 117),(R Z6970 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z987 4),Z5408,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1805,Z6138,Z1805,Z1805⟩,⟨(R u53 Z2758 53),(R Z7021 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z225,Z3879,Z225,Z225⟩,⟨Z1157,(R Z5563 u124 124),Z1157,Z1157⟩,⟨Z1986,(R Z6329 u80 80),Z1986,Z1986⟩,⟨(R u121 Z2938 121),(R (R Z7289 u64 64) u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4462 u32 32) u96 96),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1328,Z5701,Z1328,Z1328⟩,⟨Z2233,Z6514,Z2233,Z2233⟩,⟨(R Z3232 u64 64),Z7580,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5122 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1485,Z5961,Z1485,Z1485⟩,⟨(R u112 (R (R Z2506 u80 80) u110 110) 112),Z6745,(R u112 (R (R Z2506 u80 80) u110 110) 112),(R u112 (R (R Z2506 u80 80) u110 110) 112)⟩,⟨Z3489,(R (R Z7765 u64 64) u110 110),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3750,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z5439 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u52 (R u4 Z1838 4) 52),Z6178,(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u53 Z2810 53),(R Z7094 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4202 u32 32) u96 96),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1186,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1186,Z1186⟩,⟨(R u112 Z2076 112),Z6378,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 (R u42 Z2954 42) 57),(R (R Z7430 u80 80) u110 110),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4542 u103 103) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1352,(R (R (R Z5740 u103 103) u114 114) u124 124),Z1352,Z1352⟩,⟨(R u112 Z2275 112),(R Z6554 u110 110),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u112 Z3298 112),(R Z7648 u110 110),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5222 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u78 Z1536 78),Z5998,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2659,Z6831,Z2659,Z2659⟩,⟨Z3548,(R Z7841 u64 64),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3799,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1100,Z5483,Z1100,Z1100⟩,⟨(R u117 Z1917 117),(R Z6234 u80 80),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2883 u64 64),(R Z7133 u110 110),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4326 u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1235,(R (R Z5627 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u42 Z2143 42),Z6429,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u121 Z3036 121),(R (R Z7475 u80 80) u110 110),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4634,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1389,Z5810,Z1389,Z1389⟩,⟨(R Z2346 u110 110),(R Z6613 u110 110),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3359,Z7699,Z3359,Z3359⟩⟩,⟨⟨(R Z913 u114 114),Z5277,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u79 Z1593 79),Z6046,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u53 Z2721 53),Z6910,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3839,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1125,(R (R Z5516 u32 32) u96 96),Z1125,Z1125⟩,⟨Z1948,(R Z6293 u80 80),Z1948,Z1948⟩,⟨(R u57 Z2918 57),Z7221,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4440 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1296,(R (R Z5649 u32 32) u96 96),Z1296,Z1296⟩,⟨Z2196,(R Z6489 u64 64),Z2196,Z2196⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7525,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4707,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1441 u96 96),(R (R Z5854 u114 114) u124 124),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u112 Z2430 112),(R Z6673 u110 110),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3422,(R Z7723 u110 110),Z3422,Z3422⟩⟩,⟨⟨Z956,(R (R Z5343 u32 32) u96 96),Z956,Z956⟩,⟨Z1706,(R Z6100 u64 64),Z1706,Z1706⟩,⟨(R u117 Z2741 117),Z6982,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3725,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1002 68),Z5417,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1816 u103 103),Z6146,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2762 53),Z7042,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3883,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1163,(R Z5584 u124 124),Z1163,Z1163⟩,⟨Z2001,(R Z6337 u80 80),Z2001,Z2001⟩,⟨(R u121 Z2942 121),Z7344,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z531 79),(R (R Z4467 u32 32) u96 96),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1335,(R Z5706 u124 124),Z1335,Z1335⟩,⟨Z2237,Z6521,Z2237,Z2237⟩,⟨Z3237,Z7588,Z3237,Z3237⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),(R (R Z5126 u32 32) u96 96),(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨Z1498,(R Z5969 u80 80),Z1498,Z1498⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6781 u80 80),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3498,Z7797,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3756,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5443 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1857 68),Z6189,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2820 53),(R Z7114 u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z330 u103 103),(R (R Z4262 u32 32) u96 96),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R Z1207 u32 32),(R (R (R Z5604 u32 32) u96 96) u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z6397 u64 64),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R (R (R Z2998 u106 106) u114 114) u124 124),(R Z7437 u80 80),(R (R (R Z2998 u106 106) u114 114) u124 124),(R (R (R Z2998 u106 106) u114 114) u124 124)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4551 u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1367,(R Z5749 u103 103),Z1367,Z1367⟩,⟨Z2302,(R Z6567 u64 64),Z2302,Z2302⟩,⟨Z3319,(R Z7666 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z859,(R (R Z5239 u32 32) u96 96),Z859,Z859⟩,⟨(R u78 Z1546 78),Z6009,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2663 u116 116),(R Z6838 u64 64),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3568⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3805,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1108,Z5499,Z1108,Z1108⟩,⟨Z1928,Z6249,Z1928,Z1928⟩,⟨Z2899,Z7149,Z2899,Z2899⟩⟩,⟨⟨(R u68 Z373 68),Z4354,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1265 121),(R (R Z5631 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u42 Z2151 42),Z6449,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z3040 121),(R (R Z7487 u64 64) u80 80),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z4674 u114 114),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1393,Z5816,Z1393,Z1393⟩,⟨Z2356,(R Z6625 u64 64),Z2356,Z2356⟩,⟨Z3376,(R Z7704 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z917,Z5315,Z917,Z917⟩,⟨Z1597,Z6058,Z1597,Z1597⟩,⟨(R u53 Z2725 53),(R Z6935 u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3621⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3858,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1129,(R (R Z5520 u32 32) u96 96),Z1129,Z1129⟩,⟨Z1954,(R Z6301 u80 80),Z1954,Z1954⟩,⟨(R u57 Z2922 57),Z7238,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4448 u32 32) u96 96) u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1305,(R Z5654 u103 103),Z1305,Z1305⟩,⟨Z2207,Z6493,Z2207,Z2207⟩,⟨(R Z3179 u64 64),(R Z7535 u110 110),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z4731,(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5871,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u112 (R u79 Z2437 79) 112),(R Z6690 u110 110),(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩,⟨Z3430,(R (R Z7729 u64 64) u110 110),Z3430,Z3430⟩⟩,⟨⟨Z966,(R (R Z5348 u32 32) u96 96),Z966,Z966⟩,⟨(R Z1760 u106 106),(R Z6109 u80 80),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2745 117),(R Z6988 u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3696,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z973 4),Z5362,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1765,Z6118,Z1765,Z1765⟩,⟨(R u117 Z2751 117),Z7003,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3868,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1135,(R Z5540 u103 103),Z1135,Z1135⟩,⟨(R Z1972 u110 110),(R Z6310 u80 80),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2930 121),(R Z7244 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u42 Z456 42),(R (R Z4454 u32 32) u96 96),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1314,Z5686,Z1314,Z1314⟩,⟨Z2219,Z6501,Z2219,Z2219⟩,⟨(R Z3205 u110 110),Z7558,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5089 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1455,Z5922,Z1455,Z1455⟩,⟨(R u112 Z2486 112),Z6724,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3469,(R Z7744 u110 110),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1018 u116 116),Z5430,(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R u4 Z1827 4),(R Z6165 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2787 117),(R Z7071 u80 80),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4138 u32 32) u96 96),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1174,(R (R Z5590 u32 32) u96 96),Z1174,Z1174⟩,⟨(R Z2052 u48 48),Z6361,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2947 57),(R Z7361 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4490 u114 114),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1340,(R Z5724 u103 103),Z1340,Z1340⟩,⟨Z2242,Z6538,Z2242,Z2242⟩,⟨Z3258,(R Z7611 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R Z5179 u114 114),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1509,Z5981,Z1509,Z1509⟩,⟨(R u52 Z2576 52),Z6795,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3506,Z7809,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3782,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1087,(R Z5459 u103 103),Z1087,Z1087⟩,⟨(R u53 Z1874 53),Z6205,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2836 117),Z7123,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4294,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1224,(R (R (R Z5619 u32 32) u96 96) u114 114),Z1224,Z1224⟩,⟨(R u121 Z2125 121),Z6410,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3003 57),(R (R Z7443 u64 64) u80 80),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z595 u80 80),Z4604,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1376,Z5794,Z1376,Z1376⟩,⟨Z2316,Z6578,Z2316,Z2316⟩,⟨Z3337,(R Z7686 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z885,(R (R Z5245 u32 32) u96 96),Z885,Z885⟩,⟨Z1568,(R Z6026 u64 64),Z1568,Z1568⟩,⟨(R u52 Z2677 52),(R Z6862 u64 64),(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3826,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1117,(R Z5506 u124 124),Z1117,Z1117⟩,⟨Z1938,Z6262,Z1938,Z1938⟩,⟨(R Z2908 u116 116),(R Z7167 u110 110),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4419,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R (R (R Z5642 u32 32) u96 96) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u42 Z2160 42),Z6469,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R Z3075 u64 64),Z7504,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4684 u114 114) u124 124),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1404,(R Z5829 u124 124),Z1404,Z1404⟩,⟨Z2413,(R Z6637 u110 110),Z2413,Z2413⟩,⟨Z3385,Z7712,Z3385,Z3385⟩⟩,⟨⟨Z940,Z5328,Z940,Z940⟩,⟨(R u1 Z1663 1),Z6077,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2732 53),(R Z6958 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3713,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z982 4),(R Z5404 u114 114),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1789,Z6129,Z1789,Z1789⟩,⟨(R u53 Z2755 53),(R Z7012 u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3876,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1146,Z5558,Z1146,Z1146⟩,⟨Z1982,(R Z6321 u80 80),Z1982,Z1982⟩,⟨(R u121 Z2935 121),(R Z7256 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4459 u32 32) u96 96) u124 124),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1325,(R Z5697 u114 114),Z1325,Z1325⟩,⟨Z2225,Z6509,Z2225,Z2225⟩,⟨(R Z3209 u110 110),(R Z7577 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5118 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1472,Z5954,Z1472,Z1472⟩,⟨(R u112 (R (R Z2502 u80 80) u110 110) 112),Z6734,(R u112 (R (R Z2502 u80 80) u110 110) 112),(R u112 (R (R Z2502 u80 80) u110 110) 112)⟩,⟨Z3473,(R Z7758 u64 64),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3739,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5435 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u52 (R u4 Z1834 4) 52),(R Z6173 u80 80),(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u53 Z2807 53),Z7083,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z277,Z4182,Z277,Z277⟩,⟨Z1179,(R (R (R Z5595 u32 32) u96 96) u124 124),Z1179,Z1179⟩,⟨(R u112 Z2070 112),Z6370,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2951 57),(R Z7412 u80 80),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4530 u103 103) u114 114),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1346,(R Z5730 u103 103),Z1346,Z1346⟩,⟨(R u42 Z2258 42),Z6546,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3263,Z7635,Z3263,Z3263⟩⟩,⟨⟨(R u1 Z814 1),Z5199,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1533,Z5990,Z1533,Z1533⟩,⟨(R u52 Z2621 52),Z6823,(R u52 Z2621 52),(R u52 Z2621 52)⟩,⟨Z3534,(R Z7816 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3794,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1096,Z5476,Z1096,Z1096⟩,⟨(R u117 Z1905 117),Z6214,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2859,Z7129,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z351 4),Z4314,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1232 u96 96),(R (R Z5623 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u42 Z2137 42),Z6422,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u57 Z3013 57),(R (R Z7464 u80 80) u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4618,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1386,(R Z5805 u114 114),Z1386,Z1386⟩,⟨(R Z2342 u110 110),Z6606,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3353,(R Z7693 u110 110),Z3353,Z3353⟩⟩,⟨⟨Z895,(R (R Z5265 u103 103) u124 124),Z895,Z895⟩,⟨Z1590,Z6034,Z1590,Z1590⟩,⟨(R u52 Z2684 52),Z6895,(R u52 Z2684 52),(R u52 Z2684 52)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3833,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1122,(R (R Z5512 u32 32) u96 96),Z1122,Z1122⟩,⟨Z1944,(R Z6277 u110 110),Z1944,Z1944⟩,⟨(R u57 Z2914 57),(R Z7191 u80 80),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4434 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1282,(R (R Z5646 u32 32) u96 96),Z1282,Z1282⟩,⟨Z2193,Z6474,Z2193,Z2193⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7516,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4700 u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1420 u32 32),(R Z5835 u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2425 u15 15) u48 48),(R Z6657 u110 110),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3413,(R Z7719 u110 110),Z3413,Z3413⟩⟩,⟨⟨Z950,Z5339,Z950,Z950⟩,⟨(R u65 Z1694 65),(R Z6086 u110 110),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2738 117),Z6976,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u52 (R u4 Z989 4) 52),(R Z5409 u124 124),(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨(R Z1813 u103 103),Z6141,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2759 53),(R Z7030 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z228,Z3880,Z228,Z228⟩,⟨Z1158,Z5564,Z1158,Z1158⟩,⟨Z1995,(R Z6330 u80 80),Z1995,Z1995⟩,⟨(R u121 Z2939 121),(R Z7296 u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4464 u32 32) u96 96),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1330,(R Z5702 u124 124),Z1330,Z1330⟩,⟨Z2234,(R Z6517 u110 110),Z2234,Z2234⟩,⟨(R Z3233 u64 64),Z7582,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R (R Z5123 u32 32) u96 96),(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨Z1495,Z5962,Z1495,Z1495⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6752,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3491,(R Z7767 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3752,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1062 117),(R (R (R Z5440 u32 32) u96 96) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1848 68),Z6181,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2817 53),(R Z7103 u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z306 u15 15),Z4222,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1198,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1198,Z1198⟩,⟨(R Z2079 u103 103),Z6381,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2955 57),(R (R Z7433 u64 64) u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4546 u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1358,(R (R Z5741 u103 103) u114 114),Z1358,Z1358⟩,⟨(R (R Z2292 u106 106) u124 124),Z6557,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u112 Z3304 112),(R Z7651 u64 64),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5235 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u78 Z1543 78),Z6001,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R Z2660 u116 116),Z6832,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3550,(R Z7843 u110 110),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3800,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1101,(R Z5485 u124 124),Z1101,Z1101⟩,⟨(R Z1919 u103 103),Z6238,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2893,(R Z7136 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u68 Z366 68),Z4338,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1239 57),(R (R Z5628 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u42 Z2145 42),Z6430,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u121 Z3037 121),(R Z7476 u80 80),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z4638 u124 124),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1390,(R Z5811 u124 124),Z1390,Z1390⟩,⟨Z2347,(R Z6614 u110 110),Z2347,Z2347⟩,⟨Z3372,Z7700,Z3372,Z3372⟩⟩,⟨⟨(R Z914 u114 114),Z5288,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1594,Z6049,Z1594,Z1594⟩,⟨(R u53 Z2722 53),(R Z6916 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3606⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3840,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1126,(R (R Z5517 u32 32) u96 96),Z1126,Z1126⟩,⟨Z1949,(R Z6294 u80 80),Z1949,Z1949⟩,⟨(R u57 Z2919 57),Z7230,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4445 u32 32) u96 96) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1299,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1299,Z1299⟩,⟨Z2198,(R Z6490 u64 64),Z2198,Z2198⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7527 u110 110),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4714,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5855 u114 114),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u112 (R u79 Z2431 79) 112),(R Z6674 u110 110),(R u112 (R u79 Z2431 79) 112),(R u112 (R u79 Z2431 79) 112)⟩,⟨Z3424,Z7724,Z3424,Z3424⟩⟩,⟨⟨Z958,(R (R Z5344 u32 32) u96 96),Z958,Z958⟩,⟨Z1712,Z6101,Z1712,Z1712⟩,⟨(R u117 Z2742 117),Z6983,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3726,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),(R (R Z5418 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1817 u103 103),Z6149,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2763 53),Z7048,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z253 u14 14),Z3884,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1165,(R Z5585 u124 124),Z1165,Z1165⟩,⟨Z2003,(R (R Z6345 u64 64) u80 80),Z2003,Z2003⟩,⟨(R u121 Z2943 121),Z7347,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4468 u32 32) u96 96),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1336,Z5707,Z1336,Z1336⟩,⟨Z2238,(R Z6529 u64 64),Z2238,Z2238⟩,⟨Z3243,(R Z7593 u110 110),Z3243,Z3243⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R Z5140 u103 103),(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨Z1499,(R Z5970 u80 80),Z1499,Z1499⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6782 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3500,Z7800,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3763,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5451 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1859 68),Z6190,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2821 53),(R Z7117 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z334,(R (R Z4263 u32 32) u96 96),Z334,Z334⟩,⟨Z1212,(R (R (R (R Z5605 u32 32) u96 96) u103 103) u124 124),Z1212,Z1212⟩,⟨(R u57 (R u42 Z2093 42) 57),(R Z6398 u64 64),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨Z2999,(R Z7438 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z581 68),(R Z4598 u114 114),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1370,(R (R Z5750 u103 103) u124 124),Z1370,Z1370⟩,⟨Z2304,(R Z6568 u64 64),Z2304,Z2304⟩,⟨Z3321,(R Z7672 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z864,(R (R (R Z5241 u32 32) u96 96) u114 114),Z864,Z864⟩,⟨(R Z1548 u96 96),Z6010,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2665,(R Z6847 u64 64),Z2665,Z2665⟩,Z3570⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3806,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1110,(R Z5500 u124 124),Z1110,Z1110⟩,⟨Z1931,Z6250,Z1931,Z1931⟩,⟨Z2901,(R Z7151 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4370 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1268 121),(R (R (R Z5638 u32 32) u96 96) u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u42 Z2154 42),Z6453,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u121 Z3041 121),Z7490,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4676 u114 114),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1394,(R Z5823 u114 114),Z1394,Z1394⟩,⟨(R u42 Z2365 42),(R Z6626 u64 64),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3378,Z7707,Z3378,Z3378⟩⟩,⟨⟨Z922,Z5318,Z922,Z922⟩,⟨(R u79 Z1598 79),Z6061,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u53 Z2726 53),(R Z6940 u80 80),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3859,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1130,Z5531,Z1130,Z1130⟩,⟨Z1962,(R Z6302 u80 80),Z1962,Z1962⟩,⟨(R u57 Z2926 57),Z7239,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4449 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1308,(R Z5655 u103 103),Z1308,Z1308⟩,⟨Z2210,Z6494,Z2210,Z2210⟩,⟨(R Z3180 u64 64),(R Z7538 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z5060 u32 32) u96 96),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5882,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u79 Z2440 79),(R (R Z6697 u64 64) u110 110),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3441,(R Z7731 u64 64),Z3441,Z3441⟩⟩,⟨⟨Z967,(R (R (R Z5349 u32 32) u96 96) u124 124),Z967,Z967⟩,⟨(R Z1761 u114 114),(R Z6110 u80 80),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u117 Z2747 117),Z6989,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30643 ok30643)
