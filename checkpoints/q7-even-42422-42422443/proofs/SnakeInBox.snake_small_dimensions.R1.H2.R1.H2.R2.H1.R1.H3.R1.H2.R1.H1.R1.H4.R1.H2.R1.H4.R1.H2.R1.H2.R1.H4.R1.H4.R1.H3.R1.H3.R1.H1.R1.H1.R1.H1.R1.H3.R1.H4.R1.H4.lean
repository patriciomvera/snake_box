import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s16522 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1153006176397639692) (lf 90117) (lf 90117)) (lf 15637815465) (lf 6510272591) (lf 3375485)) (node (node (lf 113810124972175) (lf 1153029266276384782) (lf 113810124972175) (lf 113810124972175)) (lf 11511308765289616048152) (lf 2105521) (lf 16643981340)) (node (node (lf 1253527) (lf 8117306070738196004896) (lf 1253527) (lf 1253527)) (lf 98531217821735768226848774) (lf 9445854497302812360888) (lf 11677564974)) (node (node (lf 105014032031887) (lf 8117414170323392626744) (lf 105014032031887) (lf 105014032031887)) (lf 14430134419) (lf 3424565) (lf 13825441870))) (node (node (node (lf 873787397950750854) (lf 6936768482219049484300) (lf 873787397950750854) (lf 873787397950750854)) (lf 91277957943849737030778894) (lf 6510321697) (lf 11678048302)) (node (node (lf 3288473613) (lf 7010483406417541988374) (lf 3288473613) (lf 3288473613)) (lf 94905178124557991190806554) (lf 2023669) (lf 98966650126366)) (node (node (lf 102815008776339) (lf 7969840204539308245024) (lf 102815008776339) (lf 102815008776339)) (lf 7047028805) (lf 141304358953151) (lf 113261777895476)) (node (node (lf 88521290481808) (lf 1153030368875036732) (lf 88521290481808) (lf 88521290481808)) (lf 5973401623) (lf 3195205) (lf 16643981408))) (node (node (node (lf 598041) (lf 8117540246923703418892) (lf 598041) (lf 598041)) (lf 97318457376912) (lf 108203214782563297027211302) (lf 1106044)) (node (node (lf 1812127763) (lf 7674701301061115166742) (lf 1812127763) (lf 1812127763)) (lf 68723570810925) (lf 8523817079) (lf 963857188119035934)) (node (node (lf 51131384569883) (lf 7969786163542802956324) (lf 51131384569883) (lf 51131384569883)) (lf 5167996939) (lf 3326217) (lf 819254)) (node (node (lf 11275640994) (lf 1153042464845299792) (lf 11275640994) (lf 11275640994)) (lf 66526963769431) (lf 3293529) (lf 963883578277150798))) (node (node (node (lf 9597722763) (lf 7674566188674247294990) (lf 9597722763) (lf 9597722763)) (lf 12685090997) (lf 16712016041) (lf 11677319196)) (node (node (lf 84023517438318590189256710) (lf 8117360110635189665818) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 140200551866527) (lf 2039929) (lf 16643981356)) (node (node (lf 17044242358287) (lf 1153042462026727462) (lf 17044242358287) (lf 17044242358287)) (lf 13960339598) (lf 3490077) (lf 12483264570)) (node (lf 3288670247) (lf 53332555817037) (lf 3457383) (lf 126452159529056)))) (node (node (node (node (lf 155659) (lf 6936696424625011425292) (lf 155659) (lf 155659)) (lf 3959808043) (lf 8523620383) (lf 3473789)) (node (node (lf 113811198828687) (lf 1153042460416114702) (lf 113811198828687) (lf 113811198828687)) (lf 136351858458792) (lf 15638077617) (lf 6443073564)) (node (node (lf 1319065) (lf 6936768493214165762080) (lf 1319065) (lf 1319065)) (lf 127008023109831) (lf 9445854496202495295672) (lf 11677728814)) (node (node (lf 855771900802187406) (lf 1153035866164822072) (lf 855771900802187406) (lf 855771900802187406)) (lf 1728709) (lf 3211577) (lf 14362116182))) (node (node (node (lf 122887) (lf 8117396131735627300876) (lf 122887) (lf 122887)) (lf 104465417232550) (lf 53332555800657) (lf 136347495350279)) (node (node (lf 5436219409) (lf 6936723451720333836310) (lf 5436219409) (lf 5436219409)) (lf 104466222637234) (lf 2023603) (lf 113260301500446)) (node (node (lf 120409073901723) (lf 1153025968949411872) (lf 120409073901723) (lf 120409073901723)) (lf 13490512069) (lf 17181958334) (lf 136351522422836)) (node (node (lf 88521290481808) (lf 8117540273311982485564) (lf 88521290481808) (lf 88521290481808)) (lf 119311441748119) (lf 3211591) (lf 136354877866086))) (node (node (node (lf 1253511) (lf 5682272792713718054926) (lf 1253511) (lf 1253511)) (lf 3959873587) (lf 135255501365414) (lf 1117005965339246599)) (node (node (lf 1728659) (lf 1153030366324899862) (lf 1728659) (lf 1728659)) (lf 1548474) (lf 8523800679) (lf 1144001175227203614)) (node (node (lf 51131384569869) (lf 1153024869706203172) (lf 51131384569869) (lf 51131384569869)) (lf 51132458639373) (lf 3326221) (lf 17046683702)) (node (lf 56628540203047) (lf 14564384969) (lf 3473755) (lf 9371927887421373104206))) (node (node (node (lf 42334217805837) (lf 1153011674090078222) (lf 42334217805837) (lf 42334217805837)) (lf 34638441930791) (lf 811051) (lf 442396)) (node (node (lf 118208171532435) (lf 7674692296060883664922) (lf 118208171532435) (lf 118208171532435)) (lf 139650796044446) (lf 13872496543863466033208) (lf 117654187327532)) (node (node (lf 4228112411) (lf 8117414165925346115632) (lf 4228112411) (lf 4228112411)) (lf 53331750412365) (lf 3277089) (lf 102262903668794)) (node (lf 3825541157) (lf 51133398229021) (lf 3506539) (lf 1152999579327774732)))) (node (node (node (node (lf 548883) (lf 1153009474932572172) (lf 548883) (lf 548883)) (lf 33538124849165) (lf 8523571279) (lf 3383707)) (node (node (lf 7600842271574581174406) (lf 6789095455934860443670) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 1116994424494424216) (lf 958563) (lf 981902372551442460)) (node (node (lf 14563942553) (lf 8560081971703559094304) (lf 14563942553) (lf 14563942553)) (lf 8486466157489772093574) (lf 1007675) (lf 139649654702126)) (node (node (lf 53328528793629) (lf 7969849227131725791292) (lf 53328528793629) (lf 53328528793629)) (lf 2007257) (lf 3359035) (lf 139652339056726))) (node (node (node (lf 1171591) (lf 7969840193544191967244) (lf 1171591) (lf 1171591)) (lf 1450033) (lf 12986944727638820388896) (lf 927843786880041018)) (node (node (lf 14026940559) (lf 6936804516513626652694) (lf 14026940559) (lf 14026940559)) (lf 1548349) (lf 8121131109) (lf 10604019742)) (node (node (lf 981886983952621714) (lf 7969930276531855818784) (lf 981886983952621714) (lf 981886983952621714)) (lf 14027399365) (lf 3416479) (lf 12482723894)) (node (node (lf 11208532131) (lf 1153040264614051902) (lf 11208532131) (lf 11208532131)) (lf 118211661586583) (lf 3457357) (lf 17046683772))) (node (node (node (lf 1646737) (lf 7969669057857863204878) (lf 1646737) (lf 1646737)) (lf 12550824099) (lf 66527500755045) (lf 136347495727111)) (node (node (lf 12013756563) (lf 6789122479731647971354) (lf 12013756563) (lf 12013756563)) (lf 34638576148511) (lf 7986798647) (lf 12482723884)) (node (node (lf 18144022454287) (lf 6936804525309719674918) (lf 18144022454287) (lf 18144022454287)) (lf 5436465227) (lf 3260687) (lf 12482871354)) (node (lf 127005338427555) (lf 6241869851) (lf 3244383) (lf 981902374833176662))) (node (node (node (lf 9664831626) (lf 1153018271159943182) (lf 9664831626) (lf 9664831626)) (lf 93696104730989123407855654) (lf 7449927759) (lf 12482723868)) (node (node (lf 963857191877664902) (lf 8117450182627737239578) (lf 963857191877664902) (lf 963857191877664902)) (lf 13356277955) (lf 136905775325369) (lf 8322285612)) (node (node (lf 88521357615255) (lf 1153025970023153712) (lf 88521357615255) (lf 88521357615255)) (lf 114912791167120) (lf 3260711) (lf 15435874380)) (node (lf 11342766245) (lf 68725987057693) (lf 3424627) (lf 1153003977374351372)))) (node (node (node (node (lf 1597579) (lf 6936723446222775697420) (lf 1597579) (lf 1597579)) (lf 26941189316623) (lf 8523472927) (lf 1105948)) (node (node (lf 2214731791) (lf 1153006177068728342) (lf 2214731791) (lf 2214731791)) (lf 94905178124558541550665770) (lf 811091) (lf 1144034160575987740)) (node (node (lf 50031738724379) (lf 8117396142730743578656) (lf 50031738724379) (lf 50031738724379)) (lf 5973286983) (lf 1711436586065559612) (lf 98962489393204)) (node (node (lf 87046200935750735069642768) (lf 8117450201319434911804) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1098999269854691524) (lf 3506491) (lf 14630748250))) (node (node (node (lf 139271) (lf 1153029266142167052) (lf 139271) (lf 139271)) (lf 1369121227842846736) (lf 1892455) (lf 14630838362)) (node (node (lf 14027071633) (lf 7305757412386998288406) (lf 14027071633) (lf 14027071633)) (lf 33539064438813) (lf 2040053) (lf 139648580960286)) (node (node (lf 33537319477275) (lf 1153040262600785952) (lf 33537319477275) (lf 33537319477275)) (lf 15638077641) (lf 3211529) (lf 13825065014)) (node (node (lf 88253503491431971867082756) (lf 1153035867104346182) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1108004270019068054) (lf 3342673) (lf 8322285644))) (node (node (node (lf 900812294652559494) (lf 7010456380421731205134) (lf 900812294652559494) (lf 900812294652559494)) (lf 12416622771) (lf 16712016103) (lf 86867861291036)) (node (node (lf 12080840850) (lf 1153009475872096282) (lf 12080840850) (lf 12080840850)) (lf 69823216672815) (lf 17114783975) (lf 14630469676)) (node (node (lf 2214846487) (lf 1153024869840420902) (lf 2214846487) (lf 2214846487)) (lf 5436465167) (lf 3277079) (lf 12483035194)) (node (lf 1035923583082487942) (lf 120960977617050) (lf 3490145) (lf 1144031961553010774))) (node (node (node (lf 81604190059559036492267526) (lf 8117414147233648443406) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 66524279136309) (lf 7449731119) (lf 14362001436)) (node (node (lf 5972893719) (lf 8560280126788628873242) (lf 5972893719) (lf 5972893719)) (lf 97926681079912863791333380) (lf 141303956185305) (lf 11677384750)) (node (node (lf 105014166282391) (lf 1153040263674527792) (lf 105014166282391) (lf 105014166282391)) (lf 1728707) (lf 3457327) (lf 117661569302606)) (node (lf 11879653541) (lf 6510305367) (lf 3424633) (lf 6936669403027247153164))))) (node (node (node (node (node (lf 155653) (lf 6051252709085342334988) (lf 155653) (lf 155653)) (lf 15637881001) (lf 8523620439) (lf 3391869)) (node (node (lf 113811198713999) (lf 1153030365788028942) (lf 113811198713999) (lf 113811198713999)) (lf 136901614280873) (lf 1712305) (lf 1015836)) (node (node (lf 10805780631) (lf 1153011675298037792) (lf 10805780631) (lf 10805780631)) (lf 127008023060679) (lf 9445854497302812229816) (lf 113261375242286)) (node (node (lf 105014031999119) (lf 1153024871048380472) (lf 105014031999119) (lf 105014031999119)) (lf 14698569923) (lf 3408183) (lf 139651802185806))) (node (node (node (lf 106501) (lf 7969786150348663422988) (lf 106501) (lf 106501)) (lf 97318524477583) (lf 6510288977) (lf 1105974)) (node (node (lf 5435957261) (lf 7969714098252183502870) (lf 5435957261) (lf 5435957261)) (lf 105016045559987) (lf 2007251) (lf 10603642910)) (node (node (lf 120407194820755) (lf 8117414157129253093408) (lf 120407194820755) (lf 120407194820755)) (lf 5973352521) (lf 17181958390) (lf 117659824472116)) (node (node (lf 88521290481808) (lf 7969930291925018607676) (lf 88521290481808) (lf 88521290481808)) (lf 48934106488855) (lf 3227973) (lf 1015904))) (node (node (node (lf 598057) (lf 1153040261258608652) (lf 598057) (lf 598057)) (lf 1466419) (lf 128108608413863) (lf 17046757502)) (node (node (lf 1237139) (lf 7969849206241004863510) (lf 1237139) (lf 1237139)) (lf 68723570810909) (lf 8121147495) (lf 9371909846634584522782)) (node (node (lf 33537319477261) (lf 1153018272636338212) (lf 33537319477261) (lf 33537319477261)) (lf 51132727140421) (lf 3178765) (lf 15435874358)) (node (node (lf 98967322140834) (lf 1153042465382170712) (lf 98967322140834) (lf 98967322140834)) (lf 12691792317210438467608) (lf 3342681) (lf 9371909873022863589454))) (node (node (node (lf 10403029131) (lf 7969714093854136991758) (lf 10403029131) (lf 10403029131)) (lf 12416622757) (lf 1117020816129196200) (lf 98959670804508)) (node (node (lf 84023517546404981246148614) (lf 1153018271965249562) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 140200551768223) (lf 66527500640313) (lf 1015852)) (node (node (lf 34636696870935) (lf 1153022671488221232) (lf 34636696870935) (lf 34636696870935)) (lf 114363102445710) (lf 3178785) (lf 139650460008506)) (node (lf 3825541159) (lf 68725987057755) (lf 3309929) (lf 139646433460320)))) (node (node (node (node (lf 286731) (lf 7010483400919983849484) (lf 286731) (lf 286731)) (lf 33538393350181) (lf 6107619407) (lf 3506557)) (node (node (lf 6420178585566483398790) (lf 1153049057485979662) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 136351858458776) (lf 17248690353) (lf 139646433067036)) (node (node (lf 1515673) (lf 7231916398394055458848) (lf 1515673) (lf 1515673)) (lf 7896134315035445444742) (lf 1024123) (lf 126455514972206)) (node (node (lf 855771900802154638) (lf 1153042463234687032) (lf 855771900802154638) (lf 855771900802154638)) (lf 14832836805) (lf 3227961) (lf 126458199326806))) (node (node (node (lf 188423) (lf 1153022669072302092) (lf 188423) (lf 188423)) (lf 96768768655502) (lf 53332555800609) (lf 12482723845)) (node (node (lf 9731956877) (lf 7674593214670058078230) (lf 9731956877) (lf 9731956877)) (lf 104466222637210) (lf 1728691) (lf 117658348077086)) (node (node (lf 120409073868947) (lf 1153029267484344352) (lf 120409073868947) (lf 120409073868947)) (lf 14027399367) (lf 17114775742) (lf 12080611380)) (node (node (lf 10805772432) (lf 1153040264479834172) (lf 10805772432) (lf 10805772432)) (lf 135804250415303) (lf 3227975) (lf 15436054630))) (node (node (node (lf 1646727) (lf 5903633721598635327502) (lf 1646727) (lf 1646727)) (lf 12550840499) (lf 127558852591782) (lf 1117005966346223694)) (node (node (lf 10403111059) (lf 1153035863883120662) (lf 10403111059) (lf 10403111059)) (lf 1548468) (lf 8523800663) (lf 11677319212)) (node (node (lf 85837127663781805736280076) (lf 1153042461892509732) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12249052440094493458500) (lf 3162383) (lf 963883575726948406)) (node (lf 88858040197222780681601030) (lf 16711885015) (lf 3539291) (lf 113258019946574))) (node (node (node (lf 80999653353768227677749252) (lf 6936723447322287325198) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 34638441930775) (lf 614443) (lf 126450682740764)) (node (node (lf 711652314142883974) (lf 8117414153830718210074) (lf 711652314142883974) (lf 711652314142883974)) (lf 139650795946142) (lf 141303956299993) (lf 1144031961552699436)) (node (node (lf 2080563215) (lf 1153024870511509552) (lf 2080563215) (lf 2080563215)) (lf 101553310987325458780586000) (lf 3195173) (lf 14362001484)) (node (lf 7046766629) (lf 68725718605853) (lf 3539307) (lf 6124994649384040972300)))) (node (node (node (node (lf 1138823) (lf 7969732107153134878732) (lf 1138823) (lf 1138823)) (lf 11068316686594672508940) (lf 8523571231) (lf 3408255)) (node (node (lf 7600842271574514024582) (lf 6936669408524805292054) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1531963) (lf 958515) (lf 117654187327516)) (node (node (lf 14564139161) (lf 1153018272367902752) (lf 14564139161) (lf 14564139161)) (lf 1646665) (lf 1711436586065756252) (lf 981880382721572910)) (node (node (lf 53328528777241) (lf 8117423179721670639676) (lf 53328528777241) (lf 53328528777241)) (lf 1810629) (lf 3391803) (lf 14630518874))) (node (node (node (lf 1237127) (lf 8117414146134136815628) (lf 1237127) (lf 1237127)) (lf 26941189365801) (lf 827491) (lf 102263641866298)) (node (node (lf 10805715085) (lf 7674674279463350894614) (lf 10805715085) (lf 10805715085)) (lf 33539064504365) (lf 8121131061) (lf 126454441230366)) (node (node (lf 981886983952621706) (lf 8117504229121800667168) (lf 981886983952621706) (lf 981886983952621706)) (lf 14564270277) (lf 3514795) (lf 981886979388424246)) (node (node (lf 12013854883) (lf 1153042463637340222) (lf 12013854883) (lf 12013854883)) (lf 135804116066455) (lf 3490125) (lf 117654187327564))) (node (node (node (lf 1384601) (lf 8117243010447808053262) (lf 1384601) (lf 1384601)) (lf 837768498751226002) (lf 66527500755017) (lf 1117019159478976519)) (node (node (lf 14161240211) (lf 6936696432321592819738) (lf 14161240211) (lf 14161240211)) (lf 69823216705591) (lf 17114800375) (lf 622636)) (node (node (lf 34636831121435) (lf 7674674288259443916838) (lf 34636831121435) (lf 34636831121435)) (lf 5436465223) (lf 3326223) (lf 113262180548666)) (node (lf 783718705347707014) (lf 104576584816600607743361050) (lf 3277151) (lf 9371927891819419615318))) (node (node (node (lf 1155210) (lf 6936804512115580141582) (lf 1155210) (lf 1155210)) (lf 93696104703966975552176150) (lf 7449927727) (lf 981886979388424220)) (node (node (lf 963857191810515078) (lf 8117459189826991996954) (lf 963857191810515078) (lf 963857191810515078)) (lf 14161600707) (lf 141303956283577) (lf 139646433230892)) (node (node (lf 88521357615247) (lf 1153029268558086192) (lf 88521357615247) (lf 88521357615247)) (lf 6107619411) (lf 3309863) (lf 16643981388)) (node (lf 11879653543) (lf 68725718491165) (lf 3252619) (lf 5903651734897633214476)))) (node (node (node (node (lf 1335443) (lf 7010510422517748121612) (lf 1335443) (lf 1335443)) (lf 61026184060967) (lf 12913153246644708950046) (lf 10604306462)) (node (node (lf 3288473615) (lf 6125039690877872898070) (lf 3288473615) (lf 3288473615)) (lf 94905178124558541550665754) (lf 811059) (lf 139646433230876)) (node (node (lf 85232590831888008332066826) (lf 1153022670414479392) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 7047028807) (lf 14020088513050675216444) (lf 102266661453876)) (node (node (lf 10625756950164884652056) (lf 1153029269363392572) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1761367) (lf 3522875) (lf 139652607492186))) (node (node (node (lf 204807) (lf 8117459182130410602508) (lf 204807) (lf 204807)) (lf 1369121227708629008) (lf 57731273252903) (lf 1106016)) (node (node (lf 14027202705) (lf 7969840199041750106134) (lf 14027202705) (lf 14027202705)) (lf 68723570860077) (lf 16712114357) (lf 7896134291938117009438)) (node (node (lf 51129505521691) (lf 8560280130087163756576) (lf 51129505521691) (lf 51129505521691)) (lf 15638143177) (lf 3227913) (lf 14362001462)) (node (node (lf 88255274378863047984037892) (lf 1153042464174211142) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1108004270018969750) (lf 3178841) (lf 139646433230924))) (node (node (node (lf 1006739467) (lf 6936696425724523053070) (lf 1006739467) (lf 1006739467)) (lf 12685058227) (lf 136904835915977) (lf 3624239132)) (node (node (lf 1237015) (lf 8117306067439661121562) (lf 1237015) (lf 1237015)) (lf 69823216672799) (lf 17114783959) (lf 786476)) (node (node (lf 34636831121423) (lf 7674701309857208188966) (lf 34636831121423) (lf 34636831121423)) (lf 5302181903) (lf 3293463) (lf 12483067962)) (node (lf 1035923583015338118) (lf 14765744282) (lf 3514795) (lf 119855089713242))) (node (node (node (lf 81605370651179753903570950) (lf 1153024868229808142) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 66524279136281) (lf 2105577) (lf 14630469660)) (node (node (lf 3825475609) (lf 1153042461221421082) (lf 3825475609) (lf 3825475609)) (lf 13423386818) (lf 141303956185273) (lf 963865983540707374)) (node (node (lf 105014166282383) (lf 1153042462697816112) (lf 105014166282383) (lf 105014166282383)) (lf 1728659) (lf 3178801) (lf 119860592590926)) (node (lf 12416524453) (lf 6510305359) (lf 3449251) (lf 7010456379322219577356))))) (node (node (node (node (node (lf 548869) (lf 6493974566855176880140) (lf 548869) (lf 548869)) (lf 3154485291) (lf 6510272543) (lf 3416479)) (node (node (lf 113810124955787) (lf 1153035863346249742) (lf 113810124955787) (lf 113810124955787)) (lf 136901614280857) (lf 17248886993) (lf 17046683676)) (node (node (lf 12416393367) (lf 7010510433512864399392) (lf 12416393367) (lf 12416393367)) (lf 118211393151171) (lf 9187586568371679461560) (lf 117659421818926)) (node (node (lf 720663361889681550) (lf 7674701319752812838968) (lf 720663361889681550) (lf 720663361889681550)) (lf 1777875) (lf 3424567) (lf 119861129461846))) (node (node (node (lf 303109) (lf 8117360102938608271372) (lf 303109) (lf 303109)) (lf 105015240155279) (lf 6510288929) (lf 113258757996598)) (node (node (lf 3288604689) (lf 8117288050842128351254) (lf 3288604689) (lf 3288604689)) (lf 105016045559963) (lf 2007219) (lf 102265185058846)) (node (node (lf 102815008776331) (lf 1153024869437767712) (lf 102815008776331) (lf 102815008776331)) (lf 7047094345) (lf 140754603131070) (lf 119858847760436)) (node (node (lf 10805821592) (lf 8117504244514963456060) (lf 10805821592) (lf 10805821592)) (lf 5839052823) (lf 3342661) (lf 17046683744))) (node (node (node (lf 79791760605869320014184452) (lf 8560280119092047478796) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 3691421747) (lf 135805189808295) (lf 963883579015348302)) (node (node (lf 1269907) (lf 8117423158830949711894) (lf 1269907) (lf 1269907)) (lf 68723570745373) (lf 8121147479) (lf 981871586628550686)) (node (node (lf 51129505521677) (lf 7010609514903689986084) (lf 51129505521677) (lf 51129505521677)) (lf 44535388872717) (lf 3195149) (lf 16643981366)) (node (node (lf 12080971941) (lf 1153049062720471132) (lf 12080971941) (lf 12080971941)) (lf 103972048137830297584074776) (lf 3359067) (lf 981897974907617358))) (node (node (node (lf 10403045515) (lf 8117288046444081840142) (lf 10403045515) (lf 10403045515)) (lf 12685058213) (lf 909355) (lf 12080021532)) (node (node (lf 84023517546408279848181766) (lf 8117396139432208695322) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 105015844126878) (lf 13872496543863466164312) (lf 17046683692)) (node (node (lf 2080595991) (lf 7010609521500759752752) (lf 2080595991) (lf 2080595991)) (lf 13893157006) (lf 3211553) (lf 7896134307331279798330)) (node (lf 7046766631) (lf 53332555816989) (lf 3359083) (lf 140749300326448)))) (node (node (node (node (lf 548875) (lf 7674566187574735667212) (lf 548875) (lf 548875)) (lf 26941055082509) (lf 8523571287) (lf 3539325)) (node (node (lf 7600770206283894702214) (lf 5903651740395191353366) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1116994424494424216) (lf 140753059315888) (lf 113256140750876)) (node (node (lf 1777817) (lf 7969786161343779700768) (lf 1777817) (lf 1777817)) (lf 8486430125394151096454) (lf 1040507) (lf 136351119769646)) (node (node (lf 855771350710796430) (lf 7231979464182001549372) (lf 855771350710796430) (lf 855771350710796430)) (lf 1810649) (lf 3277113) (lf 136353804124246))) (node (node (node (lf 319495) (lf 7010609501709550452748) (lf 319495) (lf 319495)) (lf 104465417232526) (lf 53332555735073) (lf 12482723847)) (node (node (lf 10805715087) (lf 1153012774138593302) (lf 10805715087) (lf 10805715087)) (lf 103366643826842) (lf 135256306499762) (lf 119857371365406)) (node (node (lf 837756402512576650) (lf 7674737335355692335136) (lf 837756402512576650) (lf 837756402512576650)) (lf 14564270279) (lf 17249067257) (lf 139650057355316)) (node (node (lf 1335331) (lf 1153042463503122492) (lf 1335331) (lf 1335331)) (lf 119311441649815) (lf 3260743) (lf 16644014200))) (node (node (node (lf 1253521) (lf 6936651389728249266190) (lf 1253521) (lf 1253521)) (lf 12148170915) (lf 135255433986214) (lf 136347495694343)) (node (node (lf 12013723795) (lf 1153042460952985622) (lf 12013723795) (lf 12013723795)) (lf 1564735) (lf 8523800631) (lf 12080021548)) (node (node (lf 1302559) (lf 6936768496512700645414) (lf 1302559) (lf 1302559)) (lf 12249052440094493458444) (lf 3211535) (lf 119853210615862)) (node (lf 88859811084653856798556166) (lf 16711884953) (lf 3342685) (lf 1144027563506270286))) (node (node (node (lf 81000833945388945089052676) (lf 1153012773601722382) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 31339772698647) (lf 13355992208999971373098) (lf 8321941532)) (node (node (lf 7895918115861830975622) (lf 1153024869035114522) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1597507) (lf 141303956299961) (lf 119853210615852)) (node (node (lf 4228112407) (lf 7674701315354766327856) (lf 4228112407) (lf 4228112407)) (lf 14027448521) (lf 3162407) (lf 14630469708)) (node (lf 3825606697) (lf 68725987057741) (lf 3285391) (lf 7010438364923710062604)))) (node (node (node (node (lf 1204363) (lf 8117306059743079727116) (lf 1204363) (lf 1204363)) (lf 1433647) (lf 8523538511) (lf 3441023)) (node (node (lf 1187857) (lf 7010456384819777716246) (lf 1187857) (lf 1187857)) (lf 34638710399003) (lf 974947) (lf 1144031961552699420)) (node (node (lf 1269787) (lf 6936804522011184791584) (lf 1269787) (lf 1269787)) (lf 4899528773) (lf 1711436586065756220) (lf 95665833902126)) (node (node (lf 53328528777233) (lf 8560145037491505184828) (lf 53328528777233) (lf 53328528777233)) (lf 2007261) (lf 3440955) (lf 126458467762266))) (node (node (node (lf 1368199) (lf 1153024868095590412) (lf 1368199) (lf 1368199)) (lf 26941189365777) (lf 843875) (lf 1116994970222804999)) (node (node (lf 14026940557) (lf 7969822184643240591382) (lf 14026940557) (lf 14026940557)) (lf 33539064504349) (lf 8389566565) (lf 136350046027806)) (node (node (lf 981886983751221386) (lf 1153035864554209312) (lf 981886983751221386) (lf 981886983751221386)) (lf 15638012101) (lf 3383707) (lf 102261024309302)) (node (node (lf 97867676287139) (lf 1153035866970128452) (lf 97867676287139) (lf 97867676287139)) (lf 1108004270019068102) (lf 3178833) (lf 119853210615884))) (node (node (node (lf 1646745) (lf 1153003977508569102) (lf 1646745) (lf 1646745)) (lf 1482805) (lf 66527500754985) (lf 1144050653250650119)) (node (node (lf 1482899) (lf 7010483408616565243930) (lf 1482899) (lf 1482899)) (lf 69823216705583) (lf 16712130791) (lf 13825065004)) (node (node (lf 2214846491) (lf 7010609516003201613862) (lf 2214846491) (lf 2214846491)) (lf 44535523106831) (lf 3162391) (lf 117660227125306)) (node (lf 8486285992611741450374) (lf 121510733439131) (lf 3318163) (lf 117656066457686))) (node (node (node (lf 1179789) (lf 1153022669206519822) (lf 1179789) (lf 1179789)) (lf 93696104730988573316399126) (lf 8523735119) (lf 622620)) (node (node (lf 2214797335) (lf 8117504225823265783834) (lf 2214797335) (lf 2214797335)) (lf 115462010077379) (lf 136905641238713) (lf 98967723868206)) (node (node (lf 105014166282395) (lf 1153030368069730352) (lf 105014166282395) (lf 105014166282395)) (lf 1761491) (lf 3375405) (lf 1015884)) (node (lf 12416524455) (lf 105181121531399715726917660) (lf 3375481) (lf 6493947545257412608012)))) (node (node (node (node (lf 1597587) (lf 8117315066942334484492) (lf 1597587) (lf 1597587)) (lf 34637904994319) (lf 6510321753) (lf 927828393717252126)) (node (node (lf 5435957263) (lf 6789122477532624715798) (lf 5435957263) (lf 5435957263)) (lf 94905178124558541550600218) (lf 679987) (lf 139646433460252)) (node (node (lf 85232590957989897477251090) (lf 7010609512704666730528) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (lf 5436416069) (lf 2089087) (lf 837768493180338228)) (node (node (lf 10625756950164884652048) (lf 7969885255928744820796) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 48934106587207) (lf 3350935) (lf 819296))) (node (node (node (lf 598023) (lf 8117504218126684389388) (lf 598023) (lf 598023)) (lf 11879702697) (lf 108203214782563847118798918) (lf 16643981319)) (node (node (lf 7674638256168252850316) (lf 8117414151631694954518) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 68723570860061) (lf 2007221) (lf 927828391100006430)) (node (node (lf 33537051025421) (lf 1153042461624074272) (lf 33537051025421) (lf 33537051025421)) (lf 5302231115) (lf 3260681) (lf 14630469686)) (node (node (lf 99517145063587) (lf 8117540284307098763344) (lf 99517145063587) (lf 99517145063587)) (lf 1108003719927611542) (lf 3227993) (lf 8043744299713359953998))) (node (node (node (lf 1812045835) (lf 7010483402019495477262) (lf 1812045835) (lf 1812045835)) (lf 12148170917) (lf 136904835915945) (lf 360476)) (node (node (lf 47832447049751) (lf 7010510430214329516058) (lf 47832447049751) (lf 47832447049751)) (lf 105015911243935) (lf 16577781975) (lf 819244)) (node (node (lf 2214846479) (lf 7969849215037097885734) (lf 2214846479) (lf 2214846479)) (lf 114912858267791) (lf 3326231) (lf 126456320278586)) (node (lf 1384489) (lf 14698561690) (lf 3359079) (lf 1144034160576036954))) (node (node (node (lf 81605370723245044590043142) (lf 7674701296663068655630) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (lf 11511025036863824265240) (lf 1908945) (lf 786460)) (node (node (lf 5972959257) (lf 6493992592248802672672) (lf 5972959257) (lf 5972959257)) (lf 1630279) (lf 141303956054201) (lf 95663954509870)) (node (node (lf 87421577519247) (lf 1153049059767681072) (lf 87421577519247) (lf 87421577519247)) (lf 14698602707) (lf 3260721) (lf 13825212494)) (node (lf 15637749925) (lf 8523620443) (lf 3187075) (lf 8117261023746805940236))))) (node (node (node (node (node (lf 90119) (lf 6789122472035066576908) (lf 90119) (lf 90119)) (lf 3959791659) (lf 8523620431) (lf 3441021)) (node (node (lf 113811198697611) (lf 1153040261392826382) (lf 113811198697611) (lf 113811198697611)) (lf 101716906541208) (lf 17248886961) (lf 119852807847964)) (node (node (lf 14563877015) (lf 1153012774809681952) (lf 14563877015) (lf 14563877015)) (lf 127007486173379) (lf 9445854497302006923448) (lf 119858445107246)) (node (node (lf 855771900802187414) (lf 7969849224932702535736) (lf 855771900802187414) (lf 855771900802187414)) (lf 1810643) (lf 3178809) (lf 14362083414))) (node (node (node (lf 565253) (lf 1153018271025725452) (lf 565253) (lf 565253)) (lf 105015105872015) (lf 6510223393) (lf 9060483126)) (node (node (lf 5436088337) (lf 1153009475603660822) (lf 5436088337) (lf 5436088337)) (lf 105015911276699) (lf 2023635) (lf 10603823134)) (node (node (lf 120407194820747) (lf 8117423164328507850784) (lf 120407194820747) (lf 120407194820747)) (lf 7047159881) (lf 140754603131070) (lf 12080382004)) (node (node (lf 10805821584) (lf 1153035866433257532) (lf 10805821584) (lf 10805821584)) (lf 119311441748167) (lf 3162439) (lf 1015908))) (node (node (node (lf 1187975) (lf 1153042460281896972) (lf 1187975) (lf 1187975)) (lf 3959857203) (lf 135255501365446) (lf 113258758144078)) (node (node (lf 1466515) (lf 1153025968278323222) (lf 1466515) (lf 1466515)) (lf 12685099188) (lf 8121147447) (lf 9371927861033094037534)) (node (node (lf 51131384602653) (lf 7969840206738331500580) (lf 51131384602653) (lf 51131384602653)) (lf 51132727140365) (lf 3244301) (lf 1015862)) (node (lf 1368103) (lf 12691900407449987383320) (lf 3440987) (lf 981897976786665550))) (node (node (node (lf 84671925944459) (lf 1153009475066789902) (lf 84671925944459) (lf 84671925944459)) (lf 9002857885867424759972) (lf 811083) (lf 102258474139676)) (node (node (lf 118208171548823) (lf 7010609509406131847194) (lf 118208171548823) (lf 118208171548823)) (lf 139650796044462) (lf 13872496543863466164280) (lf 981902372551442476)) (node (node (lf 2080595983) (lf 7969840213335401267248) (lf 2080595983) (lf 2080595983)) (lf 1712209) (lf 3244321) (lf 981886981670387770)) (node (lf 3288670245) (lf 68725718605901) (lf 3457387) (lf 140749300523056)))) (node (node (node (node (lf 286739) (lf 8117288045344570212364) (lf 286739) (lf 286739)) (lf 33538393350157) (lf 6107619359) (lf 3359103)) (node (node (lf 7600842263877932630150) (lf 6125012669280108625942) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 136351858360472) (lf 974965) (lf 1035941170838618140)) (node (node (lf 12416458905) (lf 8117360113933724549152) (lf 12416458905) (lf 12416458905)) (lf 8486466154191170060422) (lf 1007707) (lf 11677958190)) (node (node (lf 1318945) (lf 7674701321951836094524) (lf 1318945) (lf 1318945)) (lf 1777861) (lf 3309881) (lf 14362312790))) (node (node (node (lf 581639) (lf 7674692288364302270476) (lf 581639) (lf 581639)) (lf 855780697969049742) (lf 53332287299617) (lf 12483354682)) (node (node (lf 11879456911) (lf 1153018271696814102) (lf 11879456911) (lf 11879456911)) (lf 104466155454618) (lf 8389599349) (lf 10603986974)) (node (node (lf 981871590588432522) (lf 8117459193125526880288) (lf 981871590588432522) (lf 981871590588432522)) (lf 15638012103) (lf 17249059064) (lf 981883683135504436)) (node (node (lf 2617548835) (lf 1153049060572987452) (lf 2617548835) (lf 2617548835)) (lf 135804250415255) (lf 3342663) (lf 139654620758136))) (node (node (node (lf 1384593) (lf 7010438366023221690382) (lf 1384593) (lf 1384593)) (lf 12148170899) (lf 1908841) (lf 9060712544)) (node (node (lf 14161207443) (lf 6493974574551758274586) (lf 14161207443) (lf 14161207443)) (lf 34638576148527) (lf 7986798679) (lf 442412)) (node (node (lf 18144022454295) (lf 1153018272770555942) (lf 18144022454295) (lf 18144022454295)) (lf 1695823) (lf 3244303) (lf 8322285622)) (node (lf 96218610196643) (lf 1117012018962432152) (lf 3162463) (lf 981902372954128470))) (node (node (node (lf 9664831626) (lf 6936768483318561112078) (lf 9664831626) (lf 9664831626)) (lf 34638307581975) (lf 8523735143) (lf 139646432886812)) (node (node (lf 963853893275631750) (lf 8117423161029972967450) (lf 963853893275631750) (lf 963853893275631750)) (lf 4765294659) (lf 136905775456441) (lf 1144034160575987756)) (node (node (lf 4228112399) (lf 7969849220534656024624) (lf 4228112399) (lf 4228112399)) (lf 14027448465) (lf 3227943) (lf 786508)) (node (lf 7046897705) (lf 53332555702301) (lf 3482023) (lf 8117243009348296425484)))) (node (node (node (node (lf 1335435) (lf 1153011673955860492) (lf 1335435) (lf 1335435)) (lf 34637904994343) (lf 8523538463) (lf 3539327)) (node (node (lf 1140973581) (lf 8117261029244364079126) (lf 1140973581) (lf 1140973581)) (lf 34638576050203) (lf 974899) (lf 119853210615836)) (node (node (lf 32437673631771) (lf 7969822190140798730272) (lf 32437673631771) (lf 32437673631771)) (lf 5436416071) (lf 14020088513050675216444) (lf 12080037940)) (node (node (lf 10625473221738958618640) (lf 1153025970828460092) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 2007237) (lf 3473723) (lf 136354072559706))) (node (node (node (lf 1630343) (lf 8117423153333391573004) (lf 1630343) (lf 1630343)) (lf 11215841098488869093392) (lf 57731139018789) (lf 14362402902)) (node (node (lf 11879587985) (lf 7010609507207108591638) (lf 11879587985) (lf 11879587985)) (lf 68723570860085) (lf 8389566517) (lf 10604216350)) (node (node (lf 18143888236557) (lf 8117540257918819696672) (lf 18143888236557) (lf 18143888236557)) (lf 14564335817) (lf 3178761) (lf 622646)) (node (node (lf 55528894341157) (lf 1153042464039993412) (lf 55528894341157) (lf 55528894341157)) (lf 972895731106496662) (lf 3244369) (lf 119855089664076))) (node (node (node (lf 1646761) (lf 5903651735997144842254) (lf 1646761) (lf 1646761)) (lf 93091568025198314593337380) (lf 13282196222757233557544) (lf 10603446300)) (node (node (lf 1482905) (lf 8117288053041151606810) (lf 1482905) (lf 1482905)) (lf 69823216705567) (lf 16712130775) (lf 14362001452)) (node (node (lf 34636831121431) (lf 8117414160427787976742) (lf 34636831121431) (lf 34636831121431)) (lf 7449747535) (lf 3227927) (lf 119859250413626)) (node (lf 1035920284480454790) (lf 14765744338) (lf 3342687) (lf 1144031961552781398))) (node (node (node (lf 1171471) (lf 7010609502809062080526) (lf 1171471) (lf 1171471)) (lf 1515577) (lf 8523735087) (lf 13825064988)) (node (node (lf 3825410071) (lf 8117540254620284813338) (lf 3825410071) (lf 3825410071)) (lf 11953832472922519257092) (lf 136905641107641) (lf 810743596881182766)) (node (node (lf 88521357582479) (lf 1153035865627951152) (lf 88521357582479) (lf 88521357582479)) (lf 1794259) (lf 3457325) (lf 17046683724)) (node (lf 15637749927) (lf 1810650) (lf 3408249) (lf 6789095450437302304780)))) (node (node (node (node (lf 1597603) (lf 1153012773467504652) (lf 1597603) (lf 1597603)) (lf 34637770711055) (lf 6510321745) (lf 95666571755566)) (node (node (lf 2214731789) (lf 6936696430122569564182) (lf 2214731789) (lf 2214731789)) (lf 94905178115550791936065562) (lf 111830139851395718072385586) (lf 10603560990)) (node (node (lf 85232590957989897477251082) (lf 7674692299359418548256) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 5973286981) (lf 14093884496544902529086) (lf 12080218164)) (node (node (lf 10625756950164884619280) (lf 8117459208518689669180) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 5973401671) (lf 3547567) (lf 15435874400))) (node (node (node (lf 204817) (lf 1153035863212032012) (lf 204817) (lf 204817)) (lf 11879702673) (lf 108203214782563847118798886) (lf 16644104312)) (node (node (lf 1204243) (lf 1153024868766679062) (lf 1204243) (lf 1204243)) (lf 33538661785629) (lf 2023543) (lf 8043744273325080887326)) (node (node (lf 51129237069837) (lf 1153049058693939232) (lf 51129237069837) (lf 51129237069837)) (lf 6107537483) (lf 3293449) (lf 786486)) (node (node (lf 98967322140834) (lf 1153040265822011472) (lf 98967322140834) (lf 98967322140834)) (lf 1777753) (lf 3277145) (lf 963883576398102606))) (node (node (node (lf 1812062219) (lf 7305631307199385174030) (lf 1812062219) (lf 1812062219)) (lf 103916265447589) (lf 16712016073) (lf 8321859612)) (node (node (lf 84022336846697872777953286) (lf 8117315074638915878938) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 140200551866543) (lf 1144050661371723990) (lf 15435874348)) (node (node (lf 4228128799) (lf 1153035864956862502) (lf 4228128799) (lf 4228128799)) (lf 13960339654) (lf 3162395) (lf 136351925076026)) (node (lf 2751782949) (lf 1810525) (lf 3424615) (lf 1144034160576266330))) (node (node (node (lf 96217938927759) (lf 7969849201842958352398) (lf 96217938927759) (lf 96217938927759)) (lf 11511308765289750265880) (lf 2105553) (lf 15435874332)) (node (node (lf 5973155865) (lf 6936714450018637217824) (lf 5973155865) (lf 5973155865)) (lf 98530627489893313900199942) (lf 9445854497302812360920) (lf 102266258800686)) (node (node (lf 105014032031895) (lf 7010609525898806263864) (lf 105014032031895) (lf 105014032031895)) (lf 14430134467) (lf 3309873) (lf 136353267253326)) (node (lf 12416589993) (lf 6510305311) (lf 3219847) (lf 8559982881516640485388))))))
set_option maxRecDepth 524288 in
private def p16522 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2a8e161865c95430b1428c4a9f80c604ba54ec0ab00e92a6e0f58a24953312bc28b40ed819603b254bc4bd09592a5626e8309088d2a4e15b85ea9523130c24f4a8f85be14aa545c4b715152a3608080ea95170b0428b4a89858612dc28b4a27944e065a543c4af13b12a16124829a950707d40ec4117822e0a6a540c4db0a5529fe08180ea94fb092c2564a7b89b2148a53cca070a2929de178830a94eb1364196833b088d29ce1ba839894e307dc0e945f593ee096406c45db89ca176c2fa4a6f80ca022a536c5310bed146e19e851a94d7032c08280ea94d312c422884e694cf07fc1434a5f8aaa14da50cc065011927761bb83d6834f06440d349d987da144a4e7c20913930af428b8a290539184605880908bff02e40d1451b8a16082415e851a8bfb032c07545fb8a7e15fc11d45f987da28622f9c3c109c917be05780908a1311442724013802614222cfc33f0b3d17b621a8a5e8bd714444e745e7804a2762150c2cf0541178e03189dc853b144414e443d886a10f20ddc025037506e601281b885f3009c17c42f7804e0bda035c02300d501b6011806c81c700ac07140e180560382072c02b01c9037e01580de80f300a403c407b805201ea03ec02900f9073601681cc839700b40e545dd8a22272217fc02f05fd0c060178300887f10d421f45db8c2217722b8c5ed0ae115f62f6857c8aa317b42a845ad8bda16b22d1c5f30b4515be2f9856e8aaf17cc2ab45ab8be616aa2b0c5db0ac1175e2f785e68bab17ec2fc45818bf616022cec59d0bad17362ce85cc8b4b16742d245c38b3a170a2dcc59d0b7116be2ce85ae8b9f17542f1457f8baa15fa2b9c5d50ae516862ff85a08adb17f42e745418bfa15b2236c5eb08d901162a080448a7f14fc02245398a72011229bc53700890a6628882988537144414d429f8a220a7a289c50b0a25146628585189397142c4e543d38a1e0f4a51cc033147127f601b89fc86f700cc1bd4a6583e227c24efc10b13bd074e01a81d283ab00d40ea41d7806a075a0edc03503b50c3e01b830e861b00dc186430b806e0c2a188c0370621076601a81d8811f00c404740938062024a076c03301d903be01980ee81e700cc07940f1806603c2048c0310121022e018808a811b00c404640eb806603aa3b3c50b0ecd205e107820b102d298e4be897909c6258a530c37f0702008252fc46f087d1d9e28785110ecd297601b83b694b7238c09b882694b3135c25c86158796140a284c0190c29141e28384a10a11295e08881aa94ab12e41bb84ac9443142c5104591886a11cc26881c9087d125e28584968a6b14d42c84a53896a145628585148a4b134c29245778bde15da28bc50b0a2d273e10489ce9403116426a8448892f1454500849694a3265421b898c944328842c843a7874e12b2527c253095929362888209059e0a62525c3cb076914ee2f9853b008929260828058948f067c51a83c4948b16ec2aac5fd0aa9290e52186d1056e1b32521c2bb05821c6a520c6cb05761bfa519ca330aad1f363e683f907f60ff43e147cd94821f3420587d69483103420887be947f1f1420a87ce8f931f4c20087c88f7b100c20387bc947b1e9451dc793081a1e1a51cc10701d527e63ed840d0fa915164fc85448c2b0c3c1b245f18c2a16162fd8584893f17ec2f8849e8b7b17cc2de4a378ac6152e2fe854a946b16f4519c5f30acd28c62ff8544945f0ff43d145838b26160a516c0b9035514f6022853d0b7d28ae2de85f30b6d2816058805882670f2c1dc41318266005409849d983ce06e2307c52b094e0f5a179c2f305e20e622f0c0bb00b1167e288811907d227622cdc59f0b35147e2f785e08a1b14441698a04892f183c2c8850d0a3e125c14c4a2993aa18021a6c3ef00d20d322afc5fd0abd289e2b48a258a7a01122c5c5f30b1517062e0858f8baa163a511c44308c514d629a85748bcf179c236460389b6148a298c5310c05288629a86010a29287e16f852b09520aba2ecc08906c1171630885c48a6714cc2ec437b819603ca1bcc37906f6008250ec2e10a550eee094828a876f0eec25383b6943711dc28684cd05b2147a50cc50d0a26281c50bc50d099211bc28f4441886a110250ac30909ba11322f2c5350bca11b228dc51b142711b430086110bc9284600e812e941f177c30a45b18bde16c2506c50d0a3d282e0448a0985ba08b2503ca010c1d177e2fd85de940b092414c42a1841209241504a038b8a280630886008af317bc2bc49ff93ee036229ec5ed0a7927f6178830c838707c40d881c293f702dc0d549f98bfe159208fc37d07b1047608f8009023927de06480c7095927d612582a893e7042c02c49f1836207024f1c03513c527be01a81f500b127b606280d893d707b413e49e9818a279e08580d893cb0144027804713c7075c00f830e93c3136425649df818a098c06c49dd854a04b22b5c5ff0ad5001e0f880350362075a000c00d000e00044edc04505fe14dc2d3c5fd0b4d276614f849d07a517a619c80588b6716cc23685330bd1275e0918127004127563088590869b0da419e834c93a7155c2f9854e93a30df41eb46058c26164e3028592939f091c14c49cd84f213a22dac54b0bfa16d2145c37d07b90a2614580530511272e25785149393092414f49c78c22183a0d3c069029506960d2804d034d) (q (ReplayFast.packedGroup 6 0xac02240e38632038a0adc15b1679222e0f4888a800b00bc00241a787de069a572c4cd15c9220607a888095af027456b4a8d81862a325aac24916b52d4e0838b52955f02745574aff813a2bfa2a6c0970a992d4608485fe8d130f8c3444aa385822a8a534c4c314d119360838b548bdb0cbc5a84335866a0bea264c4c90bd90a8628882a08af7026c11c864d0af500e60148038811f02ac0474b5d89b214aa53bc32914ed27f619489fc95cb0b4c572850c96b7081c16982989563136457d424f849e2ac25acc59b0c1a145a5a0c4d316812d5e4ea829896ab0ebc0774b53875203ba1cbc0b500e90e261c48397095907960be8a1881c700bc1d18045808a0014001855901c506ee0f28437035e06ea5a8c44306192d3e07f853a969b16d41b54b4b816a2ab25a2cb0907a22d122bec57d0ad12d2626b83bc968f02e452b4b4588421a5a2f4c2010bd12ac61268020836306c45584b4381620dc22c1c24904ea160c14c4b418a5a148a1a5c33d06952cfe08481a0967b02645814b3b873212f44f64b398a96155403d800901bd2b160288ac4966f02cc5564b0d863a0bbc1a98b0c81a72bbc06c40d181a60342222c05308892c761778b1c966b107c1e8841a966706bc0e54b31804e0c7451245458a8a01b2597c32d00b12abe02f8aae95af0d1c56b44f789e213dc4fb4b2d86560d741854b2b944a15a40cc406f816a01ba594c54f00f52c9e12a827c964b04442d44b239466067a590c05d00d92c7e1a185a0963b0c5c17f4b1b8406016258cc111015a06a213fc0f703de037c13f8b178b1e156a58ac1f5050d03b60b880ec9627016c04b807a8a4b14b42924b11865a0c2a587c0cb01dd2c361d282fe9617030c0774a9b93a62a6a584c37707b12c1e19b83ce956b00bc55a45a5802200241a485a500d92c161a4806c8b8309844f443c7878e17041404aff86b2057403d4abf843e01e2557c35500f52a6e0b085ce948b060453745a9816601622d0c31505de0bfc17b85a10b5128d60cc8a35078528fe01689e38a7e222e2c7827c910f009407c802b064e2a6a440c1e904d609f2002c5ad144a001417f45e9817617a2434c027063e28920dcc75905a61cfa007c00f03711efe02a8abe816f02dc29e46bd85c614aa32ac109016606aa030c0b100c201ba047c061011d194e0708651948a0f0a01dc101007519362a580788a8b15140cc464984f219a2148c2790e7d044e08982908bf702942fd463d81020d82198c33105f5105620a86bc8c6b10643df46298a3a1f3451f45f184060a1a29ec1090355111602781aa86070cbc3284039805600e442a428d8a7a0f0a01cc039005a21b40178883060611141468ad1020203621e2c1b304a50a360178883005a21b41818443111600e425c828d038621d443483c50722221a181c02d10da00bc441830303ae006c0d985f1007a278c07745f1805e220c016886d0606075c00d83b1110e001c434803909720a3443a83c511160cbc23143c5897218f41cb88808763041c557430380a600e401dc0c301b100e6016886d005e220c06d84bd15fe0c0c1d6803d110e090c0d9824b0072075c0fb81f50c06222c43a84e30c5218d432a8653099a0b4c13a85f1142d00e60178883060600b443683ad110e2bfc221830914f6222c01c81f510ea138c3248655080e193201cc02f110600b4436844311160c0c25e83ad110e2bfc01c8867076200ea181c0d7060612f4016886d005e0f144414aff805e220c061810101de288e25e803d04b22962181c05700aa014425e83028ca307dc511463d89c610dc32843c581de00745688445061d0ec6016886d020600bc441803d0366075c57f828e860700b4436802f11060c0c0eb801b036600f40774303805a21b401788830066111456880ef0606016201ec3b1076612b201dc87509c618f201cc02f11060ecc1d884ad0736221c212802d10da0c242218aff14f6222c01c84e310ea09641464039807200ec01e8655078a19242de84191607159c0cf49e380aa014c4f14b01818604040774aff8886111427f494d843e2532128c25105512bf608480d895f71134538844695f304344f64af789da13cc2564af5806600c40c64af382522bc409482ae95e312ac1ee41c583f60712577c4dd152f0dd454b4a0394060f4a576c51314da139251cc309152a2b9c1de844d147207dc575c01b03a52ba602680ea876b0df41da4ae7861213741da4ae58b36185c5064ae382520f72570c1f904812b7e506846505312b7608885fe95b712dc15b851495b3118402c4ad7827e05842a64ad5843e072a569c0ef15a3033c06684ac959f16bc2a94acd83a208a2565c0ad02e60682146c10503ea0a32564c023014614da2d2c2f70b4a1522563c053079d12ee19c833700ae01541478287097613fa562c04d079d2b0e06f800f03952b0608781aa9573044455c8abf80a206aa55ec2e30a512aee2118976957304441e74ab7819628e255ac31b0a752ace1ae808e81a303442564ab183e2074a557c3ad01dd2ab6031806e8a9b016c03d806d14621532555c7a10ee60fb43d64aa98236157c2a149a3941a181630282988d130f9c1f58688808b289402285590b5e038c00882fe85671cac37182b30ec124864d184271241173e02f807a88af14fc2e78456954b013c5524aa782160a3a552c04d051d) (ReplayFast.packedGroup 6 0x2c8601180970a6d02361ae808c94970dd426b8a4a95df092c5774449813e2c82138c5d50b0a131c13c84e704e2113c2244c07962e03925e6c4d709722f3200ec019003a04d2559c0b1156529ae0bf8a6a810f03e40704067810e019a524c033149130161d683b1003a0c3a601ca4d180328a44e54bff85c214925fec2050572084c29a8a4c97f70b3c5494bf992d6209c108894288db143c23644938576124a5fbc4d508b213fa0cdc19b05152fd61e084c509d12fce0b2884a846f08dc0cf4bad86522eb2598c09d16612fc61c283910959194e1d080c102ca194a5f7c2ef05fd15c62b880de97db0c6c5124225815e0892590c137164128ae18c828c87470e8c1e1457d86460dac51583c2846f15f411b4beb87460a325a7c0ad03552cfe06086528af7016c2bd47cb86322d3a3e3c0b3167d1f1602481aa8f7b1ef43e283eb0f951ef61f883e50f8d18a63de862881db040c076461f84de187a3dcc10d160d1a263448beb07ca0fa43dc4beb8d121a0a3dbc3ef07e21eda5f4c109145929160ba81a4844b08945224be7814e06625f2c02313c52f8e16986fe97c305ec0d04bdf815a2cfa5eec2a5058d2f6e103858097b3158c0cb4bcb80aa015c14347af82162f2a12bc2570f5d1d263b182cf0e9107560fb81d4899f133c30345db87f21e6a21fc4c3096211442ed843e97af2f5c46c813f10212f5e09d81451001281619b8a0497ab2404487820d101d2f4e49e842713812f4649e89c3085e27025e7c42d085626fa5e6c3cb09fd2f2e130828697931b440348670937322141ad89b8809701240258b41079e136c1ba8bbc8a13130c2844ad18bb22b441a54bc796b6275c1ed444788b2111a5e2c32d07620eb400e830a977b00cc01b83bc965f00dc59745fb83da17ea0cdc37d177a066a267c373099d2eee1f38512941f0b1428b44c9942e283c2644ad186560c3a2e3c4d10b8d113626e830916b212b42268ad1078910ce2198a1314a5288630085188c0b288414f449797761802249c497178a124c3024bc5941a123c24b4adf899a2b7a5e1c1150bb92b6e25e81b103a607d41334a7994f22b6c28a4bc1830e01940c547c98f9a1f225ceca2917391dee1fc84010ef517ce26285f2977f013c0454b85815e088c5c2425784ae1d225dec30916b205f41b242d585aa0b643984bbb938e286a5dcc069108d2ede182835e94a329444a2451b87e6146a232c4cd08c92ed618283bc9767163413e4bb18972140a5d7c32d061d2c6e032812c86730ce458d413386ea04ca561c017003604d22abc5570ade2b0a5cfc05b00f12b8e08489ec84af095c3d84777802a013406c42c185d627d212bc7770d0906de54582c1036e095c303477785261d8c3bb87a507e213842978a870c12182c2d885610dca0b141a68783173e0ddc5d78ae30d712ebe5d281a6973f1b9403483f7108e2e5e54e839706c10a4e51787a5145e1a143d882bd095e0a4c27083f10a5e145c30486010b62275408b8a4d0d721c443bb86e5059201a41a688350f060e5c2ec4b538ca6000c14645d7867e175a51fc2e115e5033e0678b528b97009451f45c784922e5c526449f866e0dc2234c5c70b96127c2cd8469053d0d2e0448364867b0cf41a542d19452293208bc24905a2045a526c24914992e76104829896b313745ac4b658ef60ff43be4a2f973e28bc5cf8b9d0a3a1384371837707ba1a0c3ba852f022a0ae40348b64974f0ff433e4b9f973e2e9c15e865c945f28bc3cc4bad85e20bea5d5c37707b9194e07c865297532a741b04ba785762e7a273c4b309cd2e9608a83dc97470c9c29d4ba1877213744fe4b9f898e12bc2324b6987d22da25cec2930591119e08c846696b30c241de446585a614542328a788a1b04f440844658c0211944ea850c8b032d6414c444989b2112212bc58104ad2e6e0ff89f297330c1417a4b5585722d52572c20715c92e5e0e485950b0a09c20cec07f0459066e1be8b97051500fe0cd803f03392e5e26e830915ce2adc1de49a385aa11dc10489a2972b057443b4a33946603925c9c40d0d812e2e15b8b8a972304a408f4b8f89b612b25c6c37d077205fc1454afb8612137457d47cf882e1f3a31ac1c90881105631a8417082918d631a86c097172d642f54b8990f605744924b87811e06125c2c1f30481149e26d8526970721ec0b588be9703136c50e4a5f94be03825bfcaa5158106a608881a88b670b7c154434b8b660d2a5bec4db0d792a4621a8a9085570abc155824b0595111e26a844696f7129425485048a3711e428d4b79806a00dc2264571839615c42ac4b77946e06622a2c05d013e04dc2a244cf886a133a527c01d003e293a235c37d09590a761e9846b0539119e1e98467093d133e267849e8893071c2244b7589ba1122109c06904252dce029804d0481218e451816b10c52dc642d816b113d2196432816b114921360ac815d10992dbe468816511392db657882ac96d70b7c157491991ca246409b882896d30cfc1e94a11803228425b3c2dd13e9172657882ae88db0cfc23685d70b3617242cf4b65906a23b4039c06300e52d8e040836296c304a41564b5f820203c25adc38307ad2d5e5538266967b11442c84adb8c0211945ab412f802e006c0974a7994f22832549cadb14522a4a273c279098e139a1e3c0ff078d2b6622f8ad8808b))) (q (q (ReplayFast.packedGroup 6 0x1eee0568ac08f6b1e943be84110f251ece210867c8f0725c4457826b12c50c36221830c8de70ebc0c543c5878a0b9a34dc79b16ca1e0a005c91310ce026c005442d885a2f9a34cc5570fbd1a5e34b86c90de51a563dd87b5081a1eca349c64d03091a46348869b0d321a52348c6930d321a42401c20b041e200a417c1b103b60934133480d984620bc4064c29818a2be4125813497d70fe436c4bd797ae05540ac889697af235c0b288a49133226446c8165114d2e1e0588a6e9133055444c4a4397ae24f4423813711f50ace52182b2936f031409a4911938223344dd89b706a62faa485cabd170d10de40288fd1216242421b891087cf1c1c1f3870e93732eac1fb48cb82ba056442a4883910626e2442c8cb1109309e453816b10cd262605080a312ed22660ac889892bf0ae415e86e29197232c4af826d1311241e36586e30da22e2c36643e187c21dd2005c91310ce3084453800b120d308648d88a704da241a21dc97d129e10ec4ba488592ee257c4c488cb110a026c07b800a878b0f141154c1b91f604f4423480d901a052448f4c03927a26b409c88fa908b1fe460189228fff21143ff814511f1211609b813b108930461c88c1697271f6c5c9445d88ba0162155c2ab059130162e58a32980330046028147184130164028149121d30064b48909028a2082455c8ab0e7523a607b8c1a8d0f1a1c3fccc010ff220cc09b88ea8d0f23a43438c050fe705040a487f2980304e40a38c1091d3308c474814702922032474cc23180204ec474482f828e0514417468791a6248c3438808984b19ec1f1867c984724cc4d28143107930860a18824983f0a941644c1d959e25a260dc26d0015306632b86a5057a1ada563c057158d1fe60a2813b0ff1305e5f8825b1465192634086490cc930460a187fc980b3004601c80f027a235a344c6890d59058e452892702c6235a15ac2b505861d825c9c6890cf51f6e3ed83f117253006404891f11a61a1c4914bf985c2062a519c10d13fd25fe587818a87c30f843cc4951916225fc137895085eb0bd40104953820e2c3a496c71b0e2e1cac3948c030de92186430835b125922ce15384ac915722ac4c288c104da256a455c953116609a4455495384d609bc4a9484982ba2122448c1551121065e07a8a33032d2fce01a8058920710dc4814bed85c6062a5f5c3a50b412f8e01880ab00b12f66216897697271dbc1f387928faf1b4436586e104121f5a59fc6d907f21b5a36ec20d0db92c5e0158bea95eb01ec2a58bd895bf00bc5f643cd8a0a0f341e580ee959f03046084a9f80f21c4234cc40307f21a623cdc3fb080e1e6a548c355155e2b3c5cf4a35814614dc29d854b0a8e2c4c1b4806c940b060c546488182fe2a322c4c1791519097625e825d0959161e11181f303a5003e0f4826b1102161c2c485550ad6003c06f49bf962e09f2005c219001526d60aa883f907e059c5f9483f90ae05ac4464839907e26d44238343107126d61a28347136d20fe4da883f06922702441c35906a6220a418c1e903da250a40bcbf9102e30123eec67907f219ea348c3fd0d210b9610a82e48faf300414f47d384b227a23e8c93d0292204219cc10f01720ce2249c20709251f3e4ea89c704920b4c56f47c9818a2a7a377c03114091bb61918b3e8733129425583988dcf03f451a45af8b5e1522362c1b303ad1a5e28e86c90d8a1bb2349c693081a1a5a364c6c907fa100c37346c98dde0fe437546bf848e1f222eec6bf0bba1b243eb840f0fb91f3657a818d030e02b402c47c9848a1cd2374c03503ee0162363c08904591b1620686e88bbb17743e786c48bbb104c5c945358a6a177221bc211086e1b72099c4d702651b0e106883088db0ae423646bf8d7e102420283ff0fa51afe35f86c707f21b0a35fc40307fa1afa35dc427084a26fa20ac4150812101c20186ba8c531f3431487c90fb911b6103846c88af10dc19084568bbf12dc15b846489cb024c0488017009e074a21ec04d050d0e7626285df0baa2a4421e839d09c918d623986348ae309e426384e88aaf100c1fe87d087470f2c3d042d584ce09340e941e181f20c641d1407985aa2f8c37c400b83c2155c2a780790012002c2b84bbb82ae09ac0724b7785c214a253ec09716ee29f25d4cb4b175107e60fc826694070cac1ae8b42893b127414d49d396821e824e4c11907d6272231ec33f17760f9c50145d786de18f2287c0e513a62c4a1bcc50f0bad0bd61bc82f4982b04545d54c1383f60a1a608c16301ee09ac5f78b1713d50c360ec81db00ae007c18647db8d121edc3ed4beb81f22faa602c835041a25222f0c3370bc12fbe07b80de8b6b0d6420f816b06d616d458947cb805e1f2a219c50b086506de25b81b6966300a459847b787ca1eda2e3c2cf0b8d0236058808c973f0c545f74b99865a3012599c1df16650dfe1bf8b9894fb025c5cf45cb897a29f2133c4bd04cd079e0f385ca9473137451c4b8b896e2e2a071c0f901c5303e13281c2981b05c454645ad8b5a0b1416186cc9817135c54b4497892e144a08bc2bd022d18c6517863096930fcc2894ae9806e00cc1be8b488197032c5748a6e8d0f0f4409f83470d0d00fe09c803e9547053c07045ad95461992006c5510b5a01ec00682fe8a7f008c051853e804f0c7401380a701f614e2604c15d0331) (ReplayFast.packedGroup 6 0xa7e15086e50e5a0afc16587b108da0fc43b18a8b048e081c30089d5182a0a7a2bac96911d2255a29ac031006e0d9228dc925084a14461c689aa899f176c3c844cb8d9a1b8413c86ce896b12d4265814502761fd2265c8e1026e209225ac8cf121e04fc402449b9232126c0a2813b0fed126e468813f100d0de621a847306f1126600f830e892b1c9439e82790f2d124625b872888db04a45788b6088cf081c10985750b8a27542cf4373867e11b415c849106e5102e09f88e687c3249441a813711d90f4e25e82850a050e761038535042504160828ad286e7126424a849b07c20f4a183c99d074222e2169c6010b8a181c285837307d6119a150c67d053b1e8c3488787060e0b4c26987a1095e0a8451f840b0c021714304829d147e1cfc3c9879f06e60e743848a1f022a2da43b7439d8a3e2cf43ce42a185a60c1c26987a1095e0a74150850b0e7e1d643c9879f0f0e102c12484ce85430b4c18384d30f4212bc253839d07ae0f7c28b860113aa129c1ee81150eb21cfc150870908e32af423f85d8873b0b4c18384d30f420a7428587590f3e1e1c3be873f08e209241ce879c860f0b4c50e830705a6274c257852b0d7a0b343ac8793153e1c22183c2d3053a28fc35e89d30a560c1c291849d975611a60c0847f06c10c1e25787590f3e1df438484350a361dba14ec7a305a6136450e829c84e30914138429d85a62d043d084af185a14541698b410f4213646168307096a14ac16686bd0c021d644ea85c508d204641f5849d053912d65ae82cd097a12bc1bb89e117562774121811507be145c30089d505361d62183c2d316821e84616830688172e4c28b4307895e0b4c26c86bd16ba0b3428a86070c02275418384b508161c7225ac6bf04e10c1e39a83070df911a63898a4d0e990b4e33e87a505a628ec0948baa88cb02745a685ce888f26ac1d088be88170c1c37b43e18a2211a2183ca4d0bd61c62169c75908ca1f8c3ea840b07c21d3c3d082d313f212d418384470fc2285c309859316aa1bc2183c37707c21e8425c874f0fc60b4c327840b0ed20c1c3f08a170c26164c60a8a84896b1d3c12487e309961c5461689a288cb11943d244478972116426a86950a090c1e500844708b213540e88505149e0c1c5e5830a873b12bc5298451073a181a232c2bd08ca12d43ce469589aa0d2e12c8a54860f0d2c183863c88cb119439f46878372265a31ec9d707b9102e33e86950d2e102c31e82e1126518f631e840b147a2b1434b82c907ee1ee403a868692672c040c3463d9266102e34a8a3d022a102c51f87a10f261e1c3d1863d0edd102e34a8a3d11a6254c0c0840b14ea30c2205c01d175e102c3dc836288171e1c3c9840b0ef9254e4a988d30d2e2f044db4c3388a21e72618c10d079d24ce1c683da8c7b12bc1b9863c907b24cc47a8137107930be52d8912985b1e8c15e8758928f20d44a389ac947b2d0434ac695175628f234ac67d0d2230b4469838d172601cc34a8832985b0b240948a3c94af23b4492813b14a30e344d6497f92fe062249ccaad17551a5e5a389388d2b1a54034869691d3026c474493994ae02b45628361168218a4469c377071a0f5a36ec6dd12c9227e4d988cd131625ec56788fa911b234c0b2889e8a9b308c46a816d111905460a8854c837f07ec0df49358f1e1d5415b87228d7724e435d893492731aec49c46dd94a2251436e882c965b023400c8b2c985713d427784ac926b108c49a4c2382ca05a44504bef84d62fba57ac063136d27ce51b85ce92cf202409f88d2928f051449248b5896e091c302489d81f203fc44e46c381f603d445a420b8416251c361896692830db41b789f290472104212880e90272eb41b247d18fa2050c0a388468417082c41182111281082e107820b102524c604c8af4914703dc451441d883a24c25e8c4030bb52f3e1fc875691ff083447f486585a619a2214c42917a11b2661586c88aaf27742ab43ef87de1b2423f8930850b0a144324b7b8b5a1a0c37182bf0e55257e5bd895f0da20b143b04b7b8ce2197415d8682937b2dec13349319262109421389bc926324dc21189328fb32b6427f445783d6115a1f7c7d907e20fbc3ba47d98cea0fb43414429979e24e42148934883b1074210841f12611b2649e842513851a6629789ac8d231e8c36d82c50cf9155e51e8b931846155c34882c50d91155e2ab87d907f21a62615c41d084224e2613c76307fa1d5a611c9a9084a248a60bc9cf0f411da63d18759056e1c9a1f0c3e10ed12f4e058849e939f1cfc1498758918b12bc4e743e197a61f8a0b1c3e107c60fb43b64153840e18120a7c16302a6055c0a788ee82a7225c0a988c48143305c48780a1101d305e052809f1049273619d83370919130e3ae87310e36130c4e64c098e7209e43904be784f2171a5e9ca2f0e9d2eee11e823f00b12a7e10489c8936b0fc45444865850601622bdc21d0af5217e08a8604837306e43d2484986b20d4c42f47df97a6107c21089348e931f7c432416782ce217203cc0790e922a7a41fc9b5107e05644244aa381822a8a465c8cb184d2dc604c8c08909b21345b84ba9894a305a417ca83105d26d608a89b496cb2ea41454b5381ea2eea551c0f515452c860148b20807f054c01f40cb82fa032a433c0f916a5214e4b8816911c51f7e0ac815d10a5)) (q (ReplayFast.packedGroup 6 0xe454685e30f061a8a01cc97b028e25ac09d88e3028a209c0c785c112c62a744388099007203ec062820100be12f412d8265128620c40128349115e22040808421033e159c29d897f007a2a5c4ba864d063225e21a4c97b0276238c0a3896b0b82258c02f8265106209540a28827153a21c404c8349054a2bd421089d105410d2606d896301f608043c1827d0b16159c5a58bd9033d08061008159115d08060a68a8c83fb08040fe8973069210aa0fec201071e07f44bc442b953a209a0fec42b0402080c4b180fb03fa250c01281f7129e00b40ee8a9d104e051404f87c48f9f04ec100820312c603ec0fe8943004a07dc4a7802d03ba013c04c8075104e0d244b9838f12f210ac3e2c7c5175a25d23e2c3190e2e2cac14688af029a0e6c5af47b79022109442147b580be19923cec22b05d51dfe1a3854481bf030413780de82af016c014809f0046055c595473790da09b442a41f383e61cda3bec03314b91dde5c082a08ed31f3c510476389ae12e41ba84ac8e9f096c01d474d84b212b239bc1b105a90d5604e835500191cd62578aec8e531ca444c454d92520564463416982d21532397c4bd16ad1cb65db80208e5711dc249430789ae29842e542bf857e0c1a394ca6f11951c9e0588a18832b2f3452c820303291c9615e875e855f092c15743738a4222ca08cc11906e50b6616c870685271a0433882930cd11c8634f82c50d6d1c7e36b82c50f1d17d608585f518551c762e589fe8e33218c0ae815910a1115e22b89448b6b22340aa8159112515362da854d02b222520b4c15f0a99059e0b3816902be05bc42b41678e32059c46a471982aa057442c42db8cae0b6c33443c5878a08b20cac19514b1003e07a800e81470d1c0514151826e05422dac1551845055e0148a34801f055c00743cd89720f3222bc02508ad028e05185b48e2f0c6458b42f786260bda37ec17715191b0e15d8bda8c8b100c33e44678806101c32241a180be068215cc2b908cd006e0ec81d30036034a34cc6990d69133e26786a28d331abc1e086aa8bb703ec07f890c8b3f301c4f5459389522ea2267c4cf04d609a43f5888f026e226a267c4cf04da206c482813711b9143635086b504f21a8a267c8a10fda04dc44a40938fa2251a048c0930eee0242231c6fd126d10f6231848c87c3176c36188a3122d06360c683e0832b04cc5e68a4b065e29220a9c59f0879017e0a9859300be06540998bcd01ce17c212bc39118090656144805e832706540c98a5e831b063428688d8831b04e40a1880082f7133c38f405f82a6164c52c805f016e0b2c0a985930c061c5c0c6817b1722095a0bdc1530b260ad40bd869915f2047a38bc593071a2dec34cc9250e32260a0c6c91b1306051c4c5417b858e0ad434c8925028a04ec41a8af511d901ee3d6872b04f21d1a02fc15300be164c52c405f85961c5c57181530b261c5c1cd814d16f6260c4b588ed031a05e40bd88bf10f603dc060809b00be03842ac855100f60d6438dcbe9134d1c5e2c981530c062dec492898312d603ec0f6871715f21c664d5842505211c5e2c98b7b124a054c1cd83e111da00ec54e813b117e21ec34c8aa3072e0e4c38b85588de31bc44a888b704da255238bc9a71662266a389c71312ed1c56461887f130e2574474896e873b0ae41ce471392ea21c44b98a9111c51bf609b88408def23344b0898b12f623a444446f5953a0612378c95104d609a445441d5888607522bdc98112d221e441981ed0af51b3e4c088e5027a20a211bc0a5046d09fe13584e304fd095e24a825707fa0a463d082910e4d15f61a2857c8b27054c2c9803b026614ba2cfc2170b3d1b364aa8965043221da234c46912411afe0108a6117691a6e21184c28947128425183b88d2b00ac433428781ce0a1a327c8450ff21fcc4b34605924e04dc41b43a787560e9a2f5c84910c1176e07e889c88bb1a6c3da445b88b611722ecc0fd148d171640488ff1211167e10e886a8aeb21e42ba88bc8b27054c1ba84db00760ee41c88a328a370e341dc44cf8ee609e439b44c386460a32234c4250846247a21ec94d10dd0f961448914831b00ec0848b4f03190b0e027843c853f011c3e24153853e1c8c150840102a61c8414fc15308d21de4150829f07f61e1214fc4690f1e0b0c14f8a3f0eaa0f9436b446988d21004150446982a61e040a982a1053e26d430385d5096e2d043bf8c0917e90f961038c1511690b4e16e8af282a70a840a983e505a61c8a1f2c3df13ba0f92169c29f099e054c1658b7b0e521cac38b86cd0b3e2a6426284af08d21c6c2538249040e0b4c3028ba50e4911a638b8a1d0d7a1c6c37a81b7857a29345148a9882a7133c15081530f1a1b5c3c7873b07e2091413c81b70f11054e5bd82cb099e0a842c9829f0542133c5bd82cb0b3e0ddc1ee83d7022a0f7c28d846916ba130c0a985d909161b1a0a9c1530f5a1d1c3878be70f55054e12384b702a61f5a2cfc29f054228fc2c9c7b707ee0a244c083f9092915c6259857089871d7c3b083c10966130c5368a888a3714a44d681750a35133e5a0829e87cb0fc41f2872e853f0a7c1508593099e0ff43c245938542100c14f42d985b21cf215ac2b50e360af439544cf88062eac08a81290f1e1c8c3aa8935096e091c30282070dad0a7e14f84cf05410afe1cf83a51175) (ReplayFast.packedGroup 6 0x25dc02f8057085e0a743e98c0b154d04e600d891301ea017c12a803900ba238c04c802900ea0e344bc807712ee2d2c413814312d609944188bb310d21eca03bc0f5029a10bc191829d07361944072407584ee036c136894f0036244c01c838d12f2109414e8133076e1e841818a6280bb01dc00d8115030a017408a801b1226026403a8b4512f501d606181010036244c0a6838d072625e44b980ef084a0c7c1cd86e680bb006c4898099005200e402e813900ea0e341c9894312c60a744bc85db12e600940f4839b063e0a320a8c25b095904e600d891300be04e4130896a8223030c1c880cf819e1934256407580360544489405d8036244c02f813904ca25aa021c32f03aa110c24c401b852a22bc02b801b12f2044402188e300ba21c401880ad0dde2cbc02c897712ea0ccc1d28973161a16ac2e883210871017600d897902220a54457805700ba0e6c1d28975165e02e41508977083e10e202ec0770086006c4bc814d00ba0cdc199832d0e25017614a88af0086238c00d897900ae01745928b47104e25dc1ac8ad7087101760218295115e238c060814d006e011c4ba835b00ba15640cb8ac112c501762a88b13155e209c1cb89768087006c4bc8111052a22bc02b817310e2010c4bb8359071a25ec1c785e3083e25cc150831d07360f2405185a1104e25d401b85a8808705d44b8817310e2006c4bc8111052a22bc02b80b9066e2fcc02c894f045e087c30f401b82121efc14f804311c60a5445783a101f200ac02b801b035616a45f48095104e25dc011869a80870a54457814d006a2fa44bb40358742108c376401b808605d414a88af074203e40a6801b0f0603942ae85c317d22aec1e1401b82ea05cc02b89df0fa6250c0f581df12fa253c01a833912ee108c150822d0035015e0fe897900ea238c0ee814d00ae05d40bf8181122622bc0a28871074210941c9809912e60c7c34a405783fa25e403a88e300a625c42228913028a0e4c4f68973063e109412a81fd12f2017413b81dd00a6013c02b83c714c61cfc3748269129d07f6029804f0356055e489811b871a051203ac115023601740278057029a07f44388445122603ec0ab837100ea0d3c61787d5039b108421282f112f5055e48980fb022a07740278977039a01d44898827185e055a0e6c31d039907f6029804f03fa06ac48941fd8236280c4bb805d029a109c54e80fb1406209c4bb8545068a07365d689728237046c2228912832f0a5445780f7029a0e94070411b829a077402e8975032e07344138a5b023600bc216809f004603ec5958151884a0bc208dc1cd104e027c011819700ba03ec471897503ba013c02b814d12f607f4438811b12ee0dc41a781510b9e153c55a87cf12f907f60e68827013e008c0cb8a5b00ba03ec4718975005e07740a68421144e151418d81fc8237046c51b8aae832f25d402e8277076222bc07b81970fae22bc0a68b3702e605d441388710f060d6c1d2850e832f0ec44ba804f155a209c0cb8913064e10b618c831512f20e2c4b94197904e027c01188af00ba07740a683a5032e0604438835b0859065e02e88af01ee09dc0ee814d12e21e0c5a981970ab6017c2c78b26876325d402e81dd009e053414a817d122621c404c835b07622ab44138023085b2c4c2a787cb05e10ec614a87d6864305341908b34864f017414a88af01ee09dc0ee814d02e605d44388783012e2c841ad8b3886430d4c4ba42f1871a25e202ec05d039b013c03a411b92f600e4216405d92c6111402e80df904e244c61781430b8225aa02ec963088a244c413809f03f6250c012804f00ae014c4f7894f005a080c4be81dd029a0c9c4bc805d064225cc22289130716051202ec14d03ba258c101804f00ae014c4f7894f005a07ec4a18025088a244c413809f00ba289c489804101ea03f4457897914d6060c061838f11c630bc58083b110e225cc1cd8975087611941ad85af060101762228913104e027c0fd8943004a013c02b805313de253c0d7802d040625f40ee814d12e2073443880df115e05f44718c2f00ba0c9c4bc82f1071e25cc23285430abe0e344bd85a502350bc61928321063625dc4b9897506ba0bc41d68b10864f03f4137c327084a2caa06fc14d009e015c02989ef040607ec4a1894f088a244c4138971013e25f407a826f01be25e4443855903770e8407240df81ea25c4413809f040625f4027805700a627bc4a781fb03ba250c012802d071e25cc1908a250a7215642b580df0376238c2e0881688cb209c02e809f160a10e61c6897a839b027c4a7802d12fa016c10f8abf0a9e15bc56a81cd04de10e421d88af173225e407e8ba28237238c42983d102350a56232874f12d616244b88c0d11c60a5425584a9094a040c58085270e3a0a2c613875888cb303447181030fc225ec1c6839312f22a344b9814d02ee0c7c43881ab17d202cc4bb882706b20d1421184648fc3303447180c302061f8425e8a7f160206ac5f4814d02ee00f4059897710e225d44418827083e0d1c18b84648fc3030c08180d88faf051448947d5813227cc5b845e3868e178a3e2c1ef15bd1ece1c989728bc72cdc41341fd83fa25f21a4ca9d10e104fe4c4813f00ba0d1c554806c831f029c04c89770dde21c20a2c0390f6625ea01cc97b0402051c09d814512d6238c41385c1018a)))) (q (q (q (ReplayFast.packedGroup 6 0x1b6208cc00100ba2d043b986e115560aec10385190c1215dc109868081372d043d0805d095e026c5be82a08137048c12487090db60b3c0ad405d810200043a882c912be2e5c5e4883509022082000cb4101020004540852b16ba12fc04d805d0ebe1d643aa811d0eba0f0439a84510eb5017604d80010a56129c5408b4102460174370878d15561e8415d820707f214643cb860107ba27545e1405d8246092404d8001046212bc363805d0272046438441398246092404d80010a56129c540808101be017408cc2cf007d037e52086cb027e081c42f83dc813700045ae8a81168208c409187a30f5a1e3c3d583c101361b1c387409b88e6072421f87a6800302044af800080bb02044af4039897a2a1c30483f906f21b5c36f84db152e0dd402e400185c60b340408b4102460004387870d0dfe1c0436584af0492081c2c083df13ba0f9a000c2e3059a02045a08001013600e45d589dd022a19f41ef87a1118a1d6204dc08102461b8c3ba819705922e5c34187ab00be01a40e4882f103100e60008b41024600e4526859b0c1a026c3698a870dc1026e0918a4d0b3618342cb851f04920b345a08197175627740c083df06ca1b0c0ef82fd091e18d201cc00101021b4411a8205046600e43aa81d5023100e6040875116821d7c54386070baa18242bc8601095e048c263862d0c56142c166814d069e0f042f984e904f600e40cb875c807310d423981c908a61794110853b06822ca2000c0810246000401c816301be146430089d5039900e609c80018102048c00087a313a6272c30089d5149a1d62000c2e3059a02045a0812302c6000426c80390a321b8c3b087ad0f1e08141ba84c7142a0c241de81c701b6160a01cc4d905c60b340408b410246181c30089d5149a1d543af8afb142a09c40d98a97125900060b18767029a00e400087610ea21d7c3ae86d10eae0cfc543843508e608145094001869e092452682090b2e16542cc859b0af2147c2c285330c1a077c26884730b2207242e3827503de110411080f705fa0c6c04d800506be00040f5858d06ce24c412a828109c610c20f5ca4d0b36183428c807a83bf1eac54c87a88073058c02f83f7059220bc4ab81c904361d7436f879500721dc20e6ca4d179d048e3a3812308e21be20a2cb7d0cc2075402f41238102073454082cd028a048c0ef805f0e7a27741ef8b8b0cc5077e39e81d589b62a5c1268375177a2a044ee8b8d0c7a0e2c1bf412389b60dd45de8a810e662eac093812302fe199c35f805f049a2a5a0a2c73115020b345a082090e8a12bc0a241cd8e7e07341fc873a839b2d0439f8081039a1cf44ee83df03be07543a241df8e620af433441d5895e2a6430385d50e861cec2f984510e81073639e819796ba127453d418f85a2145a0adc2bb007d055e25e824f095901d65498075007d05164e48668823b02043b083df07e20f8c4ee8672823702043b0411980be19c2040c7770102017c5c08a3f0fb902ae391873b04f21e32040c2e1143a129c2928b5d170228fc08c8b9705420fdc5c9811b0156020408e813f028a055c0ad83f90ed9056e0348bea82af20dc41282171039051638f876b0a32182459f878b040a0de43c2413f8e0a0fe4383408182362dcc4fd80808237282c044811a823b28fc5c087dd0541020651f82e10a520fdc5c082a10a4a122c08d841d01022b1c120411b85c214a4245836082332e0451f82a10f1e037e1fc8798815720bc0ed81d90556007c0298445158e2cec198841c80ef0d9401882f480eb0ad4332406d876e128c1ba8ba114e501ae032884c80bb113450a8a95049a29c202dc4db00af0dd4546851a80832a340b4403f973a145201cc3e9023100a61918ac88037098c0e140118036244c00881a480370044100801b0072073432c401b85e2080400884250d5d00460148871008225dc501803f12f2004445783a10036244c212805d104e027c0a68975076e0c6414e86e6808300fc4bc83230036244c217805d104e027c00888af029a0e8437380df00ee01d44b1403f8036055a008c02910e2006c48980570202016c0c786ef12ee109c1c6897b002202ac5f18b2f06260ccc4ba897306a60bbc1a1836b0b6e168c17b4011805221c40be88e30036060c02d89130202015c3778977084e0e344bd83d1031e25c40a68827185e1dfc1a3813f0082112400885470a861524518838f0b46157c2dc85cd0aca25cc08e836b07ea00fc17c829706ae0d44219405b805221c40be88e30036244c0a6897901fa109402d897700ba209c3bf854512f60d143d9405d80520d2202dc05b005221c400d8913084a04040be803100ae0534058805906260cac4ba839f0dce0184617405b805221c400d8913013e10aa014c01b1226046c00d891312f203f4014842516e2159c2de805b0646056a02dc01b122600a44bc80fd084a2dc42b385bd0aca28c42b1854b00ba238c0a283df013205343f387e512ee2d2c413805b00da01ac53e8b13040a11e419e831f02b70f0c09cc39b054100a602e88e30036244c04c8029029a00e402f8139115e05fc4b8819712f203f4212829d0736056c4bb8b4b104e037c0a1896312d60e4c0cf826512e615a4418886882b7109407e8323078616f40ad41978036244c1c680388273006c489803905e20174471801b122604e44b180df1696) (ReplayFast.packedGroup 6 0x5cc43d871b00fb025c21183590af9018e030899b001226ac18f8005117e23b432980091356000c211871a8013000c03e88ed001221ec0568173035100261c689ad00c2266c03e88ed0126269c1a1831d00062b8c1c883750736001445f83590146168441a89a100c60022049cbe9000501f61c68115135a0dd41c683d9172501861c9806080df059401a4061935a27445c9400d85421aba001c92501d2001445f892502b2000c357838d135a19f414e89d10fb500261d583a700622d6c6144003800a111c4d588bf124a056407a86af05420edc25180030012269c1c98397133620d418f809f03dd002600288bf02b226ac22380f5014e0c8c0f74003924a26ac33e8005117e056407a802b135a024c09d88ed00c629cc0378329134e029c19183c30b7616fc2a58555010e000c0048a2515fe0774100887b02162f8a002c00502ee0a845af4005801a26ac04e892501fa0e6c212807d13360c7c1e185bd0ace001403089a7014e2a745c4819e80c30e5c002c09d124a00344d5842501fa0e6c03e899b063e0f0c2dd854b000a26840308835013e15f44d3809906ba02c434681e503190266030809d10f62e24589407d800a2eb44d04005813a249400689ab084a0bf40028a4b0f4100161cd800d13560c64030809d124a03f421283c30b76169c17f82ed173e266c18085bf00fa0264002407d88aa0cd44d7400d873601841d689a1001a269c1c6838f135a2c7c4cd400d813a249403e800d0133027c04c8205106901f61e583a9075e027449280fb13060e4425682590511003604e8925001a1084528400d875a26841d483af0736027403e800d14ae01d412b817f0d0d00360a6810700c20274492800d033226b42b1838b0b4e2e7c4cd407d813a24943578155156e23b2006c14d00c2027449281990ac615a42a5856d08360f44476817f02fa265c43d800d00fa0c6c10e89af009625aa030c34f151a05dc03082a1075a085c4d0887b06a62f4c4d3406180762c040bb8075097a0dd41cd89ab020201844d083b314461c7460b406182ee19f404e892501fa2a340a6831906b60f0c43d85bd02fa159c030818c82ef027449280e98842109428889ac813b2fa44d3809d06b21bf443d409d951a303447680c301d226ac5f489a70646108c580839b029a05dc43d809d0b9e153c2a985ab0b7a167459a89ad072a2bf41c9899b07862c7407f89a11306096401e4103884619f2074c1030436087c11080e90bfd0886606821b075a040c075817702f2149c1c6811f06ca117210fcc0d11da086c1d689a10736269c18b8353151a05340bb887b15220d544cd85d3166a0e2c4d6421b82062c2a10bc34f06b62f144d04201930607a410089488427109418c839f0dcd081654e887a80c3067c0538099134e018443d42019306078c532895883fb19ac337865b08de124a0f7c3c30b7a2c0a0f5c1eb02b205743f68a9d109d07ae450880b02d62a7442e41178f0e105c3d240759502063c5a083750d5e136c08b85cb034a0a241488075054e2a345f883b8822f063c08b4075951a01d208bc2e50e121e8c0c784db0cfa2a3c35789d3095e045c5a4876e822f18044ea873f022e1d620c7c67d16fa1c2439f8b8113a61e8c3ac84af057a0dd40c783df07ae1f6a0efc4d706ea172c01d41d58972135c52c85f51799073643286708397072c2b9853e80bb017457341c787fa104c35741b786de046a08ec14500aa04720d9c3f90d5d065e162851480bb0c2402e415784920a6201bc0370d4d00c6018815682c700c4396415b80620c1a0a2c03107a504fe018845a827300c45cd41238062250208ec0310fb1046e0188284823300c45dd40df80620bd204dc0310bc1020e0188ad880b300c45e3404b806217a2010c0310041011e0188058806f13843578a870c0e17542b8869906ea1abc54386070baa139c227827907da1ac453486b309ba2dd40e384b3006e0efc2b885f70a62144a01bc2450d5e1a9c2638a870c0e161413980db077100ce52a83f680630a7c02380310c760ff431c40318a6a012c023803101062ba401984070c3a192c31281290c6100ce01b8033076e1abc1d18627025228bc31940838c32119c08c404b808e14d420484190c8d011e02386428093056442e4031806200cc041809a808f012402381ab01be186c30c864100961df406f811907e22d04018803317da2fe431f862f0c4606dc3104119853a1aba06fc0311682012c3be80330e3218fc31d83c10c6d026e41f861a810700cc01881848103130453c407596de0564448405d952a0cec50a81f709ba2de41ba8b59020e016402e836316c6020c51c405d86ea2d640838a9509ba2de419d8a1503ee0dbc02c403f8d021c943d64039905e1bc2000c039023600e40008123007e017435e84a707ba04543ba86e3073a1a0a02ec03900021dd409186e30e1e2ff4341403f8072000437187750f320ae434140398246020402e8249013604642578471027214ac166803f00ea2e4c36186cb0da61b644838209007101d60918249010205140ea8074807f017409182490136046425781390a560b342388081023a0ddc01f80de823b04e429582cd08e2048c02e8119095e026c1248081172604fc361820900ea0474369413988e2048c02e8119095e026c1248081094e136c06f82cf007f257c01f411d8072)) (q (ReplayFast.packedGroup 6 0x98447280fb04ca236c0f487fd013e09540a68023033e159c2c5853b04fa0a04136805f04b612f414e80d701aa0dd45c780d30f4a1e7c22984c8803300a40078a05112e00ac00280b311ae017c327826111ca03ec13288db03d21ff404f8023084a109c47b88f514860e14608838f140614841ec88f111e61e6c17783a5062a276a007c0290166235c002805f0c9e098447280fb04ca236c0f4825b0ffa027c25e8255029a008c477800f04fa162c2b3819f11ae10940c388f701861934608400f81f609ac44b8b01007a04441cd88f311ee00bc2128a2a800b2f7c0148a8d112e1ff446b864f000a0954132826111b623940298019004e12d4106800f11de089c2724027844617ba00cc0530052193c002826111ca099446d81e904aa235c54688970ffa011447a8027003223dc608803511c202bc111808b002e161a01ac1e9013e03d40158023041a278c0078317064a23bc47988f9044e0eac02140278052011447a80530c9e001413088e504ca236c0f482550ffa235c04f8a8d112e03d4015802304d623bc1138055002e06b404580af096a083401a85e711ee15ac1c7802711e1015601488f511ae1ff4011858714e212d447c820d064a17ea022c0530052193c002826111ca099446d81e9151a225c058835d07b6011413588ef044e022c00b81db15f62ac42ee4045912e0d7447983a501620d3c3fe88d7013e03d400c804511ee0c6c086809311f1014e014864f000a0984472826511b609543fe88d7151a225c07a802b11be09b402a88f71822014c03088f506ba2f5c47983a500fa0392030c061063a0e3c478406183d2027c5f24053835e225c13681e911ae027c07a802b17a623d40298317063a23cc47883ab14ed015644b88df04da07a43fe88d7013e03d401580230032015447a8611042a2ccc2a0853706262d0a02ac1af03d20c8c029c1cb03ce08542f788e080331ff446b809f112e03d40158023069e038c479835d11ea2f5c03181ba800b00a43fe88d7013e193c54688970046001400c801513ce03644728055021a23dc030805311be09b40438a8d112e03d40158b4311ea10bc261871707360c2c47940538052193c002801513ce239403080d9021a23dc0298055002e1ff446b8a8d112e03d42c384b500ce024410a8227029e070c46d820d046e10bc5a188f480cf005c03381d2810f0d3c01a80e311ea0d74479406183c607a446f8c0f11b5001601487fd11ae027c5468897004600144f380d911ca0134086808b11ee01840f181ed11be088c4704061806a23d404688f3084a1c5a01ac0f500560c8c21783a10519001605f80290ffa235c04f8a8d17ae00d447d8029071e23c43278c11017e2a3444b88d700561ff401184eb000a1abc21388f514061ee4479839b062a064a002c029021a235c0ee86ef000a23d201acbd7112e235c07a88f7084a0e845918086805300a4030864f140a00d4130805f13ce0324063828909ee2bdc3648bd70d5d00d60308029140a0274060849b015a118c07f8bd7006a0e84070883d0ab2157450185c30146078407f86c9104610942458485004624ec05087c4806b02745eb8034815b00a4030864f1822290c29084eb0a5d028e4978137107501f6445855a80c300a4056810917c100a603080290076096c07780e88053018403e80b3029e027406086050146118c07c8101093600a45f7880f0aaa158c13f87ff1046067c05080a7091220f2080c1f50f5d028e074807d00c202cc2c98bf109d6041c24d80a30201041e13081f50225040603e80b3013a18145c280a1096a0434060814f09362fbc567855b04aa15fc02f80d90202085411c4101802a2efc575402980fa018407480b30936028c04e80c1029e18145f7855501ee00ac014883d091601f403080b3013a126c060814f0c0a2fbc0518137181e156c2bf84b501422f5411d40a383d2303c0514063864615642aa8a250052029c40740618c9e02b408486fd03420954031807d00c2088c0f940638f76193a030c6cf00c6018409e8c1d132501f603e80b382122d3a03ec07d0166193c12d80e9020e0274077c0ef0ec62c02077c101018603ba085c375171d03be297852b09b603ba083c0db030d01f6059864f04c2126c13280a303d20954546814f013a01f408340b3807602cc0aa810b0275055606c80c7019202cc01d80e902762bdc144413b829e017c267849a820f20dc09b8bdf124d03a65218847027a000c059825504c21bf4466810901b627ec44f40b3821202b40d040a3920204dc40a409d8fde04dc452409989ae185204bc841027a26a2031c0630fdd024e19d86e880fb030413580f7137e2fba031c13d117901863f788250ffa20dc5678828800b109c357400380061c6c001806300c223b404a80ad10f601f44d58005117e0584060844706b22a6c043407d8006018c0598835015a21ec03088ed000a22fc1ac8ad714a1018e29e800280c301844d6800300120424002841f00c601f422386c1034602b45c1407d8006018c03e883500c226b400288bf071e266c18e80a3163221ea03ec0b312721f22031c061135a107c00482a080c300241c689ab00c2108c1504061871a001422380030212068c056887b0726266c3e38835000a22fc1c689ab01f201f2004c003034a000c031806100122cdc41a8005117e26ac07c899b0736) (ReplayFast.packedGroup 6 0x3a415789c31366270421181b881d323340738a2d00be270c08189c0815312f40a284bb0a0501c6466805701ce270c3648423145a270200bc01709da0d2a035c2c912be11a2019c36d036d005e2768033002e01ac1518a5480d700cc00b85c10b9100ce16380168057034400fc06b0259005e4f48b6d09da005c27989f6802f00cc00f801701d22b3411481c503ea1b140154033890214b4174801f002e071401584ab078a06041ee402b8a5a13b427984fd08d606d458a810f0066155a00fc4ed04a6295200bc2b3179611fc29684ed09e613f427d84e105ce01e44c78995132203a44b280a9002e094c57b846b0706041445b802b01f20bec0df84571319005e5e582c3003e005c03882fb038a1b72074cbcb058604e2020c14d008103963aa82bd0f1d033e20380ce81c720fc01740e189ae0f2c01a40d9809a0144166807902320672069c3fb0ced033e20086ea8063135c01840cd9362109449440c98ea61c0c1678738818f2a0429740c1822e10142048790817f103c3c340b9805e06443c940b3891a0cbc22181f7087902464af8090815f05b40af88a680630ed4182837d0516049c01840ad82a61b32051c05f0c91027e12f8a830369027606180ce813712f40a8409393660874444408d84d603dc2cf406780ce23bc41b813d1325019e033882d02821fea033c1490815014e3888a170e161be42668a0d08ea1c0c384840307fa1c140cd8706809f0e343ef402380460e3400480030fbe1a42011c00300121aec34840098496002402782ad001704a41fb4009805e008c005809308fe2d44004824b097a0ab45af88cb01622cb453789f508fa0fdc1bb82270896019a011c00b0012008c5a88556809f00245f4800b0046155a005c24b0b660024005804f147e2d7c04689f50a4202745c388cb00a502360278a3f16a1013e005804f0a4227d2027cb77009e092c2d9800900462d7c04e8b8707ee1b243578b930e91013e5bb8b50801711fc2914009849612f4085800b0176013c4fa80d70126023414780088017002c046c48304960ab44fa80d70126008c17585fd011a08ac04d89f10e5d002e23f824b055a27d406b802302fe05d45a583b70656120c001800b008e1a440fd82030d921edc40b83930cba050c4958903127d014e0298002801314bc004408d80ca02341db409381ae027c04940a197a21e141fe8790813f1184011828300ed024e12587630906024c04f85ff04c6008c5a0855704960ab45a5812307ee0f5457b8817082a1b9204fcb41004611b41fb8be90aad024e5a080230496099c04980b90162155c04f846d07ed027e53281c10f3a0942049c023010601de23f850680c703541c780de8047092c086806300ee0cdc25e802302160f3a011c0230582092c086806300ee008c2d980930559026e0fa81f104cd024e56e838d169614bc00187d10125018e031809a80ef025c12584f104ce299426989f5021a008c15680c505d608ac0328727011a1bbc0de838f00ed025e1258bf0804727d41258bf1013a0434090809f00460b845b3824b01a6135c41781b50a5e098c04b8008813f02741c7824b17e20e34090812502fe060409482e116ce053456d8021013e135c1bf849f172614bc55280bb0ded027e1258bf100471ee42758022813b092c156406383fe07e2011c24b17e21ee4278800a80130274004824b0776099c03182e1029a002c1568881110a027c334836100460d6433b409f86c2027c16286d90dca104436a409f8f621e642088780813b092c04e406789be12b2005c24b0016019c04ec1810559002e125826705ba025c0088063029a000c1568b4b110205d40c087d1071a0f84005814310561fc440f88e90fd1019e125826705ba025c031809d055a00440a68003169605d432e8669041e3084011882b00ce207a04ec17f0559025e05d8ae08127000c4af8b7b04960ab44fa800312be2a345a886571696024c11288ca81270a9400180110cba083c408888102b21fc2048c2c90005021e0e6868480fb0ffc017405b805e015e3d087a3004e14bc4e780570e120b4c3c9867d07d61b6c22e8b970ede0fdc5dc40578f4a12bc39f80570f2604a424b83df07b5015e3d284af0e7e286c30985310cfa0fac50786da805f00dc01781c70d5900de35c86b7005e1a2402b86ab06ea136c5408603059a14b435a84af006e172c54b86a504861b0c34f403780ae1aac301852d006e1ad202bc02f03661ab2029c7210cad00be0178b4100b500de35180370d4100be35b86a700ae1ad435c80870d5e14bc543807d0c0e1aac2ea819b16ca1acc32b81a5005e014c034869e805f0efc01786b0810f1aa435c84070d5d015e04386ab09ae015c4e8408780fa1ae202dc9dd010e016c35540878d6a13141cd86af0d32100c1fc86b90d5a27745d5837707be1adc3538a870c0e180439a85d513aa021c358802f0d662d741ca837318320b3408a89e106e6090c14d86a4810f1ad453d86b308a21ac203ec4030d5d019e47482190fe2050c330406396ce06c2030c18902ce1aba02ac09711ed014e3db86ae808b09641c4404384b61d8a01ec173034900d625e811c805f12c42844029870a3012013c18f0541008e39b8874803303ac0788381019a2e3a002ca9d0009003e1c783b6800b003c00280190052281444b802b059a02cc46b805f0c9e))) (q (q (ReplayFast.packedGroup 6 0x19c0bc8132809304240d5844506ea27ec02f814d16fe015436780491702136c5be8a8104ba0b540bc895f0ae901262978c1b0091015602f84bd04b62e3c2eb845c807f2c2403c800505421a5c04d803f059202bc297807c807f2c0434b82a100aa2fa41b08629015e01bc01f83c101c901be47588bd00de269204dc00516122d04045cbe906c218a203ccb090fb50016025800480073044001401580f20b9c0664003802a000a03ec9c308462fa44e0405d804e02940038130809f013c35d40598eca1f043a5808b0f850136341867d00b2100c33c805d0cf601f4340804d09ae12e41e580e308f6025203ec05d0cf619f402c851d09c212bc29780a705262bbc33f86750bf20eec16d405d974e016633a807d009a1a0434280070cf60164338867d150e18241ff802f16fa1984104837906ea19fc02e80d280fb1a1433e80070fba1a14003867b0cfa2e0403e40418006008c5bd403b814e024460f8022803306941658914800f001c00c8521001a0242015c0d7003d001e003801909b600ac05280410f7e111458080d70f99001e00c800d0136001c0d2895f0075001e00c84a909a6003426d84d90056183c04d80070a52009c006838d00c1001e013814d157203b401e844516fe2fa43978361016e001c11680c68137006400682c880570064006801e803300ac2958b41003e28fc0528019005e06945ee812b0512015c5bd83e50146056406588b080570ddc1ee80c906ee12f42e5809b0a5627741c6888101d200bc4af802a81d3172c01380610a4503260d281750a5502965468bab005e06941fb8b9317ad00b6052802d109e057445040c7816a0324200876b06d222aa05ac0b508461c5205ac8c112b621f44b688e9130902ae1fb8b931315028e017887302ba05ac48a8a7f116102064758999133e2694548887880f70f2c25c807b102629ca03dc4d707961d8c52584b9079a0e6417985ed140227f200fc07b034a007a01dc02f016a031458d401f81020ad4163807b014600bc01d80c5003d0296016815f02de212a051c2c7014601ec01782b3007616d2040c04d0ce2199412380590d0612dc04086030cfa031c16680a50d861972052c3ed0ce90206338866500f61a0c15b84b7009a091c01786850d020b5c04040a3834a01ee02f87b50ce201640518b7d0cc201ec33440a380be1a0c33887b50d0a177c334407b97f61a0a02bc0570c920a4403d8405015501ee148807b07fe125203dc37500f6028c1ee811502f6276430585610b5a069c26540a3895e124202bc0a30a19014e02b8bff0cc2017c12580a50c02271c02982cd01d21d8c38240a58e121c3c33080a50d9503a602b8bff0e221034579870680af015c057871080af03a402b82cd15e60ff416c40e98cc21c3c28e870d0d9612bc0cb8a0700a5039e27a80e6805b05b401640e789de17d2000c0011215038e1be84d707962ec42e582c3032903760c280e2816b02d448e816f10b502a6133820b084a02a440185c4808301040c38a8116010106020802e816b057c5ca40af801a2872042c08502c500d625e80350a020cdc08d40a98152098c12c84bd1212257c1c38393095a10dc0068c2b0a5e0042054c90904c6201447e821118021972045c3f1057a1da2043c0af0a9901a616485cb0595016633c80590c8a1a1202cc059016a19f2030c47f00d5016633e8001080219da026c0910a5a1a0c02c804d010e19f4338895f03fa01841f6865d040e055c2cd86170d16285c203868e809b016434180910a5a013433080870cfa19c44af81fd00c20f7c61289d10cf202d44e88b5b15a101863b4868480b30244296804d0cc228040e886830d0a257c33886690cfa1da41ef8c250812016432b404d810e19c44af804d00c219bc395865a80c329342cd861714361a12026c69d0cbe19b423b8ae4806f135409f8500803300345474015980605040a388d8801b136c01b800d029a00dc26d84a9094206940548069003203cc1bd804d002a2dac045806080d3134c01b80a901d60ac433e87a101d212bc0a681a502d204543b78b4907e61b6c30580690ac2052c0af81ea815302a401b873f01ba13643cf814d034a039c26d852105be1c240e48b01073e1ca445689e5119103ae25482a881d300dc3d140e781ce02a4207803709b21e7c26980370f4212fc25387930f460f5c1ef8c330e69039e01b84db001900de054851d006e28fc000877a806f101401b40b5880a195a054c0a909b61e1a054c0a909b6134c3c686d7095e12a405a87050b660ac428a860b0ac218242d88b6b022a19e43b5834d034e1de4238802e816b02a426d84d30f1a12bc26c878b0e7602d415885150c12147c59e8788816b136c05480b50952148415440b58dae000c16286788153136c3c740a785962dec00140a587e22a8204ac505002e13fa025cb09172501262978002805b05ac024402580e22964074893d138603f4025805f119a039c0a68c13162a299c2f882871296258400889c503ba009401680a504dd012e074807109ae2334073814d097a13fc4e1893d01fa029c054804b016a02540588011108e222407588fb14861b2453e87d50426085410c834f13760c344b040eb919a01c407484d7097a140c535852713661b240ef81b8814f24f44e184e1073610a44e080a706461762074c8cd01ce05c40bc8527145a) (ReplayFast.packedGroup 5 0x1412005c013001a135c27582a107de000c005800d897a004c0018001005e0014003800d025e284406883f70fb60084032852b11021d22009c001148a004c000810900062b2c0d28129015e00544fd852f045a004402987db0125005600181a50017002c00040138002000c571824b0ec614940d2812902e6022a001c00100e60004015801306ee007400f84bd002e00546068a45007a2fa422289fb0356000c00d845909aa025200dc027005a0074099829d029a08b406c81d90169005e4698012802b004c000802b06ee009c016801d003e12f400a82a109ae0754099809508fe05f4041848701790056035801d000200ac0098377002e009c00f847f03aa2c3c164895f002a020c1b880350a0e0cac25489df057e01642418030802b007c013847f002a257c16480010056004c0628377003a075458784bd17ee0f5c1c98017005a049c02880b101760c4406f82bf049a016423e822b0a0e006c018c0a9019d005e009802b004e00b400e801f13ba175c1c681ab00620a74035801f0026009c016802b13ba0e3400e85d7010600cc03b401380020314015801d003e12f409a8065002e11fc23e8bcd00720dbc1b68033006e004a01cc01708fe11f400e8bcd004e18a200bc001018a04d403283610072009c00e801f097a18a426b8a590796005a01cc001018a04d40328027003a1f4c1b087630c5100b60d28004804f2d0400ec0270212000401680071586009c22280c909b2075c3df801d09b60c3c55c81a502ea2dfc01e8c0d003e27ec116895f05920afc05680390df5009e013802d8a5e0242013c00707ee001c02e802700022bd43ed895f059220342138922804f11fc0484005800a0ba40028001018a2c6c546802d005d0016002852f005e2a3409980c0802f11ec2824005800200141528040800b00bc5468086800326e40004003802e039c2464001807e19540008b01000a0372000c001004e14bc052803f153a061406d805f01aa010c01286930005010e08f8b92804f135c052805f097a00fc1ba83cb01ae29cc021825d008a26f4230845f17c60152000c0270c0602945808027000200fa013c03f014a009c58086f4804f029402f84bd004e00fc5be84db13ee012c5f8824d072e01240c28085011d012601f8049014a009c0258397071e2a041cd814d015e001c0c183ad06c2257c04087bd084217aa025c0a5015e0182024c0a500be12f412d810a807f0294025803f00be193c1308005009201560c28b01018601ea024c05f04b612f40c280db16020274038810b0a5d00fe5848079021200144fd803f06ea012426b806900be0dd426b85cb097a257c3a6814d0af6)) (q (ReplayFast.packedGroup 4 0x4c000805f000a001c017828900ae00640c880b900ea02fa001c0130002017c5a080048003003400180af00160a8400081290026002429780d7009e2c1c1fb86c88017000c0008013001a02bc004852f024a0534005801502fa003c1db8ab3002d003e00a8a9d000200340be839b0006004c05780090a5e008c01d8129029a092c25e8255074e0e342e0800f0036120c0088b93015626cc04688cc803720e43ed8910802b0024000801300060034057852f0076008c0c5801507521bcc0344015801a000c0578013001214bc000803b0316036c001800102520fdc3ed80248017000c0008013001a02bc004852f0076053412584bd001600540c5809d0906004c29780178d76016a00ac00b047a08fc0008003001a04a40be8089002a0fdc0364015821a0f24023400b801200040098003001a02bc297803b024a092c25e8a09045205f403f800b074e00540e78062802b14bc4e6810d008d002e1db8a03016500260018001001a049412584bd0026002401182a50016056c070809907962fdc04f823f0339002e0068003015e0a84000812901410026001824b0ec6003400182a10016172c0098009090a13e41c3841c8013000c0068013001600241508001025200541fb841c802b000c00580968013000c25e80290006002425e80010b82) (ReplayFast.packedGroup 0 0x1340008b7b0006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16522 : (runProg 6 (evenMask 217) (s16522,get4 s16522 0) p16522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h47 h64 h74 h78 h91 h96 h106 h111 h112 h118 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u118 (R u117 Z2737 117) 118)
  have u113 := (R u118 (R u117 Z2738 117) 118)
  have u125 := (R u118 (R u117 Z2739 117) 118)
  have u101 := (R u118 (R u117 Z2740 117) 118)
  have u85 := (R u118 (R u117 Z2741 117) 118)
  have u54 := (R u118 Z2753 118)
  have u114 := (R u120 (R u118 (R u117 Z2780 117) 118) 120)
  have u126 := (R u120 (R u118 (R u117 Z2781 117) 118) 120)
  have u102 := (R u120 (R u118 (R u117 Z2782 117) 118) 120)
  have u86 := (R u120 (R u118 (R u117 Z2783 117) 118) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s16522 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6778 u64 64),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u68 Z1015 68),(R u47 Z2406 47),Z3873⟩,⟨⟨Z316,(R Z7015 u64 64),Z316,Z316⟩,(R Z1420 u32 32),(R u120 (R u118 Z2900 118) 120),(R (R (R Z4835 u32 32) u78 78) u96 96)⟩,⟨⟨(R u74 (R u68 Z574 68) 74),Z7407,(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,Z1790,Z3100,(R (R (R Z5235 u32 32) u96 96) u102 102)⟩,⟨⟨Z745,Z7693,Z745,Z745⟩,(R u121 Z2125 121),Z3566,(R (R (R Z5606 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z6819,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1155,(R u47 Z2458 47),(R (R Z4204 u32 32) u96 96)⟩,⟨⟨(R u4 Z346 4),Z7193,(R u4 Z346 4),(R u4 Z346 4)⟩,Z1473,(R u121 Z2930 121),(R (R Z4939 u32 32) u96 96)⟩,⟨⟨Z637,Z7448,Z637,Z637⟩,(R u4 Z1834 4),Z3244,(R (R Z5341 u32 32) u96 96)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z7753 u64 64),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,(R u47 Z2196 47),Z3633,(R (R (R Z5635 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z6874,(R u4 Z156 4),(R u4 Z156 4)⟩,(R (R Z1229 u86 86) u96 96),Z2639,(R (R (R Z4464 u32 32) u96 96) u126 126)⟩,⟨⟨(R u1 Z398 1),Z7259,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1518,(R u57 Z3000 57),(R Z5022 u112 112)⟩,⟨⟨Z662,Z7507,Z662,Z662⟩,(R u53 Z1881 53),Z3359,(R (R (R (R Z5437 u32 32) u91 91) u96 96) u114 114)⟩,⟨⟨(R (R (R Z913 u66 66) u86 86) u114 114),(R Z7839 u64 64),(R (R (R Z913 u66 66) u86 86) u114 114),(R (R (R Z913 u66 66) u86 86) u114 114)⟩,Z2248,Z3730,(R Z5723 u126 126)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6940,(R u65 Z202 65),(R u65 Z202 65)⟩,(R u74 Z1326 74),(R u120 Z2710 120),(R (R (R Z4771 u32 32) u78 78) u96 96)⟩,⟨⟨Z515,Z7339,Z515,Z515⟩,Z1595,Z3052,(R (R (R Z5124 u32 32) u86 86) u96 96)⟩,⟨⟨Z716,(R Z7629 u64 64),Z716,Z716⟩,(R (R (R Z2027 u101 101) u111 111) u119 119),Z3456,(R (R (R Z5519 u32 32) u96 96) u126 126)⟩,⟨(R u4 Z976 4),Z2350,Z3789,(R (R Z5845 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z6783,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u53 Z1038 53),(R u47 Z2411 47),Z3877⟩,⟨⟨Z327,(R Z7033 u64 64),Z327,Z327⟩,(R (R Z1442 u91 91) u96 96),(R u120 Z2904 120),(R (R (R Z4842 u78 78) u102 102) u112 112)⟩,⟨⟨(R u74 (R u68 Z583 68) 74),Z7424,(R u74 (R u68 Z583 68) 74),(R u74 (R u68 Z583 68) 74)⟩,Z1808,Z3104,(R (R (R Z5240 u32 32) u96 96) u112 112)⟩,⟨⟨(R Z755 u111 111),(R Z7722 u64 64),(R Z755 u111 111),(R Z755 u111 111)⟩,(R u106 (R u74 Z2171 74) 106),Z3582,(R (R (R Z5619 u32 32) u96 96) u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z6835,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R (R Z1177 u85 85) u119 119),Z2465,(R Z4359 u91 91)⟩,⟨⟨(R u4 Z353 4),Z7217,(R u4 Z353 4),(R u4 Z353 4)⟩,(R (R Z1495 u85 85) u125 125),(R u121 Z2938 121),(R (R Z4980 u32 32) u96 96)⟩,⟨⟨Z641,(R Z7460 u64 64),Z641,Z641⟩,(R u68 Z1848 68),(R (R (R Z3261 u111 111) u119 119) u125 125),(R (R Z5349 u32 32) u96 96)⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z7759,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,Z2219,Z3644,(R (R Z5644 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z6901,(R u68 Z161 68),(R u68 Z161 68)⟩,(R u57 Z1248 57),(R (R Z2661 u113 113) u119 119),Z4543⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z7277 u64 64),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R (R (R (R Z1550 u78 78) u86 86) u96 96) u126 126),(R u57 Z3010 57),(R Z5041 u112 112)⟩,⟨⟨Z672,(R Z7530 u64 64),Z672,Z672⟩,Z1942,Z3380,(R (R (R Z5442 u32 32) u91 91) u96 96)⟩,⟨Z935,(R u106 Z2270 106),Z3738,Z5731⟩⟩,⟨⟨⟨Z248,(R Z6958 u64 64),Z248,Z248⟩,Z1346,(R u53 Z2732 53),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96)⟩,⟨⟨Z532,Z7356,Z532,Z532⟩,(R (R Z1602 u91 91) u96 96),(R Z3075 u64 64),(R (R Z5158 u86 86) u112 112)⟩,⟨⟨(R u47 Z721 47),Z7648,(R u47 Z721 47),(R u47 Z721 47)⟩,Z2032,Z3472,(R (R Z5570 u112 112) u126 126)⟩,⟨(R u4 Z984 4),Z2357,Z3808,(R Z6730 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6792 u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1093,(R u47 Z2415 47),Z3881⟩,⟨⟨Z332,Z7177,Z332,Z332⟩,(R Z1446 u96 96),(R u57 Z2916 57),(R Z4868 u78 78)⟩,⟨⟨(R u68 Z590 68),Z7432,(R u68 Z590 68),(R u68 Z590 68)⟩,Z1816,(R u57 (R u53 Z3123 53) 57),(R (R Z5246 u32 32) u96 96)⟩,⟨⟨Z762,Z7736,Z762,Z762⟩,(R u106 (R u74 Z2178 74) 106),Z3589,(R (R Z5624 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z6843,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1182,(R Z2480 u64 64),Z4380⟩,⟨⟨(R u68 Z367 68),Z7238,(R u68 Z367 68),(R u68 Z367 68)⟩,Z1500,(R u57 Z2948 57),(R (R (R Z4985 u32 32) u96 96) u114 114)⟩,⟨⟨(R Z648 u78 78),Z7474,(R Z648 u78 78),(R Z648 u78 78)⟩,(R u68 Z1857 68),Z3331,(R (R (R Z5418 u32 32) u91 91) u96 96)⟩,⟨⟨(R u65 Z840 65),(R Z7790 u64 64),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2230,Z3675,(R (R (R Z5652 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z6912,(R u68 Z170 68),(R u68 Z170 68)⟩,(R u121 Z1279 121),Z2668,(R Z4683 u114 114)⟩,⟨⟨(R u65 Z430 65),Z7296,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1565,(R u57 Z3014 57),(R (R (R Z5102 u32 32) u86 86) u96 96)⟩,⟨⟨Z707,Z7578,Z707,Z707⟩,(R u47 Z1979 47),Z3386,(R (R (R Z5509 u32 32) u96 96) u102 102)⟩,⟨Z956,(R u47 Z2299 47),Z3753,(R Z5794 u126 126)⟩⟩,⟨⟨⟨(R (R (R Z277 u66 66) u86 86) u102 102),(R Z6981 u64 64),(R (R (R Z277 u66 66) u86 86) u102 102),(R (R (R Z277 u66 66) u86 86) u102 102)⟩,Z1363,(R u53 Z2818 53),(R (R (R Z4813 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z544 u91 91),Z7373,(R Z544 u91 91),(R Z544 u91 91)⟩,(R u65 Z1689 65),Z3088,(R (R (R Z5176 u86 86) u112 112) u126 126)⟩,⟨⟨Z732,(R Z7659 u64 64),Z732,Z732⟩,(R (R Z2078 u102 102) u112 112),Z3503,(R (R (R Z5593 u32 32) u96 96) u102 102)⟩,⟨(R u68 Z999 68),Z2364,Z3837,(R Z6763 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6808,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1135,(R u47 Z2421 47),(R (R (R Z4000 u32 32) u78 78) u96 96)⟩,⟨⟨(R u4 Z339 4),(R Z7187 u64 64),(R u4 Z339 4),(R u4 Z339 4)⟩,Z1469,(R u57 Z2926 57),(R Z4882 u78 78)⟩,⟨⟨Z609,Z7440,Z609,Z609⟩,(R u4 Z1827 4),(R (R Z3182 u54 54) u64 64),(R (R Z5320 u91 91) u112 112)⟩,⟨⟨Z780,Z7744,Z780,Z780⟩,(R u106 Z2183 106),Z3595,(R (R (R Z5630 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z6862 u64 64),(R u4 Z144 4),(R u4 Z144 4)⟩,(R (R Z1207 u32 32) u56 56),Z2613,(R (R Z4440 u32 32) u96 96)⟩,⟨⟨(R u68 Z378 68),Z7250,(R u68 Z378 68),(R u68 Z378 68)⟩,Z1508,(R u121 (R u106 Z2975 106) 121),(R (R Z4990 u32 32) u96 96)⟩,⟨⟨Z655,(R Z7482 u64 64),Z655,Z655⟩,(R u68 Z1863 68),Z3352,(R (R (R Z5432 u32 32) u91 91) u96 96)⟩,⟨⟨Z885,(R Z7822 u64 64),Z885,Z885⟩,(R Z2238 u111 111),Z3696,(R (R (R Z5691 u102 102) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),Z6923,(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,(R u74 Z1317 74),(R u120 Z2697 120),(R (R Z4744 u78 78) u112 112)⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u78 78),(R Z7306 u64 64),(R (R u74 (R Z487 u66 66) 74) u78 78),(R (R u74 (R Z487 u66 66) 74) u78 78)⟩,Z1571,(R u121 Z3036 121),(R (R (R Z5119 u32 32) u86 86) u96 96)⟩,⟨⟨(R u47 Z712 47),(R Z7596 u64 64),(R u47 Z712 47),(R u47 Z712 47)⟩,(R u47 Z1986 47),Z3427,(R (R (R Z5514 u32 32) u96 96) u112 112)⟩,⟨(R Z968 u91 91),(R (R Z2344 u111 111) u125 125),Z3762,(R Z5816 u126 126)⟩⟩,⟨⟨⟨Z302,Z6997,Z302,Z302⟩,Z1398,(R u53 Z2822 53),(R (R (R Z4829 u32 32) u78 78) u96 96)⟩,⟨⟨(R u4 Z555 4),Z7393,(R u4 Z555 4),(R u4 Z555 4)⟩,Z1735,Z3095,(R (R (R Z5209 u32 32) u91 91) u96 96)⟩,⟨⟨Z737,(R Z7681 u64 64),Z737,Z737⟩,(R u121 (R u106 Z2117 106) 121),Z3540,(R (R Z5599 u32 32) u96 96)⟩,⟨(R u68 Z1008 68),(R u47 Z2402 47),Z3860,Z6769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6779,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u68 Z1016 68),(R u47 Z2407 47),Z3874⟩,⟨⟨Z317,(R Z7021 u64 64),Z317,Z317⟩,Z1435,(R u120 (R u118 Z2901 118) 120),(R (R (R (R Z4836 u32 32) u78 78) u96 96) u126 126)⟩,⟨⟨(R u68 Z577 68),(R Z7410 u64 64),(R u68 Z577 68),(R u68 Z577 68)⟩,Z1799,Z3101,(R (R Z5236 u32 32) u96 96)⟩,⟨⟨Z748,(R Z7696 u64 64),Z748,Z748⟩,(R u121 Z2126 121),Z3574,(R (R Z5607 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z6824,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1161,(R u47 Z2459 47),(R (R (R Z4320 u32 32) u91 91) u96 96)⟩,⟨⟨(R u4 Z347 4),Z7197,(R u4 Z347 4),(R u4 Z347 4)⟩,Z1474,(R u121 Z2933 121),(R (R (R Z4953 u32 32) u91 91) u96 96)⟩,⟨⟨Z638,Z7449,Z638,Z638⟩,(R u4 Z1836 4),(R (R (R Z3258 u111 111) u119 119) u125 125),(R (R Z5343 u32 32) u96 96)⟩,⟨⟨(R (R Z806 u78 78) u112 112),Z7754,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,Z2198,Z3635,(R (R (R (R Z5636 u32 32) u96 96) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z6877 u64 64),(R u4 Z157 4),(R u4 Z157 4)⟩,Z1235,Z2649,(R (R Z4468 u32 32) u96 96)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z7260,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1519,(R u57 Z3001 57),Z5028⟩,⟨⟨Z666,(R Z7511 u64 64),Z666,Z666⟩,Z1935,Z3372,(R (R (R Z5438 u32 32) u91 91) u96 96)⟩,⟨⟨(R (R Z914 u66 66) u114 114),(R Z7845 u64 64),(R (R Z914 u66 66) u114 114),(R (R Z914 u66 66) u114 114)⟩,(R Z2264 u42 42),Z3732,Z5724⟩⟩,⟨⟨⟨(R u65 Z206 65),Z6941,(R u65 Z206 65),(R u65 Z206 65)⟩,(R u74 Z1328 74),(R Z2716 u114 114),(R (R Z4784 u78 78) u91 91)⟩,⟨⟨Z517,(R Z7342 u64 64),Z517,Z517⟩,Z1599,Z3072,(R (R (R (R Z5125 u32 32) u86 86) u96 96) u126 126)⟩,⟨⟨Z717,(R Z7642 u64 64),Z717,Z717⟩,(R (R Z2028 u111 111) u119 119),Z3469,(R (R Z5520 u32 32) u96 96)⟩,⟨(R u4 Z978 4),Z2351,Z3799,(R (R Z5852 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z6784,(R u1 Z13 1),(R u1 Z13 1)⟩,Z1087,(R u47 Z2412 47),Z3878⟩,⟨⟨Z328,(R Z7036 u64 64),Z328,Z328⟩,(R (R Z1443 u91 91) u96 96),(R u120 Z2905 120),(R (R Z4848 u78 78) u102 102)⟩,⟨⟨(R u74 (R u68 Z586 68) 74),Z7426,(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,Z1813,(R u57 (R u53 Z3110 53) 57),(R (R Z5242 u32 32) u96 96)⟩,⟨⟨(R Z756 u111 111),(R Z7729 u64 64),(R Z756 u111 111),(R Z756 u111 111)⟩,(R u106 Z2173 106),Z3583,(R (R Z5620 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z6838 u64 64),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R (R Z1178 u85 85) u119 119),Z2467,(R (R Z4369 u32 32) u96 96)⟩,⟨⟨(R u68 Z361 68),Z7221,(R u68 Z361 68),(R u68 Z361 68)⟩,(R (R Z1497 u85 85) u125 125),(R u121 Z2944 121),(R (R Z4982 u32 32) u96 96)⟩,⟨⟨Z644,(R Z7467 u64 64),Z644,Z644⟩,(R u68 Z1851 68),(R (R (R Z3263 u111 111) u119 119) u125 125),(R (R (R Z5350 u32 32) u96 96) u126 126)⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z7762 u64 64),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,Z2223,Z3645,(R (R (R Z5645 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z6902,(R u68 Z163 68),(R u68 Z163 68)⟩,(R u121 Z1268 121),(R (R Z2662 u113 113) u119 119),Z4544⟩,⟨⟨(R u65 Z424 65),(R Z7282 u64 64),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R (R Z1552 u78 78) u86 86) u96 96) u126 126),(R u57 Z3011 57),(R (R (R Z5060 u32 32) u86 86) u96 96)⟩,⟨⟨Z676,(R Z7563 u64 64),Z676,Z676⟩,(R Z1945 u54 54),Z3382,(R Z5455 u91 91)⟩,⟨Z938,(R u106 Z2271 106),Z3741,(R (R Z5736 u112 112) u126 126)⟩⟩,⟨⟨⟨Z249,Z6961,Z249,Z249⟩,Z1347,(R u53 Z2735 53),(R (R Z4808 u78 78) u91 91)⟩,⟨⟨(R Z540 u91 91),Z7358,(R Z540 u91 91),(R Z540 u91 91)⟩,(R (R Z1604 u91 91) u96 96),Z3084,(R Z5164 u86 86)⟩,⟨⟨(R u47 Z723 47),(R Z7651 u64 64),(R u47 Z723 47),(R u47 Z723 47)⟩,Z2052,Z3489,(R (R (R Z5589 u32 32) u96 96) u102 102)⟩,⟨(R u4 Z986 4),Z2358,Z3809,Z6751⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6801,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1100 u54 54),(R u47 Z2417 47),Z3882⟩,⟨⟨Z333,Z7178,Z333,Z333⟩,Z1447,(R u57 Z2918 57),(R (R Z4869 u78 78) u112 112)⟩,⟨⟨(R u68 Z592 68),(R Z7433 u64 64),(R u68 Z592 68),(R u68 Z592 68)⟩,Z1818,(R (R Z3179 u54 54) u64 64),(R Z5285 u112 112)⟩,⟨⟨Z771,Z7737,Z771,Z771⟩,(R u106 (R u74 Z2180 74) 106),Z3591,(R (R (R Z5625 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z6844,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,Z1183,(R u57 (R u53 Z2512 53) 57),(R Z4396 u112 112)⟩,⟨⟨(R u68 Z371 68),Z7242,(R u68 Z371 68),(R u68 Z371 68)⟩,Z1505,(R u57 Z2950 57),(R (R Z4986 u32 32) u96 96)⟩,⟨⟨(R Z649 u78 78),Z7475,(R Z649 u78 78),(R Z649 u78 78)⟩,(R u68 Z1859 68),Z3337,(R Z5423 u91 91)⟩,⟨⟨(R u65 Z851 65),(R Z7793 u64 64),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2235,Z3677,(R (R Z5673 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z6913,(R u68 Z171 68),(R u68 Z171 68)⟩,(R Z1282 u91 91),Z2674,Z4699⟩,⟨⟨(R u65 Z431 65),Z7297,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1566,(R u121 Z3026 121),(R (R (R (R Z5115 u32 32) u86 86) u96 96) u102 102)⟩,⟨⟨Z708,Z7582,Z708,Z708⟩,(R u47 Z1982 47),Z3390,(R (R Z5510 u32 32) u96 96)⟩,⟨(R Z964 u91 91),Z2320,Z3754,Z5795⟩⟩,⟨⟨⟨(R (R (R (R Z279 u66 66) u78 78) u86 86) u102 102),Z6982,(R (R (R (R Z279 u66 66) u78 78) u86 86) u102 102),(R (R (R (R Z279 u66 66) u78 78) u86 86) u102 102)⟩,Z1365,(R u53 Z2819 53),(R Z4818 u78 78)⟩,⟨⟨(R Z545 u91 91),Z7379,(R Z545 u91 91),(R Z545 u91 91)⟩,(R u65 Z1700 65),Z3091,(R (R Z5177 u86 86) u112 112)⟩,⟨⟨Z733,(R Z7666 u64 64),Z733,Z733⟩,(R u57 Z2095 57),Z3505,(R (R (R Z5595 u32 32) u96 96) u102 102)⟩,⟨(R u68 Z1002 68),Z2368,Z3854,Z6764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6809,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1136,(R u47 Z2423 47),(R (R Z4072 u32 32) u96 96)⟩,⟨⟨(R u4 Z340 4),Z7189,(R u4 Z340 4),(R u4 Z340 4)⟩,Z1470,(R u57 Z2927 57),(R (R Z4888 u78 78) u112 112)⟩,⟨⟨Z621,(R Z7443 u64 64),Z621,Z621⟩,(R u4 Z1828 4),(R Z3183 u54 54),(R (R Z5327 u32 32) u96 96)⟩,⟨⟨(R Z781 u32 32),(R Z7747 u64 64),(R Z781 u32 32),(R Z781 u32 32)⟩,Z2189,Z3596,(R (R Z5631 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z6865,(R u4 Z145 4),(R u4 Z145 4)⟩,(R (R Z1208 u32 32) u56 56),Z2623,(R (R (R Z4444 u32 32) u96 96) u112 112)⟩,⟨⟨(R u68 Z379 68),Z7252,(R u68 Z379 68),(R u68 Z379 68)⟩,Z1509,(R u121 Z2976 121),Z5003⟩,⟨⟨Z656,Z7484,Z656,Z656⟩,(R u68 Z1864 68),Z3353,(R (R (R Z5434 u32 32) u91 91) u96 96)⟩,⟨⟨Z887,(R Z7829 u64 64),Z887,Z887⟩,(R Z2240 u111 111),Z3725,(R (R Z5692 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z6936,(R u1 Z176 1),(R u1 Z176 1)⟩,(R u74 Z1320 74),Z2700,(R (R (R Z4753 u78 78) u86 86) u91 91)⟩,⟨⟨Z493,Z7316,Z493,Z493⟩,Z1572,(R u121 Z3037 121),(R (R (R (R Z5120 u32 32) u86 86) u96 96) u112 112)⟩,⟨⟨Z713,Z7599,Z713,Z713⟩,(R u47 Z1995 47),Z3428,(R (R (R Z5515 u32 32) u96 96) u114 114)⟩,⟨(R Z969 u91 91),(R (R (R Z2345 u101 101) u111 111) u125 125),Z3763,(R (R Z5821 u112 112) u126 126)⟩⟩,⟨⟨⟨Z303,(R Z7000 u64 64),Z303,Z303⟩,Z1404,(R u120 (R u118 Z2896 118) 120),(R (R (R Z4830 u32 32) u78 78) u96 96)⟩,⟨⟨(R u4 Z563 4),(R Z7394 u64 64),(R u4 Z563 4),(R u4 Z563 4)⟩,(R (R (R Z1761 u66 66) u102 102) u114 114),Z3096,(R Z5213 u91 91)⟩,⟨⟨Z739,(R Z7684 u64 64),Z739,Z739⟩,(R u121 (R u106 Z2119 106) 121),Z3545,(R (R Z5600 u32 32) u96 96)⟩,⟨(R u68 Z1010 68),(R u47 Z2403 47),Z3861,Z6770⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6781,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u53 Z1027 53),(R u47 Z2408 47),Z3875⟩,⟨⟨Z322,(R Z7026 u64 64),Z322,Z322⟩,Z1436,(R u120 Z2902 120),(R (R (R Z4837 u32 32) u78 78) u96 96)⟩,⟨⟨(R u68 Z580 68),Z7414,(R u68 Z580 68),(R u68 Z580 68)⟩,Z1802,Z3102,(R (R Z5238 u32 32) u96 96)⟩,⟨⟨(R Z753 u111 111),Z7699,(R Z753 u111 111),(R Z753 u111 111)⟩,(R u106 (R u74 Z2166 74) 106),Z3575,(R (R Z5617 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z6825,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1163,(R u47 Z2461 47),(R Z4328 u91 91)⟩,⟨⟨(R u4 Z351 4),Z7198,(R u4 Z351 4),(R u4 Z351 4)⟩,Z1476,(R u121 Z2934 121),(R (R Z4966 u32 32) u96 96)⟩,⟨⟨Z639,(R Z7452 u64 64),Z639,Z639⟩,(R u4 Z1837 4),(R (R Z3259 u119 119) u125 125),(R (R Z5344 u32 32) u96 96)⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),Z7755,(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,(R u47 Z2207 47),Z3641,(R (R (R Z5637 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z6879,(R u4 Z158 4),(R u4 Z158 4)⟩,(R u57 Z1239 57),Z2659,Z4520⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z7261,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1520,(R u57 Z3002 57),(R Z5029 u112 112)⟩,⟨⟨Z667,Z7522,Z667,Z667⟩,Z1937,Z3373,(R (R (R Z5440 u32 32) u91 91) u96 96)⟩,⟨⟨(R (R (R Z916 u66 66) u86 86) u114 114),(R Z7851 u64 64),(R (R (R Z916 u66 66) u86 86) u114 114),(R (R (R Z916 u66 66) u86 86) u114 114)⟩,Z2267,Z3733,(R Z5725 u112 112)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6942,(R u65 Z212 65),(R u65 Z212 65)⟩,(R u74 Z1331 74),(R u53 Z2729 53),(R (R (R Z4786 u32 32) u78 78) u96 96)⟩,⟨⟨Z518,Z7349,Z518,Z518⟩,(R (R Z1600 u91 91) u96 96),(R Z3073 u64 64),(R (R (R Z5126 u32 32) u86 86) u96 96)⟩,⟨⟨(R u47 Z718 47),Z7643,(R u47 Z718 47),(R u47 Z718 47)⟩,(R (R (R Z2029 u101 101) u111 111) u119 119),Z3470,Z5533⟩,⟨(R u4 Z980 4),Z2352,Z3801,(R Z6489 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z6787,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1088,(R u47 Z2413 47),Z3879⟩,⟨⟨Z329,Z7173,Z329,Z329⟩,(R Z1444 u91 91),(R u120 (R Z2910 u119 119) 120),(R (R Z4852 u78 78) u112 112)⟩,⟨⟨(R u74 (R u68 Z587 68) 74),Z7429,(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,Z1814,(R u57 (R u53 Z3116 53) 57),(R (R Z5244 u32 32) u96 96)⟩,⟨⟨(R Z757 u111 111),Z7733,(R Z757 u111 111),(R Z757 u111 111)⟩,(R u106 (R u74 Z2175 74) 106),Z3585,(R (R Z5622 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z6839,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R (R Z1179 u85 85) u119 119),Z2469,(R (R Z4371 u32 32) u96 96)⟩,⟨⟨(R u68 Z365 68),(R Z7226 u64 64),(R u68 Z365 68),(R u68 Z365 68)⟩,(R (R Z1498 u85 85) u125 125),(R (R u121 (R Z2945 u113 113) 121) u125 125),(R (R Z4983 u32 32) u96 96)⟩,⟨⟨(R Z646 u78 78),Z7468,(R Z646 u78 78),(R Z646 u78 78)⟩,(R u68 Z1853 68),(R u120 Z3295 120),(R (R Z5351 u32 32) u96 96)⟩,⟨⟨Z811,(R Z7765 u64 64),Z811,Z811⟩,Z2224,Z3647,(R (R (R Z5650 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z6907,(R u68 Z168 68),(R u68 Z168 68)⟩,(R u121 Z1270 121),(R (R Z2665 u113 113) u119 119),(R Z4663 u112 112)⟩,⟨⟨(R u65 Z427 65),(R Z7289 u64 64),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1553,(R u57 Z3012 57),(R (R (R Z5075 u32 32) u86 86) u96 96)⟩,⟨⟨Z705,Z7568,Z705,Z705⟩,(R Z1948 u54 54),Z3384,(R (R Z5481 u91 91) u112 112)⟩,⟨Z940,(R u106 Z2284 106),Z3749,(R Z5737 u112 112)⟩⟩,⟨⟨⟨Z250,(R Z6970 u64 64),Z250,Z250⟩,Z1349,(R (R u53 Z2736 53) u54 54),(R (R (R Z4811 u78 78) u91 91) u126 126)⟩,⟨⟨Z541,(R Z7361 u64 64),Z541,Z541⟩,Z1659,Z3085,(R (R Z5165 u86 86) u112 112)⟩,⟨⟨(R u47 Z724 47),Z7654,(R u47 Z724 47),(R u47 Z724 47)⟩,(R u120 Z2062 120),Z3498,(R (R (R Z5590 u32 32) u96 96) u102 102)⟩,⟨(R u4 Z987 4),Z2362,Z3823,Z6755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6802,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1129,(R u47 Z2418 47),Z3883⟩,⟨⟨Z334,Z7179,Z334,Z334⟩,Z1450,(R u57 Z2920 57),(R Z4875 u78 78)⟩,⟨⟨Z599,Z7434,Z599,Z599⟩,(R u4 Z1822 4),(R (R Z3180 u54 54) u64 64),(R (R Z5296 u112 112) u126 126)⟩,⟨⟨Z773,Z7739,Z773,Z773⟩,(R u106 (R u74 Z2181 74) 106),Z3593,(R (R Z5627 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z6847 u64 64),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,Z1185,(R u57 (R u53 Z2518 53) 57),Z4411⟩,⟨⟨(R u68 Z373 68),Z7243,(R u68 Z373 68),(R u68 Z373 68)⟩,Z1506,(R u57 Z2951 57),(R (R Z4988 u32 32) u96 96)⟩,⟨⟨(R Z650 u78 78),(R Z7478 u64 64),(R Z650 u78 78),(R Z650 u78 78)⟩,(R u68 Z1860 68),Z3341,(R (R Z5424 u91 91) u112 112)⟩,⟨⟨(R (R Z859 u85 85) u113 113),(R Z7807 u64 64),(R (R Z859 u85 85) u113 113),(R (R Z859 u85 85) u113 113)⟩,(R Z2236 u111 111),Z3689,(R (R Z5680 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z6916 u64 64),(R u68 Z172 68),(R u68 Z172 68)⟩,Z1288,Z2675,Z4727⟩,⟨⟨(R u106 (R u74 Z476 74) 106),Z7298,(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,Z1568,(R u121 Z3027 121),(R (R (R Z5116 u32 32) u86 86) u96 96)⟩,⟨⟨(R u47 Z709 47),Z7588,(R u47 Z709 47),(R u47 Z709 47)⟩,Z1984,Z3422,(R (R Z5512 u32 32) u96 96)⟩,⟨Z966,Z2328,Z3756,(R (R Z5800 u112 112) u126 126)⟩⟩,⟨⟨⟨(R (R (R (R Z280 u66 66) u78 78) u86 86) u102 102),(R Z6991 u64 64),(R (R (R (R Z280 u66 66) u78 78) u86 86) u102 102),(R (R (R (R Z280 u66 66) u78 78) u86 86) u102 102)⟩,Z1367,(R u53 Z2820 53),(R (R (R (R Z4826 u32 32) u78 78) u96 96) u102 102)⟩,⟨⟨(R u4 Z551 4),Z7384,(R u4 Z551 4),(R u4 Z551 4)⟩,(R (R Z1706 u101 101) u113 113),Z3093,(R (R Z5195 u32 32) u96 96)⟩,⟨⟨Z734,(R Z7672 u64 64),Z734,Z734⟩,(R u121 (R u106 Z2112 106) 121),Z3527,(R (R (R (R Z5596 u32 32) u96 96) u102 102) u126 126)⟩,⟨(R u68 Z1004 68),Z2372,Z3858,Z6767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6814,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1137,(R u47 Z2455 47),Z4080⟩,⟨⟨(R u4 Z341 4),Z7191,(R u4 Z341 4),(R u4 Z341 4)⟩,Z1471,(R u57 Z2928 57),(R (R Z4903 u78 78) u126 126)⟩,⟨⟨Z622,Z7444,Z622,Z622⟩,(R u4 Z1831 4),Z3211,(R Z5333 u112 112)⟩,⟨⟨(R Z782 u32 32),Z7749,(R Z782 u32 32),(R Z782 u32 32)⟩,Z2191,Z3613,(R (R (R (R Z5632 u32 32) u96 96) u112 112) u114 114)⟩⟩,⟨⟨⟨(R u4 Z147 4),Z6870,(R u4 Z147 4),(R u4 Z147 4)⟩,(R u120 Z1215 120),Z2634,(R (R Z4459 u32 32) u96 96)⟩,⟨⟨Z384,Z7253,Z384,Z384⟩,Z1510,(R u121 (R u106 Z2982 106) 121),(R Z5005 u112 112)⟩,⟨⟨Z660,(R Z7485 u64 64),Z660,Z660⟩,(R u53 Z1874 53),Z3355,(R (R (R Z5435 u32 32) u91 91) u96 96)⟩,⟨⟨Z892,Z7833,Z892,Z892⟩,(R Z2241 u111 111),Z3727,Z5717⟩⟩,⟨⟨⟨(R u1 Z180 1),Z6937,(R u1 Z180 1),(R u1 Z180 1)⟩,(R u74 Z1322 74),Z2701,(R (R (R (R Z4755 u32 32) u78 78) u86 86) u96 96)⟩,⟨⟨Z512,Z7323,Z512,Z512⟩,Z1593,(R u121 Z3039 121),(R (R (R (R Z5121 u32 32) u86 86) u96 96) u114 114)⟩,⟨⟨(R u47 Z714 47),Z7600,(R u47 Z714 47),(R u47 Z714 47)⟩,Z2010,Z3430,(R (R Z5516 u32 32) u96 96)⟩,⟨Z970,(R (R (R Z2347 u101 101) u111 111) u125 125),Z3784,(R Z5822 u112 112)⟩⟩,⟨⟨⟨Z306,Z7003,Z306,Z306⟩,(R Z1415 u32 32),(R u120 (R u118 Z2897 118) 120),(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112)⟩,⟨⟨(R u4 Z564 4),Z7399,(R u4 Z564 4),(R u4 Z564 4)⟩,Z1765,Z3097,(R (R Z5215 u91 91) u112 112)⟩,⟨⟨Z742,(R Z7687 u64 64),Z742,Z742⟩,(R u121 Z2121 121),Z3548,(R (R (R Z5601 u32 32) u96 96) u112 112)⟩,⟨(R u68 Z1012 68),(R u47 Z2404 47),Z3866,Z6775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6782,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u53 Z1032 53),(R u47 Z2409 47),Z3876⟩,⟨⟨Z323,(R Z7030 u64 64),Z323,Z323⟩,(R (R Z1441 u91 91) u96 96),(R u120 Z2903 120),(R (R Z4841 u78 78) u102 102)⟩,⟨⟨(R u68 Z581 68),(R Z7422 u64 64),(R u68 Z581 68),(R u68 Z581 68)⟩,Z1803,Z3103,(R (R Z5239 u32 32) u96 96)⟩,⟨⟨(R Z754 u111 111),Z7700,(R Z754 u111 111),(R Z754 u111 111)⟩,(R u106 (R u74 Z2169 74) 106),Z3581,(R (R (R Z5618 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z6828 u64 64),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1172,(R u47 Z2463 47),(R (R Z4344 u91 91) u112 112)⟩,⟨⟨(R u4 Z352 4),(R Z7201 u64 64),(R u4 Z352 4),(R u4 Z352 4)⟩,Z1485,(R u121 Z2937 121),(R (R (R Z4979 u32 32) u96 96) u102 102)⟩,⟨⟨Z640,Z7457,Z640,Z640⟩,(R u4 Z1838 4),(R (R Z3260 u111 111) u125 125),(R (R (R Z5345 u32 32) u96 96) u112 112)⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z7758 u64 64),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,Z2217,Z3642,(R (R (R (R Z5641 u32 32) u96 96) u114 114) u126 126)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z6880 u64 64),(R u68 Z160 68),(R u68 Z160 68)⟩,(R u57 Z1242 57),(R (R Z2660 u113 113) u119 119),(R Z4528 u112 112)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z7264 u64 64),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,(R (R (R Z1549 u78 78) u96 96) u126 126),(R u57 Z3003 57),Z5035⟩,⟨⟨Z668,Z7526,Z668,Z668⟩,Z1939,Z3375,(R (R (R (R Z5441 u32 32) u91 91) u96 96) u126 126)⟩,⟨Z917,(R Z2268 u42 42),Z3737,(R Z5730 u126 126)⟩⟩,⟨⟨⟨(R (R Z225 u85 85) u101 101),(R Z6945 u64 64),(R (R Z225 u85 85) u101 101),(R (R Z225 u85 85) u101 101)⟩,Z1336,(R u53 Z2731 53),(R (R Z4799 u78 78) u91 91)⟩,⟨⟨Z526,Z7353,Z526,Z526⟩,(R (R Z1601 u91 91) u96 96),(R Z3074 u64 64),(R Z5157 u86 86)⟩,⟨⟨(R u47 Z720 47),Z7647,(R u47 Z720 47),(R u47 Z720 47)⟩,Z2030,Z3471,(R Z5564 u126 126)⟩,⟨(R u4 Z982 4),Z2356,Z3806,(R Z6491 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6789,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1090,(R u47 Z2414 47),Z3880⟩,⟨⟨Z330,Z7175,Z330,Z330⟩,(R (R Z1445 u91 91) u96 96),(R u57 Z2914 57),(R Z4854 u78 78)⟩,⟨⟨(R u68 Z589 68),Z7430,(R u68 Z589 68),(R u68 Z589 68)⟩,Z1815,(R u57 (R u53 Z3122 53) 57),(R (R (R Z5245 u32 32) u96 96) u126 126)⟩,⟨⟨Z758,Z7735,Z758,Z758⟩,(R u106 (R u74 Z2177 74) 106),Z3586,(R (R (R Z5623 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z6842,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R Z1180 u119 119),Z2472,(R (R Z4372 u32 32) u96 96)⟩,⟨⟨(R u68 Z366 68),(R Z7237 u64 64),(R u68 Z366 68),(R u68 Z366 68)⟩,(R (R Z1499 u85 85) u125 125),(R u57 Z2947 57),(R (R (R Z4984 u32 32) u96 96) u112 112)⟩,⟨⟨(R Z647 u78 78),Z7470,(R Z647 u78 78),(R Z647 u78 78)⟩,(R u68 Z1854 68),(R (R (R Z3313 u96 96) u112 112) u126 126),(R Z5395 u126 126)⟩,⟨⟨(R u1 Z814 1),(R Z7768 u64 64),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2225,Z3651,(R (R Z5651 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z6908,(R u68 Z169 68),(R u68 Z169 68)⟩,(R u121 Z1271 121),Z2666,(R (R Z4668 u112 112) u126 126)⟩,⟨⟨(R u65 Z428 65),Z7295,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1564,(R u57 Z3013 57),(R (R (R (R Z5089 u32 32) u86 86) u91 91) u96 96)⟩,⟨⟨Z706,(R Z7577 u64 64),Z706,Z706⟩,Z1977,Z3385,(R (R (R Z5492 u91 91) u112 112) u126 126)⟩,⟨Z944,(R Z2293 u112 112),Z3750,(R Z5789 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z276 u66 66) u78 78) u102 102),Z6972,(R (R (R Z276 u66 66) u78 78) u102 102),(R (R (R Z276 u66 66) u78 78) u102 102)⟩,Z1358,(R u53 Z2817 53),(R (R Z4812 u78 78) u91 91)⟩,⟨⟨(R Z543 u91 91),Z7366,(R Z543 u91 91),(R Z543 u91 91)⟩,(R u1 Z1663 1),Z3087,(R Z5171 u86 86)⟩,⟨⟨(R u47 Z725 47),Z7655,(R u47 Z725 47),(R u47 Z725 47)⟩,(R u120 Z2066 120),Z3501,(R (R (R (R Z5591 u32 32) u96 96) u102 102) u112 112)⟩,⟨(R u4 Z990 4),Z2363,Z3830,Z6760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6805 u64 64),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1134,(R u47 Z2420 47),Z3886⟩,⟨⟨(R u4 Z335 4),Z7184,(R u4 Z335 4),(R u4 Z335 4)⟩,Z1461,(R u57 Z2922 57),(R (R Z4876 u78 78) u112 112)⟩,⟨⟨Z602,Z7439,Z602,Z602⟩,(R u4 Z1825 4),(R Z3181 u64 64),(R (R (R Z5314 u32 32) u91 91) u96 96)⟩,⟨⟨(R Z779 u32 32),(R Z7740 u64 64),(R Z779 u32 32),(R Z779 u32 32)⟩,(R u106 (R u74 Z2182 74) 106),Z3594,(R (R Z5629 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z6852,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R Z1203 u32 32),Z2576,(R (R Z4436 u32 32) u96 96)⟩,⟨⟨(R u68 Z377 68),Z7248,(R u68 Z377 68),(R u68 Z377 68)⟩,Z1507,(R u57 Z2953 57),(R (R (R Z4989 u32 32) u96 96) u126 126)⟩,⟨⟨Z654,Z7479,Z654,Z654⟩,(R u68 Z1862 68),Z3351,(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102)⟩,⟨⟨Z882,(R Z7814 u64 64),Z882,Z882⟩,(R Z2237 u111 111),Z3691,(R (R Z5685 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6917,(R u68 Z173 68),(R u68 Z173 68)⟩,Z1310,(R Z2692 u56 56),(R (R (R Z4738 u32 32) u78 78) u96 96)⟩,⟨⟨(R u106 (R u74 Z482 74) 106),Z7303,(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,Z1569,(R u121 Z3028 121),(R (R (R Z5118 u32 32) u86 86) u96 96)⟩,⟨⟨Z711,Z7593,Z711,Z711⟩,(R u47 Z1985 47),Z3425,(R (R Z5513 u32 32) u96 96)⟩,⟨(R Z967 u91 91),(R (R (R Z2342 u101 101) u111 111) u125 125),Z3757,(R Z5801 u112 112)⟩⟩,⟨⟨⟨Z281,Z6992,Z281,Z281⟩,Z1394,(R u53 Z2821 53),(R (R (R Z4827 u32 32) u78 78) u96 96)⟩,⟨⟨(R u4 Z554 4),Z7388,(R u4 Z554 4),(R u4 Z554 4)⟩,(R Z1734 u42 42),Z3094,(R Z5201 u112 112)⟩,⟨⟨Z736,(R Z7677 u64 64),Z736,Z736⟩,(R u121 (R u106 Z2115 106) 121),Z3531,(R (R (R Z5597 u32 32) u96 96) u102 102)⟩,⟨(R u68 Z1006 68),(R (R (R (R Z2398 u78 78) u102 102) u112 112) u126 126),Z3859,Z6768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6817 u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1146,(R u47 Z2456 47),(R Z4196 u91 91)⟩,⟨⟨(R u4 Z345 4),Z7192,(R u4 Z345 4),(R u4 Z345 4)⟩,Z1472,(R u57 Z2929 57),(R (R (R Z4908 u32 32) u86 86) u96 96)⟩,⟨⟨Z623,Z7447,Z623,Z623⟩,(R u4 Z1833 4),(R Z3233 u64 64),(R (R (R Z5340 u32 32) u96 96) u102 102)⟩,⟨⟨(R Z783 u32 32),Z7750,(R Z783 u32 32),(R Z783 u32 32)⟩,(R u47 Z2194 47),Z3620,(R (R (R Z5633 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z6873 u64 64),(R u4 Z152 4),(R u4 Z152 4)⟩,(R u120 Z1218 120),Z2635,(R (R Z4460 u32 32) u96 96)⟩,⟨⟨Z387,(R Z7256 u64 64),Z387,Z387⟩,Z1517,Z2999,Z5021⟩,⟨⟨Z661,(R Z7488 u64 64),Z661,Z661⟩,(R u53 Z1879 53),Z3357,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112)⟩,⟨⟨(R (R Z911 u66 66) u86 86),(R Z7836 u64 64),(R (R Z911 u66 66) u86 86),(R (R Z911 u66 66) u86 86)⟩,Z2242,Z3729,(R Z5718 u112 112)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z6939,(R u1 Z186 1),(R u1 Z186 1)⟩,Z1325,(R u120 Z2709 120),(R (R (R Z4766 u78 78) u86 86) u126 126)⟩,⟨⟨Z514,Z7328,Z514,Z514⟩,Z1594,(R Z3050 u91 91),(R (R (R Z5122 u32 32) u86 86) u96 96)⟩,⟨⟨(R u47 Z715 47),(R Z7622 u64 64),(R u47 Z715 47),(R u47 Z715 47)⟩,(R (R (R Z2024 u101 101) u111 111) u119 119),Z3441,(R (R Z5518 u32 32) u96 96)⟩,⟨(R u4 Z973 4),Z2348,Z3787,(R Z5837 u126 126)⟩⟩,⟨⟨⟨Z315,Z7004,Z315,Z315⟩,(R Z1419 u32 32),(R u120 (R u118 Z2899 118) 120),(R (R (R Z4833 u32 32) u78 78) u96 96)⟩,⟨⟨(R u4 Z566 4),Z7401,(R u4 Z566 4),(R u4 Z566 4)⟩,Z1787,Z3099,(R (R Z5222 u32 32) u96 96)⟩,⟨⟨Z743,Z7688,Z743,Z743⟩,(R u121 Z2123 121),Z3550,(R (R Z5605 u32 32) u96 96)⟩,⟨(R u68 Z1013 68),(R u47 Z2405 47),Z3868,Z6777⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16522 ok16522)
