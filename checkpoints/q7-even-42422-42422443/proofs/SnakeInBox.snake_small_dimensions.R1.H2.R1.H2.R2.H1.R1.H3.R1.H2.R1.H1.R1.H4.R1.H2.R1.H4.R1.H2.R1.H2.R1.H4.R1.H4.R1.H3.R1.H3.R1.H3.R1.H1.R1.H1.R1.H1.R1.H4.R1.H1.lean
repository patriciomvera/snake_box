import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s36850 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359023) (lf 84668704227354) (lf 90117)) (node (lf 55528894341157) (lf 1035951068658057312) (lf 55528894341157) (lf 55528894341157)) (node (lf 13356277955) (lf 16643981396) (lf 13356277955) (lf 13356277955)) (node (lf 123709890961569) (lf 1130512370738184252) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 2885902347) (lf 3178841) (lf 8117423173124600873008) (lf 2885902347)) (node (lf 24741897609229) (lf 138546787287068) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980291) (lf 9298122896727891165262) (lf 13758980291) (lf 13758980291)) (node (lf 109412288176133264657432618) (lf 6936651388628737638412) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14161207443) (lf 98965106622492) (lf 14161207443) (lf 14161207443)) (node (lf 29140480991253) (lf 139649654702126) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698569875) (lf 1022398488803180558) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395718072385586) (lf 720654011073822734) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14698373275) (lf 15033491552) (lf 14698373275) (lf 14698373275)) (node (lf 1116994424628740248) (lf 1144014369366638646) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1126020317460381850) (lf 1130494776672829472) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17114808558) (lf 7231970434992514236436) (lf 17114808558) (lf 17114808558)))) (node (node (node (lf 1335435) (lf 3473719) (lf 828750297735561248) (lf 1335435)) (node (lf 96218610196643) (lf 837768490630152220) (lf 96218610196643) (lf 96218610196643)) (node (lf 125907840344261) (lf 125359358771296) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076773038304280644) (lf 104460249186366) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 79174300680324) (lf 3375461) (lf 855787289602146364) (lf 79174300680324)) (node (lf 91277957943850287122169870) (lf 1144052852273938460) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939107644646129676) (lf 1144034160575987796) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 7010483400919983849484) (lf 1941613) (lf 1941613))) (node (node (lf 98966248267908) (lf 1089580) (lf 98966248267908) (lf 98966248267908)) (node (lf 101716973625493) (lf 112162266251316) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 124804099866638) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852564533) (lf 882783598598979598) (lf 7852564533) (lf 7852564533))) (node (node (lf 51129505521685) (lf 17046683653) (lf 51129505521685) (lf 51129505521685)) (node (lf 103916399583387) (lf 12482936890) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555702301) (lf 1130524463487221792) (lf 53332555702301) (lf 53332555702301)) (node (lf 3260675) (lf 6936669408524805292054) (lf 3260675) (lf 3260675)))) (node (node (node (lf 319495) (lf 3547567) (lf 87967239110688) (lf 319495)) (node (lf 3825541159) (lf 13690830876) (lf 3825541159) (lf 3825541159)) (node (lf 127007486173379) (lf 8265069198701746569292) (lf 127007486173379) (lf 127007486173379)) (node (lf 1071984270166999206) (lf 138001997611078) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 13892706443) (lf 3359091) (lf 104459913527358) (lf 13892706443)) (node (lf 8781505959783715651726) (lf 15033172012) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 61028331806791) (lf 9298276023513268551766) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449927727) (lf 8117396131735627300876) (lf 7449927727) (lf 7449927727))) (node (node (lf 1253401) (lf 12214902838) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 1026919677798547508) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769431) (lf 1022421578950361108) (lf 66526963769431) (lf 66526963769431)) (node (lf 8120901689) (lf 7010456383720266088468) (lf 8120901689) (lf 8120901689))) (node (node (lf 12819112087) (lf 1026933973664432206) (lf 12819112087) (lf 12819112087)) (node (lf 68723570860061) (lf 1144016568389894202) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690034775) (lf 1022420480646676518) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260687) (lf 6125039693076896153626) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1646727) (lf 3211601) (lf 792724800190939174) (lf 1646727)) (node (lf 15637815465) (lf 1026932871938015260) (lf 15637815465) (lf 15637815465)) (node (lf 5973352521) (lf 9150566957436944203852) (lf 5973352521) (lf 5973352521)) (node (lf 15638241481) (lf 5903597691702104670220) (lf 15638241481) (lf 15638241481))) (node (node (lf 11879456911) (lf 3473789) (lf 1044956066809102428) (lf 11879456911)) (node (lf 3557187603) (lf 9150404811357684154414) (lf 3557187603) (lf 3557187603)) (node (lf 53331750412365) (lf 1022405085738827788) (lf 53331750412365) (lf 53331750412365)) (node (lf 15973843176) (lf 8117459182130410602508) (lf 15973843176) (lf 15973843176))) (node (node (lf 12416393365) (lf 13691314252) (lf 12416393365) (lf 12416393365)) (node (lf 66524279136281) (lf 12214501430) (lf 66524279136281) (lf 66524279136281)) (node (lf 9150593986187843141784) (lf 1022425977131155478) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2056411) (lf 7010501419716539875348) (lf 2056411) (lf 2056411))) (node (node (lf 1297089471455625232) (lf 1008923973201428566) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1432179320012849198) (lf 138552156323916) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 6510338141) (lf 1022420481854636088) (lf 6510338141) (lf 6510338141)) (node (lf 3211553) (lf 6936804518712649908250) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286731) (lf 3178801) (lf 8560280126788628873242) (lf 286731)) (node (lf 125906229469349) (lf 1135033558995271782) (lf 125906229469349) (lf 125906229469349)) (node (lf 14161600707) (lf 123159664394326) (lf 14161600707) (lf 14161600707)) (node (lf 15101264032) (lf 1130522266342981692) (lf 15101264032) (lf 15101264032))) (node (node (lf 13624254603) (lf 3342681) (lf 7231970454783723536440) (lf 13624254603)) (node (lf 90673421238059478307651620) (lf 1117010363385823260) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698537163) (lf 9371927887421373104206) (lf 14698537163) (lf 14698537163)) (node (lf 1941707) (lf 6125012663782550487052) (lf 1941707) (lf 1941707))) (node (node (lf 1220629) (lf 1105948) (lf 1220629) (lf 1220629)) (node (lf 33538661720085) (lf 9298086850338686091310) (lf 33538661720085) (lf 33538661720085)) (node (lf 51132995510293) (lf 1022405085873045518) (lf 51132995510293) (lf 51132995510293)) (node (lf 1859795) (lf 792711606051405838) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236565) (lf 15301927012) (lf 18143888236565) (lf 18143888236565)) (node (lf 33539064422427) (lf 9298122883533751631926) (lf 33539064422427) (lf 33539064422427)) (node (lf 68725987057755) (lf 1130506871300915232) (lf 68725987057755) (lf 68725987057755)) (node (lf 140204511707326) (lf 846758100114833428) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1597603) (lf 3277113) (lf 7010609512704666730528) (lf 1597603)) (node (lf 100617059360931) (lf 1026919677798285340) (lf 100617059360931) (lf 100617059360931)) (node (lf 1026932878448541828) (lf 139653010145376) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1062977070778040516) (lf 138001863278660) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1171471) (lf 3359079) (lf 990895278289190972) (lf 1171471)) (node (lf 105015240155307) (lf 12214255660) (lf 105015240155307) (lf 105015240155307)) (node (lf 121509793800333) (lf 1144039658134208596) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389501005) (lf 8117288045344570212364) (lf 8389501005) (lf 8389501005))) (node (node (lf 84023517546404981246148614) (lf 117656670355500) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 828761849185206420) (lf 119858847760436) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 119311441748167) (lf 1022438071222370318) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147479) (lf 990869989656068110) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537050976269) (lf 927853682350473292) (lf 33537050976269) (lf 33537050976269)) (node (lf 102816351084699) (lf 125356808634426) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718556701) (lf 1022408385884373028) (lf 68725718556701) (lf 68725718556701)) (node (lf 3514795) (lf 8117288050842128351254) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1368199) (lf 3260743) (lf 6936723459416915230756) (lf 1368199)) (node (lf 7046766629) (lf 14630469660) (lf 7046766629) (lf 7046766629)) (node (lf 8486430125394151096454) (lf 981896874993287244) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755045) (lf 138003473989712) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1140973581) (lf 3506547) (lf 1044939574134685758) (lf 1140973581)) (node (lf 26941189365801) (lf 16912449580) (lf 26941189365801) (lf 26941189365801)) (node (lf 52232104501263) (lf 9372081016405773746266) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958119) (lf 846753701128798220) (lf 1958119) (lf 1958119))) (node (node (lf 5972893719) (lf 981884783385329718) (lf 5972893719) (lf 5972893719)) (node (lf 101717107859607) (lf 8412724202890844700724) (lf 101717107859607) (lf 101717107859607)) (node (lf 103972048137830297449857048) (lf 972858890016981012) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16712007896) (lf 6051252713483388846100) (lf 16712007896) (lf 16712007896))) (node (node (lf 12819062927) (lf 1144027563976278094) (lf 12819062927) (lf 12819062927)) (node (lf 68723570745373) (lf 9150611983537613340730) (lf 68723570745373) (lf 68723570745373)) (node (lf 69825498701911) (lf 1022424878693253158) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293461) (lf 7010483408616565243930) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1646725) (lf 3342673) (lf 846767994779959334) (lf 1646725)) (node (lf 3020251171) (lf 1144026463994478620) (lf 3020251171) (lf 3020251171)) (node (lf 14564270279) (lf 9150611993433217990732) (lf 14564270279) (lf 14564270279)) (node (lf 16712016073) (lf 5682263784414951669772) (lf 16712016073) (lf 16712016073))) (node (node (lf 792721505079378060) (lf 3383707) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 3959840787) (lf 9150422825756193669166) (lf 3959840787) (lf 3959840787)) (node (lf 12396644407632502259728) (lf 1130506869958737932) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 15973810352) (lf 8117540246923703418892) (lf 15973810352) (lf 15973810352))) (node (node (lf 14564139161) (lf 688133) (lf 14564139161) (lf 14564139161)) (node (lf 94300641405253634983526424) (lf 125356540198966) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 104576584825608357357961290) (lf 1022438071759241238) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852565098911132447113276) (lf 7010510426915794632724) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 123156108083344) (lf 1035945570965700694) (lf 123156108083344) (lf 123156108083344)) (node (lf 140200551866551) (lf 119860592590926) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332689952801) (lf 1130512370469748792) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326241) (lf 8117396139432208695322) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 8117306070738196004896) (lf 1138821)) (node (lf 1026919682161262724) (lf 98959536521244) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 46734412128323) (lf 138552827412566) (lf 46734412128323) (lf 46734412128323)) (node (lf 843875) (lf 103360737558588) (lf 843875) (lf 843875))) (node (node (lf 13624369291) (lf 3473755) (lf 8117423177522647384120) (lf 13624369291)) (node (lf 1433647) (lf 1135026961187029020) (lf 1433647) (lf 1433647)) (node (lf 8043708269824413548682) (lf 9371972923417646891086) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958091) (lf 7010456379322219577356) (lf 1958091) (lf 1958091))) (node (node (lf 46732801187861) (lf 117656804573212) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025196665124454420) (lf 9298194936729743179822) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974726248130400518164) (lf 1130504671069667342) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8389599349) (lf 846754800640425998) (lf 8389599349) (lf 8389599349))) (node (node (lf 15944730714125) (lf 16643981317) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178124558541550600218) (lf 9371972910223507357750) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398294557) (lf 1130511269347491872) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389599329) (lf 8117450179329202356244) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 303109) (lf 3440955) (lf 846764697184600096) (lf 303109)) (node (lf 6715398561535624495238) (lf 100061195714588) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 47834057990211) (lf 139653278580836) (lf 47834057990211) (lf 47834057990211)) (node (lf 57731273252903) (lf 124807723860036) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81605370723237347941498886) (lf 3309929) (lf 990895278423507004) (lf 81605370723237347941498886)) (node (lf 105015240155279) (lf 12482723884) (lf 105015240155279) (lf 105015240155279)) (node (lf 990904631520952460) (lf 1144052852273938516) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2072813) (lf 7010501415318493364236) (lf 2072813) (lf 2072813))) (node (node (lf 12282175639) (lf 12080021509) (lf 12282175639) (lf 12282175639)) (node (lf 34638441930791) (lf 136351522422836) (lf 34638441930791) (lf 34638441930791)) (node (lf 118761685926038) (lf 1022405086275698708) (lf 118761685926038) (lf 118761685926038)) (node (lf 8523800631) (lf 6936651393026784149524) (lf 8523800631) (lf 8523800631))) (node (node (lf 85837127663781805736280084) (lf 1008918475777507404) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224218816401005428890) (lf 139650460008506) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 139103053766861) (lf 1130506871569350692) (lf 139103053766861) (lf 139103053766861)) (node (lf 3227913) (lf 8117396137233185439766) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598033) (lf 3490125) (lf 7231952429390097743908) (lf 598033)) (node (lf 11342766245) (lf 16643981340) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 1117004865827668044) (lf 1646665) (lf 1646665)) (node (lf 136904835916005) (lf 1022438076188426328) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 2214731789) (lf 3506553) (lf 8560262135479863541828) (lf 2214731789)) (node (lf 1369121227708629008) (lf 1144027563506122796) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 113813078204559) (lf 9371981942711529554020) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718439) (lf 8560136003903971360780) (lf 17114718439) (lf 17114718439))) (node (node (lf 3825475609) (lf 1144014369970962486) (lf 3825475609) (lf 3825475609)) (node (lf 828762948696850582) (lf 9371972909123995729972) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 136903762043081) (lf 1044959918052671508) (lf 136903762043081) (lf 136903762043081)) (node (lf 136904768684216) (lf 6936696429023057936404) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 104464343318678) (lf 123151745449989) (lf 104464343318678) (lf 104464343318678)) (node (lf 138551150198964) (lf 113263388508236) (lf 138551150198964) (lf 138551150198964)) (node (lf 69825364451407) (lf 1022435873809694758) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277079) (lf 720660609083113498) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1384601) (lf 3473749) (lf 8117423167627042734118) (lf 1384601)) (node (lf 3959808043) (lf 1026933971449659420) (lf 3959808043) (lf 3959808043)) (node (lf 15638143177) (lf 981897974504915022) (lf 15638143177) (lf 15638143177)) (node (lf 893027) (lf 6789068428839538032652) (lf 893027) (lf 893027))) (node (node (lf 1812127763) (lf 3506559) (lf 1812127763) (lf 1812127763)) (node (lf 12148170899) (lf 11677630510) (lf 12148170899) (lf 12148170899)) (node (lf 6107603027) (lf 1130512367516958732) (lf 6107603027) (lf 6107603027)) (node (lf 958547) (lf 7305577264003856629774) (lf 958547) (lf 958547))) (node (node (lf 32437539397643) (lf 14362386518) (lf 32437539397643) (lf 32437539397643)) (node (lf 101717107974297) (lf 139650191573046) (lf 101717107974297) (lf 101717107974297)) (node (lf 104576584825607806998102042) (lf 1022420479841370138) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139104999932092) (lf 8117360107336654782484) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 12013838499) (lf 1135024762902249558) (lf 12013838499) (lf 12013838499)) (node (lf 12819292335) (lf 136353267253326) (lf 12819292335) (lf 12819292335)) (node (lf 53332555800609) (lf 1022438074040942648) (lf 53332555800609) (lf 53332555800609)) (node (lf 3211559) (lf 7969840201240773361690) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138823) (lf 3522869) (lf 6936768493214165762080) (lf 1138823)) (node (lf 56628540203047) (lf 112155286667292) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042086981) (lf 126458467762266) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859779) (lf 1022424880303865918) (lf 1859779) (lf 1859779))) (node (node (lf 42334217805837) (lf 3277151) (lf 7231979464182001549372) (lf 42334217805837)) (node (lf 25841409253391) (lf 1035953265466703900) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132727140365) (lf 1135024762163740756) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056395) (lf 6125039685380314759180) (lf 2056395) (lf 2056395))) (node (node (lf 810731505810817156) (lf 138547525812252) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973740181) (lf 9372080992216517935150) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775720983) (lf 1022424877082640398) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389566565) (lf 855761999895183374) (lf 8389566565) (lf 8389566565))) (node (node (lf 51129237069837) (lf 16912449541) (lf 51129237069837) (lf 51129237069837)) (node (lf 105016045559979) (lf 9372062982216054931510) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332555767885) (lf 137999447359520) (lf 53332555767885) (lf 53332555767885)) (node (lf 211114555015264) (lf 990873288056635412) (lf 211114555015264) (lf 211114555015264)))) (node (node (node (lf 1351813) (lf 3162431) (lf 882793494203629600) (lf 1351813)) (node (lf 8486322024707295297670) (lf 12482723868) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118211393167559) (lf 138555109113976) (lf 118211393167559) (lf 118211393167559)) (node (lf 131407277777095) (lf 1022435875957178438) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11745239183) (lf 3506539) (lf 891817185193279550) (lf 11745239183)) (node (lf 105015105872015) (lf 13825065004) (lf 105015105872015) (lf 105015105872015)) (node (lf 1062970472097415308) (lf 8486511197877514797142) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16980484301) (lf 6936768482219049484300) (lf 16980484301) (lf 16980484301))) (node (node (lf 14429642899) (lf 927840488210939956) (lf 14429642899) (lf 14429642899)) (node (lf 34638307680279) (lf 8265060178308352278580) (lf 34638307680279) (lf 34638307680279)) (node (lf 1777753) (lf 828743701940862996) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 6125012668180596998164) (lf 2039929) (lf 2039929))) (node (node (lf 10805797015) (lf 963883579015348302) (lf 10805797015) (lf 10805797015)) (node (lf 33539064504349) (lf 8412643141396086767674) (lf 33539064504349) (lf 33539064504349)) (node (lf 138553499295962) (lf 1022438072698765348) (lf 138553499295962) (lf 138553499295962)) (node (lf 3195149) (lf 846759199626461206) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1106053) (lf 3440975) (lf 7231979450987862016036) (lf 1106053)) (node (lf 11879653541) (lf 112155823800348) (lf 11879653541) (lf 11879653541)) (node (lf 7047028807) (lf 9298122895628379537484) (lf 7047028807) (lf 7047028807)) (node (lf 15638257833) (lf 1044959922616074328) (lf 15638257833) (lf 15638257833))) (node (node (lf 5436088337) (lf 3375485) (lf 990900775981645894) (lf 5436088337)) (node (lf 1466419) (lf 1117012562409111596) (lf 1466419) (lf 1466419)) (node (lf 130855776895118) (lf 1022395190134030348) (lf 130855776895118) (lf 130855776895118)) (node (lf 17114718383) (lf 7305793435686459179020) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805780631) (lf 963872583764852794) (lf 10805780631) (lf 10805780631)) (node (lf 31339772813353) (lf 102266795671606) (lf 31339772813353) (lf 31339772813353)) (node (lf 1117015867454570696) (lf 1022418280549646358) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1007707) (lf 8117288049742616723476) (lf 1007707) (lf 1007707))) (node (node (lf 1318945) (lf 138547525812308) (lf 1318945) (lf 1318945)) (node (lf 34638576148527) (lf 123158993305676) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913288357932669026382) (lf 1022418282294476848) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3375389) (lf 747682205907861530) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1138699) (lf 3408215) (lf 7010609521500759752752) (lf 1138699)) (node (lf 11745452171) (lf 119852807913500) (lf 11745452171) (lf 11745452171)) (node (lf 6107553867) (lf 1144027563506171982) (lf 6107553867) (lf 6107553867)) (node (lf 909355) (lf 666609716033650700) (lf 909355) (lf 909355))) (node (node (lf 12013707411) (lf 3309953) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 125356003328046) (lf 12550824099) (lf 12550824099)) (node (lf 14698602707) (lf 1130524462145044492) (lf 14698602707) (lf 14698602707)) (node (lf 974899) (lf 6936669404126758780942) (lf 974899) (lf 974899))) (node (node (lf 12550627475) (lf 14630821978) (lf 12550627475) (lf 12550627475)) (node (lf 136901614280873) (lf 927841584434233398) (lf 136901614280873) (lf 136901614280873)) (node (lf 1126020867820241098) (lf 1130524463084568602) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8523735135) (lf 7969822183543728963604) (lf 8523735135) (lf 8523735135))) (node (node (lf 8338730055520019054755) (lf 1026940570734198874) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1144019321196298414) (lf 14630469716) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 6510288977) (lf 1022421581634715708) (lf 6510288977) (lf 6510288977)) (node (lf 3375405) (lf 855768597904474138) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 286725) (lf 3408175) (lf 8117540254620284813338) (lf 286725)) (node (lf 88253503491431971867082756) (lf 1144037459580928096) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624713411) (lf 16912449620) (lf 13624713411) (lf 13624713411)) (node (lf 15101296856) (lf 124807186874428) (lf 15101296856) (lf 15101296856))) (node (node (lf 9597722763) (lf 3211609) (lf 855780692532379696) (lf 9597722763)) (node (lf 26941055082509) (lf 139646433132572) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698520779) (lf 9371909873022863589454) (lf 14698520779) (lf 14698520779)) (node (lf 1958125) (lf 8117243009348296425484) (lf 1958125) (lf 1958125))) (node (node (lf 12013756563) (lf 229381) (lf 12013756563) (lf 12013756563)) (node (lf 33538930286629) (lf 9371864819434403758126) (lf 33538930286629) (lf 33538930286629)) (node (lf 981902380672499858) (lf 1022399588314824718) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056419) (lf 7010501416418004992014) (lf 2056419) (lf 2056419))) (node (node (lf 120409073868947) (lf 15301640197) (lf 120409073868947) (lf 120409073868947)) (node (lf 1116994424628641944) (lf 8265105215404137693238) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1810525) (lf 1022418281220735008) (lf 1810525) (lf 1810525)) (node (lf 140204511707326) (lf 846758099175309332) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1597579) (lf 3506487) (lf 7969822190140798730272) (lf 1597579)) (node (lf 100617059377319) (lf 12080021532) (lf 100617059377319) (lf 100617059377319)) (node (lf 918844288368394372) (lf 126458870415456) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076773038304280612) (lf 1022425980218163268) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 918813498284261508) (lf 3424613) (lf 8117450201319434911804) (lf 918813498284261508)) (node (lf 91277957943850287122137102) (lf 11677319212) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939109294114897932) (lf 1026943867054456916) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8389501029) (lf 7231844329804901122060) (lf 8389501029) (lf 8389501029))) (node (node (lf 1237015) (lf 360455) (lf 1237015) (lf 1237015)) (node (lf 103915996881045) (lf 113261777895476) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151126) (lf 137998239399950) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852433461) (lf 8117459183229922230286) (lf 7852433461) (lf 7852433461))) (node (node (lf 33537319477261) (lf 17046741118) (lf 33537319477261) (lf 33537319477261)) (node (lf 105015911276715) (lf 117660227125306) (lf 105015911276715) (lf 105015911276715)) (node (lf 68725987057693) (lf 124805307940896) (lf 68725987057693) (lf 68725987057693)) (node (lf 3416479) (lf 8117261029244364079126) (lf 3416479) (lf 3416479)))) (node (node (node (lf 581639) (lf 3424579) (lf 8117540257918819696672) (lf 581639)) (node (lf 7046766631) (lf 13825064988) (lf 7046766631) (lf 7046766631)) (node (lf 127008023044291) (lf 9298086866831360507980) (lf 127008023044291) (lf 127008023044291)) (node (lf 1044962122311188646) (lf 124809065988176) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 13892968591) (lf 3391859) (lf 972881979425620030) (lf 13892968591)) (node (lf 8781505959783715618958) (lf 15301640236) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535523106831) (lf 9298167939321234718810) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735119) (lf 828739303558807564) (lf 8523735119) (lf 8523735119))) (node (node (lf 1677910037) (lf 12214255623) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730988573316399126) (lf 1144013269855010868) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526963769429) (lf 1130507970007253012) (lf 66526963769429) (lf 66526963769429)) (node (lf 66527500640313) (lf 693635711844433940) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12819112079) (lf 1035941172919189582) (lf 12819112079) (lf 12819112079)) (node (lf 33538661785629) (lf 9371909862027747311674) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332690034767) (lf 1130506871703568422) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178773) (lf 6493974574551758274586) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1187973) (lf 3244369) (lf 6936804525309719674918) (lf 1187973)) (node (lf 15637881001) (lf 1035940071326973980) (lf 15637881001) (lf 15637881001)) (node (lf 7047094345) (lf 9298140910026889052236) (lf 7047094345) (lf 7047094345)) (node (lf 15638241449) (lf 6936615359831718608908) (lf 15638241449) (lf 15638241449))) (node (node (lf 10805715085) (lf 3506557) (lf 10805715085) (lf 10805715085)) (node (lf 3959873587) (lf 9297978763947629002798) (lf 3959873587) (lf 3959873587)) (node (lf 44535523155985) (lf 1130491476795719692) (lf 44535523155985) (lf 44535523155985)) (node (lf 130857723297968) (lf 891789698342109196) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 14563877013) (lf 13825064965) (lf 14563877013) (lf 14563877013)) (node (lf 66524279119897) (lf 117659958689846) (lf 66524279119897) (lf 66524279119897)) (node (lf 1117015867454455960) (lf 1130512368188047382) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2056379) (lf 738671709057744916) (lf 2056379) (lf 2056379))) (node (node (lf 10625756950164750401552) (lf 1008923973335646294) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1432213954964701238) (lf 139651667968076) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 53332690018385) (lf 1130506872911527992) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244321) (lf 7010591495007622332442) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548875) (lf 3211569) (lf 6789140497428692369440) (lf 548875)) (node (lf 810740302977712260) (lf 1144040758115811430) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14161633475) (lf 125358687682646) (lf 14161633475) (lf 14161633475)) (node (lf 123709823844512) (lf 990895278759051324) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 10403045515) (lf 3359067) (lf 846777890384609336) (lf 10403045515)) (node (lf 90673421238059478307651596) (lf 1135024762163740700) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893197963) (lf 9298167932724164952142) (lf 13893197963) (lf 13893197963)) (node (lf 1941675) (lf 6493947545257412608012) (lf 1941675) (lf 1941675))) (node (node (lf 29139004465171) (lf 113258623778844) (lf 29139004465171) (lf 29139004465171)) (node (lf 64324987297813) (lf 9298140893534214635566) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632900) (lf 1130491476929937422) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1859763) (lf 6936804512115580141582) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236557) (lf 15435874309) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576115755) (lf 9298140897932261146678) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332555816989) (lf 1022421579755667488) (lf 53332555816989) (lf 53332555816989)) (node (lf 8523849849) (lf 8560136008302017871892) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 7158066364012550996100) (lf 3309881) (lf 7231970441589584003104) (lf 7158066364012550996100)) (node (lf 127005338427555) (lf 1035926877187244060) (lf 127005338427555) (lf 127005338427555)) (node (lf 1026932878649892996) (lf 126459138850916) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1062977070778040484) (lf 1022435875822960708) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 43433863553039) (lf 3408231) (lf 103360401899580) (lf 43433863553039)) (node (lf 97318524510351) (lf 927841584031383596) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886822541) (lf 1144040757645852756) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389500973) (lf 720652912501719052) (lf 8389500973) (lf 8389500973))) (node (node (lf 10256777044238889312262) (lf 125353251864620) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 846776247694688404) (lf 123157382692916) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 119311441748119) (lf 137998239514638) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147447) (lf 5903633724897170210836) (lf 8121147447) (lf 8121147447))) (node (node (lf 51129237020685) (lf 112159246417996) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227824150620029098) (lf 126456320278586) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718491165) (lf 1022413883442593828) (lf 68725718491165) (lf 68725718491165)) (node (lf 3383707) (lf 6936723451720333836310) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1630343) (lf 3375437) (lf 7010510435711887654948) (lf 1630343)) (node (lf 3825606697) (lf 15033171996) (lf 3825606697) (lf 3825606697)) (node (lf 8486466154191170060422) (lf 1008918473160163404) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273498697) (lf 15234482256) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 2214731791) (lf 3252619) (lf 891820483728162884) (lf 2214731791)) (node (lf 26941189365777) (lf 17046683692) (lf 26941189365777) (lf 26941189365777)) (node (lf 100949364644900102929465414) (lf 9298185957018279116896) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2089199) (lf 7969840193544191967244) (lf 2089199) (lf 2089199))) (node (node (lf 2214797333) (lf 1008906381149601846) (lf 2214797333) (lf 2214797333)) (node (lf 105015642841239) (lf 9298167918430513791028) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709622509769) (lf 1022438071625023508) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712007864) (lf 6125039689778361270292) (lf 16712007864) (lf 16712007864))) (node (node (lf 12819030159) (lf 1144027564110495822) (lf 12819030159) (lf 12819030159)) (node (lf 139100906021045) (lf 9371972912422530613306) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825498701903) (lf 1022425978204897318) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162391) (lf 720660608143589402) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1253521) (lf 3375445) (lf 8117414160427787976742) (lf 1253521)) (node (lf 3959791659) (lf 113255335444508) (lf 3959791659) (lf 3959791659)) (node (lf 15638012103) (lf 9371972922318135263308) (lf 15638012103) (lf 15638012103)) (node (lf 16712016041) (lf 5903624713299868942348) (lf 16712016041) (lf 16712016041))) (node (node (lf 1204243) (lf 3408255) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 9371783754641110941742) (lf 12282405043) (lf 12282405043)) (node (lf 12396644407632368042000) (lf 1022421578413490188) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 15839592624) (lf 972854491634925580) (lf 15839592624) (lf 15839592624))) (node (node (lf 1269787) (lf 1089620) (lf 1269787) (lf 1269787)) (node (lf 11511308765289750265880) (lf 126456051843126) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 104576584825608357357961242) (lf 124804636852246) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104127525053) (lf 747678907372978196) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 2617548835) (lf 1035945571099918422) (lf 2617548835) (lf 2617548835)) (node (lf 12819325103) (lf 123159127523406) (lf 12819325103) (lf 12819325103)) (node (lf 6510338081) (lf 138001057972280) (lf 6510338081) (lf 6510338081)) (node (lf 3195173) (lf 828747000140202010) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 6936723457217891975200) (lf 1204357)) (node (lf 1026919682362613892) (lf 100059182366748) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 55530505150531) (lf 139652339056726) (lf 55530505150531) (lf 55530505150531)) (node (lf 811075) (lf 124807186989116) (lf 811075) (lf 811075))) (node (node (lf 7453250302387237781643) (lf 3490139) (lf 882806688343162936) (lf 7453250302387237781643)) (node (lf 34637904994343) (lf 1144034160575987740) (lf 34637904994343) (lf 34637904994343)) (node (lf 1679437) (lf 9298194954321929224270) (lf 1679437) (lf 1679437)) (node (lf 1958059) (lf 693631313797922828) (lf 1958059) (lf 1958059))) (node (node (lf 83417800140907063963435012) (lf 119855693643804) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93091568025198314593222676) (lf 9371981913024715604014) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761367) (lf 1022420479036063758) (lf 1761367) (lf 1761367)) (node (lf 8121131109) (lf 8117414147233648443406) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537051025429) (lf 16644087928) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178115550791936065562) (lf 9150620988537844842550) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 68725718605901) (lf 1022425977802244128) (lf 68725718605901) (lf 68725718605901)) (node (lf 1729451534465302624) (lf 882786897133862932) (lf 1729451534465302624) (lf 1729451534465302624)))) (node (node (node (lf 565253) (lf 3473723) (lf 8560136014899087638560) (lf 565253)) (node (lf 8486285992611741450374) (lf 1026920777309929500) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687948871) (lf 136354877866086) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798918) (lf 1044959921273897028) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9961593105863934074886) (lf 3359083) (lf 7305793463174249873470) (lf 9961593105863934074886)) (node (lf 131404458762415) (lf 1116994970222805036) (lf 131404458762415) (lf 131404458762415)) (node (lf 1062962225558880396) (lf 8265123247394833252438) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941709) (lf 8117306059743079727116) (lf 1941709) (lf 1941709))) (node (node (lf 14429659287) (lf 12080685108) (lf 14429659287) (lf 14429659287)) (node (lf 34638441930775) (lf 138550545711156) (lf 34638441930775) (lf 34638441930775)) (node (lf 972895731106496662) (lf 1130491477332590612) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7986798679) (lf 7010438369321756573716) (lf 7986798679) (lf 7986798679))) (node (node (lf 85837127663781805736280076) (lf 1144026464464650316) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227823600260169882) (lf 7600977394952135344186) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103322218701) (lf 1022421580024102948) (lf 139103322218701) (lf 139103322218701)) (node (lf 3260681) (lf 7010609507207108591638) (lf 3260681) (lf 3260681)))) (node (node (node (lf 598041) (lf 3539277) (lf 7010609514903689986084) (lf 598041)) (node (lf 11879653543) (lf 16912449564) (lf 11879653543) (lf 11879653543)) (node (lf 4899528773) (lf 1135019264605585484) (lf 4899528773) (lf 4899528773)) (node (lf 128108608659625) (lf 118753900347480) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 3288473613) (lf 3539321) (lf 990899676470018116) (lf 3288473613)) (node (lf 11879702697) (lf 136347495596076) (lf 11879702697) (lf 11879702697)) (node (lf 131405532684431) (lf 9372081032898448162936) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911055) (lf 7969849200743446724620) (lf 16040911055) (lf 16040911055))) (node (node (lf 5972959257) (lf 12482723845) (lf 5972959257) (lf 5972959257)) (node (lf 855785096552431766) (lf 9298194940028278063156) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 136903762043033) (lf 1022405086409916438) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056315) (lf 7010483405318030360596) (lf 2056315) (lf 2056315))) (node (node (lf 104464343318670) (lf 123154228576340) (lf 104464343318670) (lf 104464343318670)) (node (lf 16912982202) (lf 13690896460) (lf 16912982202) (lf 16912982202)) (node (lf 69825364418639) (lf 1022438072832983078) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293463) (lf 8117306067439661121562) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1646745) (lf 3490133) (lf 855775194974240806) (lf 1646745)) (node (lf 3154468875) (lf 1135020364117164060) (lf 3154468875) (lf 3154468875)) (node (lf 1663051) (lf 1026933971449708622) (lf 1663051) (lf 1663051)) (node (lf 893003) (lf 6936642381429482881036) (lf 893003) (lf 893003))) (node (node (lf 5570224147) (lf 3539327) (lf 5570224147) (lf 5570224147)) (node (lf 12550856883) (lf 117659421818926) (lf 12550856883) (lf 12550856883)) (node (lf 5704933443) (lf 124803965648908) (lf 5704933443) (lf 5704933443)) (node (lf 958515) (lf 8117234003248553295886) (lf 958515) (lf 958515))) (node (node (lf 50029725442059) (lf 14362001415) (lf 50029725442059) (lf 50029725442059)) (node (lf 136901614297269) (lf 7600977392753112088630) (lf 136901614297269) (lf 136901614297269)) (node (lf 121510733439131) (lf 1022424877887946778) (lf 121510733439131) (lf 121510733439131)) (node (lf 1139548160517701820) (lf 6936804515414115024916) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 11476983971) (lf 1144031962022789206) (lf 11476983971) (lf 11476983971)) (node (lf 140200551833775) (lf 138552290541646) (lf 140200551833775) (lf 140200551833775)) (node (lf 6510321745) (lf 990893081346408504) (lf 6510321745) (lf 6510321745)) (node (lf 3227943) (lf 8117414153830718210074) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 792721500716531744) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 139646432804892) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926090784102505085681668) (lf 136354072559706) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859747) (lf 124807321092158) (lf 1859747) (lf 1859747))) (node (node (lf 80999653353768227677749252) (lf 3318163) (lf 855787288662622268) (lf 80999653353768227677749252)) (node (lf 34637770743823) (lf 1144039658134208540) (lf 34637770743823) (lf 34637770743823)) (node (lf 100344827939109294114947140) (lf 1144031961552699476) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056363) (lf 6493974566855176880140) (lf 2056363) (lf 2056363))) (node (node (lf 83572884127876) (lf 139646903238684) (lf 83572884127876) (lf 83572884127876)) (node (lf 103915996995749) (lf 100067638165556) (lf 103915996995749) (lf 103915996995749)) (node (lf 48934106488855) (lf 1130511268139532302) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566549) (lf 855762000834707470) (lf 8389566549) (lf 8389566549))) (node (node (lf 51131384569883) (lf 16912523388) (lf 51131384569883) (lf 51131384569883)) (node (lf 105016045559963) (lf 9372080996614564446262) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725987057749) (lf 1022435873407041568) (lf 68725987057749) (lf 68725987057749)) (node (lf 3162371) (lf 81370169344020) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1613957) (lf 3244351) (lf 891800693458386976) (lf 1613957)) (node (lf 1384489) (lf 927843783054671900) (lf 1384489) (lf 1384489)) (node (lf 127007486189767) (lf 139654620758136) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407277777063) (lf 1130522267014070342) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13892722831) (lf 3539307) (lf 891817186132803646) (lf 13892722831)) (node (lf 7010555477762724118670) (lf 688172) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1695823) (lf 9371954913417183887446) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 8117360102938608271372) (lf 1957999) (lf 1957999))) (node (node (lf 118209782145171) (lf 963869285229969460) (lf 118209782145171) (lf 118209782145171)) (node (lf 30239992635415) (lf 9371864822732938641460) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348821) (lf 1022418280415428628) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528440164409) (lf 6493947549655459119124) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 10805797007) (lf 981897977390645326) (lf 10805797007) (lf 10805797007)) (node (lf 68723570860085) (lf 9150512904345811009594) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135030266232520908) (lf 1044959919126413348) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3162383) (lf 8117423158830949711894) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1187975) (lf 3457359) (lf 8117423166527531106340) (lf 1187975)) (node (lf 12416524453) (lf 963882476215304220) (lf 12416524453) (lf 12416524453)) (node (lf 5436416069) (lf 9371909871923351961676) (lf 5436416069) (lf 5436416069)) (node (lf 136904835915977) (lf 120952923603036) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5436219409) (lf 3391869) (lf 990910671452045392) (lf 5436219409)) (node (lf 3691421747) (lf 1135030259721961516) (lf 3691421747) (lf 3691421747)) (node (lf 130855776862350) (lf 1130481581190922252) (lf 130855776862350) (lf 130855776862350)) (node (lf 16040714415) (lf 8117450174931155845132) (lf 16040714415) (lf 16040714415))) (node (node (lf 12416393367) (lf 1135009369739460666) (lf 12416393367) (lf 12416393367)) (node (lf 31339772813337) (lf 9150422830154240180278) (lf 31339772813337) (lf 31339772813337)) (node (lf 1008925627905540248) (lf 1022420479572934678) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1007675) (lf 720657310548230164) (lf 1007675) (lf 1007675))) (node (node (lf 1297054836503805968) (lf 139646903238740) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 69823216705591) (lf 125358016593996) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913288357932668993614) (lf 1022420481317765168) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3490077) (lf 8117315074638915878938) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1006739467) (lf 3424599) (lf 846773492338098224) (lf 1006739467)) (node (lf 12550758563) (lf 123151745450012) (lf 12550758563) (lf 12550758563)) (node (lf 6107521091) (lf 8043744299713359953998) (lf 6107521091) (lf 6107521091)) (node (lf 811083) (lf 8117234002149041668108) (lf 811083) (lf 811083))) (node (node (lf 14161191059) (lf 3342721) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 126455514972206) (lf 12550824083) (lf 12550824083)) (node (lf 14430134467) (lf 76972458491916) (lf 14430134467) (lf 14430134467)) (node (lf 811091) (lf 8117261024846317568014) (lf 811091) (lf 811091))) (node (node (lf 14698111123) (lf 15033171973) (lf 14698111123) (lf 14698111123)) (node (lf 136901614280857) (lf 8412643139197063512118) (lf 136901614280857) (lf 136901614280857)) (node (lf 1126020867820241050) (lf 124804905287706) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 8523735103) (lf 8117396136133673811988) (lf 8523735103) (lf 8523735103))) (node (node (lf 1351717) (lf 1135026961925505114) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 15033172052) (lf 1597507) (lf 1597507)) (node (lf 53332287299617) (lf 1130507972691607612) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440941) (lf 8117450182627737239578) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 155655) (lf 3457327) (lf 972862188216320026) (lf 155655)) (node (lf 88255274414891845003001860) (lf 1144039658604183652) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161584323) (lf 17046683732) (lf 14161584323) (lf 14161584323)) (node (lf 123709823844512) (lf 138001326407740) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 10403029131) (lf 3227993) (lf 990888681353740336) (lf 10403029131)) (node (lf 33538124849165) (lf 981902372551442460) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980235) (lf 8265123242996786741326) (lf 13758980235) (lf 13758980235)) (node (lf 1941731) (lf 675616916227932172) (lf 1941731) (lf 1941731))) (node (node (lf 14161240211) (lf 1089564) (lf 14161240211) (lf 14161240211)) (node (lf 33538930286613) (lf 8265069182209072152622) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133264076869) (lf 1130485979371716622) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056403) (lf 747675609777618958) (lf 2056403) (lf 2056403))) (node (node (lf 120409073868939) (lf 15301910628) (lf 120409073868939) (lf 120409073868939)) (node (lf 1116994424494424216) (lf 8486466144289054965814) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332555817045) (lf 1130504672277626912) (lf 53332555817045) (lf 53332555817045)) (node (lf 17114808510) (lf 7969840197942238478356) (lf 17114808510) (lf 17114808510)))) (node (node (node (lf 1335443) (lf 3178809) (lf 8117396142730743578656) (lf 1335443)) (node (lf 127005338443943) (lf 918833285130780700) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412634141899923931268) (lf 136354475212896) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076771388835266596) (lf 1130512371275055172) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 112159649513604) (lf 3457381) (lf 882808887366418492) (lf 112159649513604)) (node (lf 91277957943849737030778894) (lf 12080021548) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 112713566560397) (lf 1135030259721961556) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693645) (lf 720652911562194956) (lf 7315693645) (lf 7315693645))) (node (node (lf 10256632912558071889926) (lf 1105964) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 846777897163571364) (lf 12080283700) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 103367511405016791359471638) (lf 1022435872199081998) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523817079) (lf 990869989521752078) (lf 8523817079) (lf 8523817079))) (node (node (lf 51129505521677) (lf 17046683655) (lf 51129505521677) (lf 51129505521677)) (node (lf 105015911276699) (lf 119859250413626) (lf 105015911276699) (lf 105015911276699)) (node (lf 68725718556749) (lf 137999447474208) (lf 68725718556749) (lf 68725718556749)) (node (lf 3449251) (lf 6789122477532624715798) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1171591) (lf 3227973) (lf 972865486751203360) (lf 1171591)) (node (lf 3288670245) (lf 688156) (lf 3288670245) (lf 3288670245)) (node (lf 127008023109831) (lf 9371873843126332932172) (lf 127008023109831) (lf 127008023109831)) (node (lf 1071983720075411622) (lf 138003205521488) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7600842263877932630150) (lf 3424627) (lf 990896377935134782) (lf 7600842263877932630150)) (node (lf 8781505959233624260750) (lf 15435874348) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232238784527) (lf 9371954915616207143002) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735087) (lf 7010609501709550452748) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214797335) (lf 927841587856785462) (lf 2214797335) (lf 2214797335)) (node (lf 105015777091763) (lf 8043744285419708792884) (lf 105015777091763) (lf 105015777091763)) (node (lf 103971162662587912732344344) (lf 1022424877485293588) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 113643491687329514818043960) (lf 8117261028144852451348) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10403111055) (lf 1117005966212005966) (lf 10403111055) (lf 10403111055)) (node (lf 68723570810925) (lf 9298140900131284402234) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825498701915) (lf 1022421580158320678) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195157) (lf 6789122479731647971354) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1253509) (lf 3260753) (lf 8117396146029278461990) (lf 1253509)) (node (lf 1400875) (lf 1117004865827602460) (lf 1400875) (lf 1400875)) (node (lf 7047159881) (lf 9371927886321861476428) (lf 7047159881) (lf 7047159881)) (node (lf 136904835899593) (lf 639588118269378572) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11879456909) (lf 3539325) (lf 11879456909) (lf 11879456909)) (node (lf 3691405331) (lf 102266258800686) (lf 3691405331) (lf 3691405331)) (node (lf 101553310987325458780586000) (lf 1022408384273760268) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 130857723297968) (lf 990868890010124300) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 12416458905) (lf 13825515598) (lf 12416458905) (lf 12416458905)) (node (lf 11511025036863824265240) (lf 119858981978166) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1794139) (lf 137998776270870) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 6789149498030877360148) (lf 2072701) (lf 2072701))) (node (node (lf 15100813465) (lf 1026938371710943318) (lf 15100813465) (lf 15100813465)) (node (lf 105015911309487) (lf 13825114190) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510338137) (lf 855785090914435128) (lf 6510338137) (lf 6510338137)) (node (lf 3277089) (lf 828746999200677914) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286739) (lf 3244337) (lf 6936714450018637217824) (lf 286739)) (node (lf 1026913085091496068) (lf 1144040758250029158) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8338874188302428700867) (lf 126458199326806) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859683) (lf 1022438074309378108) (lf 1859683) (lf 1859683))) (node (node (lf 11476787339) (lf 3391835) (lf 8117414170323392626744) (lf 11476787339)) (node (lf 90673421238057828838834188) (lf 1144031961552699420) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698504387) (lf 9371954909019137376334) (lf 14698504387) (lf 14698504387)) (node (lf 1958115) (lf 6789095450437302304780) (lf 1958115) (lf 1958115))) (node (node (lf 29139004497941) (lf 113258757996572) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025198314593337380) (lf 9371927869829187059758) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632852) (lf 1130494775464869902) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1728691) (lf 7010609502809062080526) (lf 1728691) (lf 1728691))) (node (node (lf 33537319477275) (lf 15436128358) (lf 33537319477275) (lf 33537319477275)) (node (lf 94905178124558541550665770) (lf 9371927874227233570870) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51133398294605) (lf 1130507970812559392) (lf 51133398294605) (lf 51133398294605)) (node (lf 8523849825) (lf 8117423157731438084116) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 106501) (lf 3359035) (lf 846764696245076000) (lf 106501)) (node (lf 127005875298467) (lf 1144013269854748700) (lf 127005875298467) (lf 127005875298467)) (node (lf 1630279) (lf 136354743648356) (lf 1630279) (lf 1630279)) (node (lf 1044961022799544484) (lf 1130522266879852612) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 9961448974183116652550) (lf 3424615) (lf 8117540273311982485564) (lf 9961448974183116652550)) (node (lf 105015240155303) (lf 981884780365135916) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306960629901) (lf 1135043453861691476) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315497005) (lf 8560009903114404757516) (lf 7315497005) (lf 7315497005))) (node (node (lf 10256777044238822162438) (lf 139646903238700) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 846777897163456660) (lf 125356405981236) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 119311441649815) (lf 1022399588717477908) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800679) (lf 6124994653782087483412) (lf 8523800679) (lf 8523800679))) (node (node (lf 51131384569877) (lf 963882479369502796) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224227824150620029082) (lf 136351925076026) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890977997) (lf 1022418281489170468) (lf 123709890977997) (lf 123709890977997)) (node (lf 3178761) (lf 8117315072439892623382) (lf 3178761) (lf 3178761)))) (node (node (node (lf 204817) (lf 3440973) (lf 7010555471708161441828) (lf 204817)) (node (lf 7046832169) (lf 15301640220) (lf 7046832169) (lf 7046832169)) (node (lf 8486466157489772093574) (lf 1026932871938080844) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13282196222757233557544) (lf 16845094992) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 3288473615) (lf 3424633) (lf 891820484667686980) (lf 3288473615)) (node (lf 11215841098488869093392) (lf 1026932871938015276) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 100949364644900102929465358) (lf 9371981940512506298464) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958095) (lf 8117414146134136815628) (lf 1958095) (lf 1958095))) (node (node (lf 3825410069) (lf 1035927978913873974) (lf 3825410069) (lf 3825410069)) (node (lf 855785096552530086) (lf 9371954894725486215220) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 136904298930391) (lf 1130524462681915412) (lf 136904298930391) (lf 136904298930391)) (node (lf 16711876792) (lf 6493974571253223391252) (lf 16711876792) (lf 16711876792))) (node (node (lf 855771900466610318) (lf 117656670355540) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 12685099188) (lf 9372062984415078187066) (lf 12685099188) (lf 12685099188)) (node (lf 52232909938767) (lf 1130512369261789222) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211543) (lf 7969714100451206758426) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1384593) (lf 3391829) (lf 846767995719483430) (lf 1384593)) (node (lf 3020251147) (lf 963883575726948380) (lf 3020251147) (lf 3020251147)) (node (lf 14564270277) (lf 9371981929517390020684) (lf 14564270277) (lf 14564270277)) (node (lf 9150634525732254580904) (lf 6124985642184786214924) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1543675923) (lf 3441023) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 112161863598126) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 1022424876948422668) (lf 1728595) (lf 1728595)) (node (lf 974965) (lf 990868890144440332) (lf 974965) (lf 974965))) (node (node (lf 32437539397651) (lf 1106004) (lf 32437539397651) (lf 32437539397651)) (node (lf 11511308765289616048152) (lf 136351656640566) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 104576584825608357357895706) (lf 1022405086678351898) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105000063196) (lf 8117315071340380995604) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 11208532131) (lf 1117010364258517078) (lf 11208532131) (lf 11208532131)) (node (lf 140200551866543) (lf 125358150811726) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332555800657) (lf 972878681226281016) (lf 53332555800657) (lf 53332555800657)) (node (lf 3227941) (lf 7010609509406131847194) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3473717) (lf 747685504442744864) (lf 1335429)) (node (lf 1368103) (lf 102258474057756) (lf 1368103) (lf 1368103)) (node (lf 55531042021443) (lf 123159932829786) (lf 55531042021443) (lf 55531042021443)) (node (lf 1876195) (lf 138001326522428) (lf 1876195) (lf 1876195))) (node (node (lf 1155085) (lf 3539291) (lf 972878680890736696) (lf 1155085)) (node (lf 26941189316623) (lf 1026943867054456860) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132727140421) (lf 9371981930616901648462) (lf 51132727140421) (lf 51132727140421)) (node (lf 1859787) (lf 8117261023746805940236) (lf 1859787) (lf 1859787))) (node (node (lf 83418980732527781374738436) (lf 125353386082332) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916265447603) (lf 9298276001523035996206) (lf 103916265447603) (lf 103916265447603)) (node (lf 48934106587159) (lf 1130506870092955662) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121131093) (lf 846754801579950094) (lf 8121131093) (lf 8121131093))) (node (node (lf 51129237069845) (lf 16643981319) (lf 51129237069845) (lf 51129237069845)) (node (lf 94905178124557991190806554) (lf 9298194941127789690934) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 51133398229021) (lf 1130512368859136032) (lf 51133398229021) (lf 51133398229021)) (node (lf 211114689265784) (lf 8117459186528457113620) (lf 211114689265784) (lf 211114689265784)))) (node (node (node (lf 1155205) (lf 3506491) (lf 8117423164328507850784) (lf 1155205)) (node (lf 8486322021408760414342) (lf 1135007169977434140) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98530627489893313900199942) (lf 138553901154406) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798886) (lf 124807857963078) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9731956875) (lf 3391851) (lf 8117450202418946539582) (lf 9731956875)) (node (lf 131403519221903) (lf 1144016568389681196) (lf 131403519221903) (lf 131403519221903)) (node (lf 1062970472097464460) (lf 9298140915524447191126) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16980484325) (lf 6936723446222775697420) (lf 16980484325) (lf 16980484325))) (node (node (lf 118209782161559) (lf 12080021511) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772698647) (lf 139650057355316) (lf 31339772698647) (lf 31339772698647)) (node (lf 118761685827734) (lf 1022407285298987028) (lf 118761685827734) (lf 118761685827734)) (node (lf 7986798647) (lf 8117243013746342936596) (lf 7986798647) (lf 7986798647))) (node (node (lf 85837127663780156267462668) (lf 113258623828046) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 9150503897146556252218) (lf 1548349) (lf 1548349)) (node (lf 1135030266232520908) (lf 1130507971080994852) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3293449) (lf 846759198686937110) (lf 3293449) (lf 3293449)))) (node (node (node (lf 598057) (lf 3359055) (lf 7305757420083579682852) (lf 598057)) (node (lf 12416524455) (lf 17046683676) (lf 12416524455) (lf 12416524455)) (node (lf 5436416071) (lf 1144026463994544204) (lf 5436416071) (lf 5436416071)) (node (lf 16712016103) (lf 124809066037336) (lf 16712016103) (lf 16712016103))) (node (node (lf 5435957261) (lf 3187075) (lf 990900775847329862) (lf 5435957261)) (node (lf 11879702673) (lf 139646433132588) (lf 11879702673) (lf 11879702673)) (node (lf 130855776895174) (lf 124807187226684) (lf 130855776895174) (lf 130855776895174)) (node (lf 16040911023) (lf 8117423153333391573004) (lf 16040911023) (lf 16040911023))) (node (node (lf 5973155865) (lf 12483338298) (lf 5973155865) (lf 5973155865)) (node (lf 855784546461073558) (lf 9371981916323250487348) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 136904298930377) (lf 1130491477466808342) (lf 136904298930377) (lf 136904298930377)) (node (lf 1024123) (lf 720657309608706068) (lf 1024123) (lf 1024123))) (node (node (lf 104464343285902) (lf 123151745449991) (lf 104464343285902) (lf 104464343285902)) (node (lf 16912982196) (lf 117661435084876) (lf 16912982196) (lf 16912982196)) (node (lf 12913153249393756520526) (lf 137999850127398) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3326231) (lf 738675007592628250) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1646761) (lf 3539285) (lf 972868785286086694) (lf 1646761)) (node (lf 11745452195) (lf 1144027563506122780) (lf 11745452195) (lf 11745452195)) (node (lf 5302231115) (lf 1035941170838667342) (lf 5302231115) (lf 5302231115)) (node (lf 892971) (lf 7010429357724455305228) (lf 892971) (lf 892971))) (node (node (lf 10134659219) (lf 3178881) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 119858445107246) (lf 12282388643) (lf 12282388643)) (node (lf 5704933395) (lf 137998105182220) (lf 5704933395) (lf 5704933395)) (node (lf 974947) (lf 666610816484802574) (lf 974947) (lf 974947))) (node (node (lf 50031738724379) (lf 14362402902) (lf 50031738724379) (lf 50031738724379)) (node (lf 136901614297257) (lf 8043699250522946633782) (lf 136901614297257) (lf 136901614297257)) (node (lf 121510733373595) (lf 124804905173018) (lf 121510733373595) (lf 121510733373595)) (node (lf 2089087) (lf 7010591491709087449108) (lf 2089087) (lf 2089087))) (node (node (lf 12013854883) (lf 1144031962157006934) (lf 12013854883) (lf 12013854883)) (node (lf 17114325175) (lf 139651802185806) (lf 17114325175) (lf 17114325175)) (node (lf 53332555735073) (lf 101161714303032) (lf 53332555735073) (lf 53332555735073)) (node (lf 3260711) (lf 846761398649716762) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 6936804522011184791584) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 11677319196) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 138553095848026) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 972881979761164350) (lf 1876069) (lf 1876069))) (node (node (lf 81000833945388945089052676) (lf 3342687) (lf 7969849227131725791292) (lf 81000833945388945089052676)) (node (lf 34637770711055) (lf 1135033558256893980) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344237589254090412032012) (lf 1008926169741606996) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1663147) (lf 6789122472035066576908) (lf 1663147) (lf 1663147))) (node (node (lf 810731505810817156) (lf 139647037456412) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447589) (lf 102266661453876) (lf 103916265447589) (lf 103916265447589)) (node (lf 47834326425623) (lf 1022425976594284558) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389566517) (lf 7305793436785970806798) (lf 8389566517) (lf 8389566517))) (node (node (lf 18143888187405) (lf 16912449543) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916399648939) (lf 112162668904506) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555767837) (lf 1130522264463933472) (lf 53332555767837) (lf 53332555767837)) (node (lf 3195139) (lf 8117540251321749930004) (lf 3195139) (lf 3195139)))) (node (node (node (lf 122887) (lf 3309887) (lf 972865486348484640) (lf 122887)) (node (lf 2751782949) (lf 102260219002908) (lf 2751782949) (lf 2751782949)) (node (lf 127008023060679) (lf 139654889193596) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608413863) (lf 1022438074980466758) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 113811198713999) (lf 3285391) (lf 972881979022901310) (lf 113811198713999)) (node (lf 8781505959783715651750) (lf 14362001452) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523139655) (lf 9298185951520720978006) (lf 44535523139655) (lf 44535523139655)) (node (lf 8523735143) (lf 6936804511016068513804) (lf 8523735143) (lf 8523735143))) (node (node (lf 14429905047) (lf 1144013270459334708) (lf 14429905047) (lf 14429905047)) (node (lf 34638307581975) (lf 9371873829932193398836) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 1022420479438716948) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121032793) (lf 6789095454835348815892) (lf 8121032793) (lf 8121032793))) (node (node (lf 12819112091) (lf 1008919575154917454) (lf 12819112091) (lf 12819112091)) (node (lf 33539064438813) (lf 9371873833230728282170) (lf 33539064438813) (lf 33539064438813)) (node (lf 138553297944780) (lf 1022413883576811558) (lf 138553297944780) (lf 138553297944780)) (node (lf 3211535) (lf 972859989193064470) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1253511) (lf 3490127) (lf 855774095462613028) (lf 1253511)) (node (lf 15637749925) (lf 981896874993221660) (lf 15637749925) (lf 15637749925)) (node (lf 5973286981) (lf 8265123241897275113548) (lf 5973286981) (lf 5973286981)) (node (lf 136904835915945) (lf 124809334472796) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9731956877) (lf 3416479) (lf 118753564754000) (lf 9731956877)) (node (lf 3959857203) (lf 98967723868206) (lf 3959857203) (lf 3959857203)) (node (lf 1071970524325265550) (lf 1022398488668962828) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040927409) (lf 882782499087351820) (lf 16040927409) (lf 16040927409))) (node (node (lf 14563877015) (lf 13690830853) (lf 14563877015) (lf 14563877015)) (node (lf 66524279136309) (lf 112162400469046) (lf 66524279136309) (lf 66524279136309)) (node (lf 1117015867454570648) (lf 1130506870629826582) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2072827) (lf 8560009907512451268628) (lf 2072827) (lf 2072827))) (node (node (lf 10625756950164750401552) (lf 981902375437156438) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 69823216705583) (lf 126457528238156) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843297) (lf 1022424879364341808) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 6936768489915630878746) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1812045835) (lf 3473751) (lf 8117414165925346115632) (lf 1812045835)) (node (lf 12550758539) (lf 126450682986524) (lf 12550758539) (lf 12550758539)) (node (lf 6107521035) (lf 8265105228598277226574) (lf 6107521035) (lf 6107521035)) (node (lf 811051) (lf 666609716973174796) (lf 811051) (lf 811051))) (node (node (lf 10403111059) (lf 139647037456389) (lf 10403111059) (lf 10403111059)) (node (lf 6863008549520194945170) (lf 136351119769646) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430134419) (lf 124803965763596) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 6493974567954688507918) (lf 811059) (lf 811059))) (node (node (lf 12550627467) (lf 15033475168) (lf 12550627467) (lf 12550627467)) (node (lf 833265998702641304) (lf 9371873831031705026614) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1126020867820175514) (lf 1044959918455324698) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 8523604031) (lf 828743701605318676) (lf 8523604031) (lf 8523604031))) (node (node (lf 29140078338083) (lf 1144034161046044762) (lf 29140078338083) (lf 29140078338083)) (node (lf 4765294659) (lf 15301640276) (lf 4765294659) (lf 4765294659)) (node (lf 6510288929) (lf 1022424880169648188) (lf 6510288929) (lf 6510288929)) (node (lf 3457325) (lf 8117459189826991996954) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 155659) (lf 3506479) (lf 990876586725834778) (lf 155659)) (node (lf 125906229436579) (lf 1144039658738401380) (lf 125906229436579) (lf 125906229436579)) (node (lf 13624729795) (lf 119861129461846) (lf 13624729795) (lf 13624729795)) (node (lf 15101296800) (lf 1022435875286089788) (lf 15101296800) (lf 15101296800))) (node (node (lf 11476770955) (lf 3277145) (lf 7010609525898806263864) (lf 11476770955)) (node (lf 90671650296583557193433100) (lf 1008923970718318620) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13893198019) (lf 9298140911126400680014) (lf 13893198019) (lf 13893198019)) (node (lf 2056429) (lf 5903651734897633214476) (lf 2056429) (lf 2056429))) (node (node (lf 7748434236364146507923) (lf 229383) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 9150512897748741242926) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 1022401787338113038) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056371) (lf 792711605111881742) (lf 2056371) (lf 2056371))) (node (node (lf 981886983751221386) (lf 15301640199) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1531963) (lf 9150548930943806783542) (lf 1531963) (lf 1531963)) (node (lf 53332555817037) (lf 1022420480244023328) (lf 53332555817037) (lf 53332555817037)) (node (lf 140204511707326) (lf 8117414150532183326740) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1597587) (lf 3227961) (lf 828750298675085344) (lf 1597587)) (node (lf 127005875314855) (lf 963869282075574300) (lf 127005875314855) (lf 127005875314855)) (node (lf 1026930679425286276) (lf 138553498501216) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108474179749) (lf 124807723745348) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 112159850864772) (lf 3506533) (lf 891816086621175868) (lf 112159850864772)) (node (lf 97318524510375) (lf 1144013269854748716) (lf 97318524510375) (lf 97318524510375)) (node (lf 121509793849485) (lf 1144037459110920276) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315693613) (lf 7969714092754625363980) (lf 7315693613) (lf 7315693613))) (node (node (lf 10256777027746147745798) (lf 113258623778860) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 846777897163571348) (lf 117659824472116) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 103367511432038389123694614) (lf 1130522263255973902) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147495) (lf 972855591146553358) (lf 8121147495) (lf 8121147495))) (node (node (lf 51131384602653) (lf 17046757502) (lf 51131384602653) (lf 51131384602653)) (node (lf 105015911211163) (lf 123157785346106) (lf 105015911211163) (lf 105015911211163)) (node (lf 51132995575837) (lf 1044959918857977888) (lf 51132995575837) (lf 51132995575837)) (node (lf 3482023) (lf 6936696430122569564182) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1237127) (lf 3260741) (lf 990879885260718112) (lf 1237127)) (node (lf 3825541157) (lf 14362001436) (lf 3825541157) (lf 3825541157)) (node (lf 7896134315035445444742) (lf 963882476215369804) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1908841) (lf 124809334456400) (lf 1908841) (lf 1908841))) (node (node (lf 1187857) (lf 3473779) (lf 8560280146579838173246) (lf 1187857)) (node (lf 1450033) (lf 16643981356) (lf 1450033) (lf 1450033)) (node (lf 43435743043599) (lf 9298276025712291807322) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449731119) (lf 7231970430594467725324) (lf 7449731119) (lf 7449731119))) (node (node (lf 3825410071) (lf 963870384875814966) (lf 3825410071) (lf 3825410071)) (node (lf 105015777091735) (lf 9298122882434240004148) (lf 105015777091735) (lf 105015777091735)) (node (lf 103972048137830297584074776) (lf 137998642053140) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136904835801273) (lf 693635712783958036) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12819062935) (lf 1135020364855738446) (lf 12819062935) (lf 12819062935)) (node (lf 68723570810909) (lf 9371927876426256826426) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690001999) (lf 1130507971215212582) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277077) (lf 6936696432321592819738) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1384581) (lf 3293521) (lf 7010609516003201613862) (lf 1384581)) (node (lf 3154485291) (lf 1135019264605519900) (lf 3154485291) (lf 3154485291)) (node (lf 13490512069) (lf 9298167931624653324364) (lf 13490512069) (lf 13490512069)) (node (lf 136904835899561) (lf 8117206980551277395980) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11879587985) (lf 3359103) (lf 11879587985) (lf 11879587985)) (node (lf 3959840803) (lf 7600896323561772761134) (lf 3959840803) (lf 3959840803)) (node (lf 12396644407632502292496) (lf 1022420478901846028) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 15973843120) (lf 76972122832908) (lf 15973843120) (lf 15973843120))) (node (node (lf 14563942553) (lf 13825531982) (lf 14563942553) (lf 14563942553)) (node (lf 11511308765289750364184) (lf 123157516910646) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 52233044189211) (lf 1022435872735952918) (lf 52233044189211) (lf 52233044189211)) (node (lf 8389500989) (lf 6936723450620822208532) (lf 8389500989) (lf 8389500989))) (node (node (lf 15100813457) (lf 1026938371845161046) (lf 15100813457) (lf 15100813457)) (node (lf 12819325111) (lf 117661569302606) (lf 12819325111) (lf 12819325111)) (node (lf 6510338129) (lf 1022424879901212728) (lf 6510338129) (lf 6510338129)) (node (lf 3293473) (lf 7969822186842263846938) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309873) (lf 7010501426313609642016) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 1144050653720461432) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 136353804124246) (lf 1613893) (lf 1613893)) (node (lf 827491) (lf 1130524465366270012) (lf 827491) (lf 827491))) (node (node (lf 11476885643) (lf 3440987) (lf 846777891324133432) (lf 11476885643)) (node (lf 90673421238059478307602444) (lf 1008926169741606940) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14698504331) (lf 9298185947122674466894) (lf 14698504331) (lf 14698504331)) (node (lf 2056431) (lf 6936669403027247153164) (lf 2056431) (lf 2056431))) (node (node (lf 46731190542357) (lf 9060384796) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025198314593337364) (lf 9298167915131978907694) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726246480931749908) (lf 1022413881966198798) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 137454121795762) (lf 7305757407988951777294) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 51129505521691) (lf 15436144742) (lf 51129505521691) (lf 51129505521691)) (node (lf 94905178124558541550665754) (lf 9150611981338590085174) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605909) (lf 1022424878290599968) (lf 68725718605909) (lf 68725718605909)) (node (lf 8523817057) (lf 855765299369590804) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 172037) (lf 3391803) (lf 8117414157129253093408) (lf 172037)) (node (lf 127005875364007) (lf 12214255644) (lf 127005875364007) (lf 127005875364007)) (node (lf 56630151028807) (lf 138553766936676) (lf 56630151028807) (lf 56630151028807)) (node (lf 1062975421309026468) (lf 1022438074846249028) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 9961593089371192508422) (lf 3457383) (lf 972880879913992252) (lf 9961593089371192508422)) (node (lf 97318524477583) (lf 1144014369366392876) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062970472097464516) (lf 1144050653250650196) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1941733) (lf 6936714439023520940044) (lf 1941733) (lf 1941733))) (node (node (lf 118207768879251) (lf 11678031918) (lf 118207768879251) (lf 118207768879251)) (node (lf 1499191) (lf 126455917625396) (lf 1499191) (lf 1499191)) (node (lf 118761685926086) (lf 1022401787740766228) (lf 118761685926086) (lf 118761685926086)) (node (lf 8523800663) (lf 6789077440436839301140) (lf 8523800663) (lf 8523800663))) (node (node (lf 51131384569869) (lf 981896877879017548) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227824150619963546) (lf 138550948364346) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103322218715) (lf 1022420480512458788) (lf 139103322218715) (lf 139103322218715)) (node (lf 3211529) (lf 6936804516513626652694) (lf 3211529) (lf 3211529)))) (node (node (node (lf 335889) (lf 3457357) (lf 7010591500505180471332) (lf 335889)) (node (lf 7046897705) (lf 15435874332) (lf 7046897705) (lf 7046897705)) (node (lf 8486466157489704943750) (lf 1035940071327039564) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257893) (lf 127558583386192) (lf 15638257893) (lf 15638257893))) (node (node (lf 5435957263) (lf 3449251) (lf 107758448410692) (lf 5435957263)) (node (lf 1369121227842846736) (lf 113255335444524) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 100949364644899552838074382) (lf 9298194966416557129828) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958063) (lf 846753702068322316) (lf 1958063) (lf 1958063))) (node (node (lf 5972893717) (lf 1135007170716205110) (lf 5972893717) (lf 5972893717)) (node (lf 855785096552530070) (lf 9298185932829023305780) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 123709622509721) (lf 124804502634516) (lf 123709622509721) (lf 123709622509721)) (node (lf 136904768684216) (lf 6789122476433113088020) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 87971266216078) (lf 119855693643860) (lf 87971266216078) (lf 87971266216078)) (node (lf 138551150198964) (lf 9372080998813587701818) (lf 138551150198964) (lf 138551150198964)) (node (lf 69825364451415) (lf 137999850012710) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227927) (lf 8117288053041151606810) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1646737) (lf 3424597) (lf 7231979452087373643814) (lf 1646737)) (node (lf 3154468899) (lf 981897974504865820) (lf 3154468899) (lf 3154468899)) (node (lf 15638012101) (lf 963883575726997582) (lf 15638012101) (lf 15638012101)) (node (lf 909421) (lf 6493920523659648335884) (lf 909421) (lf 909421))) (node (node (lf 1812111379) (lf 3473791) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 113261375242286) (lf 12148170915) (lf 12148170915)) (node (lf 5839167571) (lf 1022425976460066828) (lf 5839167571) (lf 5839167571)) (node (lf 958563) (lf 6936642382528994508814) (lf 958563) (lf 958563))) (node (node (lf 50029725442067) (lf 14362001413) (lf 50029725442067) (lf 50029725442067)) (node (lf 101717107974313) (lf 138550679928886) (lf 101717107974313) (lf 101717107974313)) (node (lf 104576584816600607743361050) (lf 1022408385213284378) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 139105000063164) (lf 6936768486617095995412) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 11476967587) (lf 1117010364392734806) (lf 11476967587) (lf 11476967587)) (node (lf 17114325179) (lf 126457662455886) (lf 17114325179) (lf 17114325179)) (node (lf 6510321753) (lf 990893079735795768) (lf 6510321753) (lf 6510321753)) (node (lf 3162407) (lf 846761397710192666) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 8117315077937450762272) (lf 1597573)) (node (lf 56628540153895) (lf 360476) (lf 56628540153895) (lf 56628540153895)) (node (lf 46734412161093) (lf 125358956118106) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892579) (lf 1044959920737026108) (lf 1892579) (lf 1892579))) (node (node (lf 24740957921293) (lf 3162463) (lf 990893079400251448) (lf 24740957921293)) (node (lf 34637904994319) (lf 1135030259721961500) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535388872717) (lf 981902372551442516) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859755) (lf 693631314737446924) (lf 1859755) (lf 1859755))) (node (node (lf 83418980840614172431630340) (lf 126452897726492) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973740197) (lf 9372062977818008420398) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775721031) (lf 1130507969604599822) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121131061) (lf 7305766415188206534670) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537051025421) (lf 16644104312) (lf 33537051025421) (lf 33537051025421)) (node (lf 105016045559987) (lf 9371981917422762115126) (lf 105016045559987) (lf 105016045559987)) (node (lf 68725718605853) (lf 124805307826208) (lf 68725718605853) (lf 68725718605853)) (node (lf 211114689232992) (lf 891794096388620308) (lf 211114689232992) (lf 211114689232992)))) (node (node (node (lf 1220741) (lf 3522875) (lf 855771896439357472) (lf 1220741)) (node (lf 8486322024707362447494) (lf 1144014369366392860) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 118210990497987) (lf 139653412798566) (lf 118210990497987) (lf 118210990497987)) (node (lf 108203214782563297027211302) (lf 138001997496390) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 96216999387275) (lf 3457387) (lf 882809986878046270) (lf 96216999387275)) (node (lf 105015105904783) (lf 13690830892) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707854107422429315212) (lf 9371927891819419615318) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 8117315066942334484492) (lf 15906676941) (lf 15906676941))) (node (node (lf 12282159251) (lf 12080701492) (lf 12282159251) (lf 12282159251)) (node (lf 34638307680295) (lf 8043699249423435006004) (lf 34638307680295) (lf 34638307680295)) (node (lf 118211594469526) (lf 1022408384810631188) (lf 118211594469526) (lf 118211594469526)) (node (lf 7986667575) (lf 5903651739295679725588) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663781805736230924) (lf 963883578881130574) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 33539064504365) (lf 9371864826031473524794) (lf 33539064504365) (lf 33539064504365)) (node (lf 123160135155916) (lf 1022424878559035428) (lf 123160135155916) (lf 123160135155916)) (node (lf 3326217) (lf 8117414151631694954518) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79791760605869320014184452) (lf 3408207) (lf 846766896207855652) (lf 79791760605869320014184452)) (node (lf 15637749927) (lf 927853678659469340) (lf 15637749927) (lf 15637749927)) (node (lf 5973286983) (lf 9150548943038434689100) (lf 5973286983) (lf 5973286983)) (node (lf 15638257865) (lf 138003205570648) (lf 15638257865) (lf 15638257865))) (node (node (lf 3288604689) (lf 3219847) (lf 972886377472131142) (lf 3288604689)) (node (lf 97318457376912) (lf 1135024762163740716) (lf 97318457376912) (lf 97318457376912)) (node (lf 1071970524325265550) (lf 124807858315334) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17114718415) (lf 855760901323079692) (lf 17114718415) (lf 17114718415))) (node (node (lf 10268893333) (lf 12483354682) (lf 10268893333) (lf 10268893333)) (node (lf 1515577) (lf 9372062981116543303732) (lf 1515577) (lf 1515577)) (node (lf 136904298930329) (lf 1022407285433204758) (lf 136904298930329) (lf 136904298930329)) (node (lf 1040507) (lf 7969714097152671875092) (lf 1040507) (lf 1040507))) (node (node (lf 104463940632718) (lf 123154362794068) (lf 104463940632718) (lf 104463940632718)) (node (lf 1564735) (lf 119860458373196) (lf 1564735) (lf 1564735)) (node (lf 12913288357932669026390) (lf 1044959919260631078) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3277083) (lf 6936723453919357091866) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7379454317793767374980) (lf 3359063) (lf 990883183795601446) (lf 7379454317793767374980)) (node (lf 12550791339) (lf 117653516222492) (lf 12550791339) (lf 12550791339)) (node (lf 6107537483) (lf 1135020364117213262) (lf 6107537483) (lf 6107537483)) (node (lf 909387) (lf 7305577262904345001996) (lf 909387) (lf 909387))) (node (node (lf 10403094675) (lf 3244417) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 123156980039726) (lf 12282388627) (lf 12282388627)) (node (lf 6107619411) (lf 1022438071088152588) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 6936651389728249266190) (lf 974931) (lf 974931))) (node (node (lf 10404224881745549475850) (lf 14630469637) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 136901614297241) (lf 9371864823832450269238) (lf 136901614297241) (lf 136901614297241)) (node (lf 120410684874907) (lf 1022438072027676698) (lf 120410684874907) (lf 120410684874907)) (node (lf 8523800687) (lf 828743700665794580) (lf 8523800687) (lf 8523800687))) (node (node (lf 12013887651) (lf 1008926172224684122) (lf 12013887651) (lf 12013887651)) (node (lf 17114325167) (lf 14362001492) (lf 17114325167) (lf 17114325167)) (node (lf 6510321697) (lf 138001058086968) (lf 6510321697) (lf 6510321697)) (node (lf 3309863) (lf 8117423161029972967450) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 7010591498306157215776) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 819754091852234780) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840311491) (lf 139652607492186) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731139018789) (lf 1022435875420307518) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112709673787531) (lf 3514795) (lf 8117423179721670639676) (lf 112709673787531)) (node (lf 91277957943850287122169894) (lf 1144050653250650140) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114947084) (lf 1135026961187029076) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023323630321834) (lf 6936696424625011425292) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 98966046916740) (lf 360453) (lf 98966046916740) (lf 98966046916740)) (node (lf 103916265447573) (lf 7896044232040197341236) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641372183) (lf 1130512367651176462) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852564565) (lf 882783597659455502) (lf 7852564565) (lf 7852564565))) (node (node (lf 33537319477269) (lf 16912539772) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916399648923) (lf 113262180548666) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057741) (lf 1022438072430329888) (lf 68725987057741) (lf 68725987057741)) (node (lf 3227907) (lf 990873288190951444) (lf 3227907) (lf 3227907)))) (node (node (node (lf 188423) (lf 3350935) (lf 990879885126402080) (lf 188423)) (node (lf 3288670247) (lf 981886979388424220) (lf 3288670247) (lf 3288670247)) (node (lf 118211393151171) (lf 927853679062138956) (lf 118211393151171) (lf 118211393151171)) (node (lf 1071984270166999238) (lf 124807858077766) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 11745222795) (lf 3482023) (lf 990896377800818750) (lf 11745222795)) (node (lf 8781442908838841073806) (lf 14630469676) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232238784583) (lf 9298194958719975735382) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449927759) (lf 7010591487311040937996) (lf 7449927759) (lf 7449927759))) (node (node (lf 7896026202252887867526) (lf 12214255621) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 65425170161687) (lf 1008905279020630068) (lf 65425170161687) (lf 65425170161687)) (node (lf 48934106603545) (lf 1130506870495608852) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121032761) (lf 6936669407425293664276) (lf 8121032761) (lf 8121032761))) (node (node (lf 10805764239) (lf 1008919575289135182) (lf 10805764239) (lf 10805764239)) (node (lf 68723570860077) (lf 1026922976333430842) (lf 68723570860077) (lf 68723570860077)) (node (lf 138553499295948) (lf 1022418281623388198) (lf 138553499295948) (lf 138553499295948)) (node (lf 3244303) (lf 990874387702579222) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1384583) (lf 3178833) (lf 990882084283973668) (lf 1384583)) (node (lf 12416589993) (lf 1008918473160097820) (lf 12416589993) (lf 12416589993)) (node (lf 7047028805) (lf 8486484170782192386124) (lf 7047028805) (lf 7047028805)) (node (lf 16712016101) (lf 1044959922884509788) (lf 16712016101) (lf 16712016101))) (node (node (lf 10805715087) (lf 3441021) (lf 120952588042320) (lf 10805715087)) (node (lf 3557187619) (lf 100067235512366) (lf 3557187619) (lf 3557187619)) (node (lf 44535523156041) (lf 1022401787203895308) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906709681) (lf 8560172032700990390284) (lf 15906709681) (lf 15906709681))) (node (node (lf 10805780629) (lf 13691297868) (lf 10805780629) (lf 10805780629)) (node (lf 66524279136297) (lf 113261912113206) (lf 66524279136297) (lf 66524279136297)) (node (lf 1117012018962432152) (lf 1022424877619511318) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2089211) (lf 6936714443421567451156) (lf 2089211) (lf 2089211))) (node (node (lf 1297089471455658008) (lf 981902375571374166) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 69823216672815) (lf 136353133035596) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690051153) (lf 124806381568048) (lf 53332690051153) (lf 53332690051153)) (node (lf 3178785) (lf 8117360110635189665818) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1812062219) (lf 3490135) (lf 846773493277622320) (lf 1812062219)) (node (lf 837765199679471754) (lf 136347495596060) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13893214411) (lf 9150548944137946316878) (lf 13893214411) (lf 13893214411)) (node (lf 614443) (lf 8559955859918876213260) (lf 614443) (lf 614443))) (node (node (lf 12013723795) (lf 98959536390151) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 138550143057966) (lf 1482805) (lf 1482805)) (node (lf 14698569923) (lf 1044959917515800588) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 6789122473134578204686) (lf 679987) (lf 679987))) (node (node (lf 14698111115) (lf 15033171975) (lf 14698111115) (lf 14698111115)) (node (lf 1116994424628740264) (lf 1135007169977679926) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 9224362949183415074970) (lf 1022408385615937568) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 115457101795695841518534718) (lf 7010609506107596963860) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 29140078370853) (lf 1026943869403299936) (lf 29140078370853) (lf 29140078370853)) (node (lf 97322144410151951708749891) (lf 15435874388) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6510223393) (lf 1022425979681292348) (lf 6510223393) (lf 6510223393)) (node (lf 3522861) (lf 990876586591518746) (lf 3522861) (lf 3522861)))))))
set_option maxRecDepth 524288 in
private def p36850 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48ee91d8d8d0e9a30bc70ac7610ebe30c460b92370a9a302c2e78e14a47b1a3c373523ba4761d8c5d4523b985e48e61e08a4ca46748e432f9232a4731d240b4874aa4671d7c617923902ca05a491952398e9a155c3af923798621e346105235881e142a90ec86b0a1936366c6874b0caa19a4335874d243a30bc1da87610ea61a3c3b192350f1a30844c28c17175230ac2a685570d7a1cb46058bfd1312173c38d858f0dce0b5457c921f07ba1da43d3877ea46b1d7c6184d8da43a30bc3af922d0e8e36340ec9233a46630c26e3c2191b8d48ce3c686091841363691a922d0cd2098c90e868f0ec60f3c37383730ebe1d8c4c292331312039c16a83f91b1948d63b192349b8f1d7c3b183f91b8d48d61bd83d0a4671d7c3b18ba918620f6c5b44dc7846e371a918d0fb103926264c480768f67015c3d98886a45f1ec44658862a45b1a3c370522b8d361a3c8ad80772453011416247ed91961fb290ec763243a0f3a913c4f10b0a15a2912c8ef241647f2911c16900ed224e39785cf09ee15ac449889f106a23c41c886790efd48862e88c80a43f30bc3558ac2a43b1c0c32f874b063a18aa90dc26b077e0e4290cc6cf0581485e1c8920f0ae1485627c8409088d484e1228202a4230bec17c91aea41f20dc42088948f071d7c368878290f7233c43d485d913e21728a0c75b02ea16548a0520d908220da905c8bf115d46563ad83db23294826222863ea40f449c46c52058d0e1a0c1fa8788a40713dc2e08568a40346ac34f485591d221528cec611233947fe34a87090afd47f62198632a3f71ac43b7511f8b421ab404c911ea3f3063c0d08f40a3ef097c1c251f58132106425051f388de01da8f8c7b300ad47be46588269057226c41551ed89ee148a8f5c63d0cd947a609880768f571eac3fc51e78d661b828f2c6cf0dcd22de45b8680a3c71b2c3c051e18d9e0af28d8c7630e1a0be417d91b10b01236e27f802a8f471e8c46d51df85e646128eec2770d3d476e06184d887db1d8c1f686d90f114766474888aa3af1b3437047878d961e1a8cbc76305e6465a2aec76305e60f9c1d645598ab201cc2ae51cf8ec6473a8eac7630302439a8e9c0bb05ad474613082d6a39f0fbc3c351cd8ec60fbc3c251cb8ec6060445a51c9827a0d528b8c18922e1471e24584870055471622284d4a387184431b51c18c2e1b4c222864487e70fcc3c151bf84ae094431551bd8c2e186c11951bb8f5622cc34051b98ed21a0446c88e911651ea63d48892a36f237444651b5891e46c28d9c091030646c6246802aa35f1214240802aa24b449444651ad8122102c082802a915b22b447651ab8c32186c01551a991c2213e45f884ea34f13c42c68568a34b185435a862aa347030c13b83eb0581461609e834e8f4f461447344c78c2220bc41987a30f4e200c45588b7054a131c31b51a18e1a14da263c4c70d0122b646788aca33f09c414f519d886618da8cdc8af117e21f28c0c77f23020a7a8ccc681112222fc45b519787ce0eaa88cd1190efd4656171838ca32713bc29051918d1a1a0c315518f89f204f429b518d8ad2127c44588e91095462e30081d4a31313e429b51879116461647488d8a30722fc4025181900a22fc477517f86d6015c41487b3917a1eca8bec2f70e1e04041a7517b880211228bcc03904a207b41075177868e0df28bac0e703d145ce0248253055a08c28b8c14b01de044c0ef87c511ae1f828b7c4f90af545b606881da81f303ec07c870ea2d70bb41d540a18d9e029c05086b3011209e434f516985d60d3a8b3c03903de197c10651658e1a14ba8b1c03702c201da8a9c63d08d6454a8b0c1ed0419457e23384aea2bb1b4c23f869e8003002c00085070835454e0249152a2b7012412a8076823303dc08c515984960d928abc0f702c204628aac4830d3d454e11a802908954546025846b00ed453e195837ca29b0c741be514b806a02823f5c8d70fd5451e0249146a293094402481ed046945161569144a28f08d400a8076a28b01241298236a2871d5441688350f561ea446c88930ad615b437886730ed1445e3ad847702ea445c3d5882d111645061c986ff0add445e3ec884b222e06ca89fc20107861e9289ec75d0d6a1dba89dc71b0eae1cbc2779139a2721da446c87ab105a23041c6867d0e0144e633886750e020e3489bc8c5119e20c289ac0f5023d1e962d384190e3e0264307862511461e943fd884d226743e433f84a0a26301ac2ad512f90a21a043d488b8a25b13bc29d8520a2571b6c26e512982f605fc015512791d220b2892c7a311d5448e09e81d6a243030c0eb511f89c2447623a849ea1cf439c2c0511ba1323b1424b909aa1f31ab487c5119a1fa0e4287ac60f0e421a9c87a51178bfe127a88ac13d0a61444e176832aa223222c27884190f5621ac285510f83a20ac40e7510d8c2a18a2885c7cf11961efa884c1fb058e0a22883c761090615fa882c75d0d721dca881c46d0e91440620f802aa1ff1d8427c84890af143c63b090f0a1fb23ac87dc8dd105d43e604c828ca1ef0b741c650f584021892879c7bb11aa217a878c489116b13e42c043818d0223ac46e88b486ff0e04038837ea1df0b8c1c950ed85e60be411a50eb8eb213c42c78568a1d323a447350e789fe140401550e58c2e1b541178644a1c7171c23a84330995) (ReplayFast.packedGroup 6 0x19543828c830e9a14c4304815b027a01dc11a82d51baa2bdc611821916cd320e32387610ebe3412442c4bb0caa11342ff842d0cd626e432387610ebe1c143b184c5190622143af852d038e182468b8cdb8efa30a2641c1cf03a604cc09e9242910b341429844c1910a13024dcd23b12921d32442c705098a26e43a685311292056c44249b9a476154c442d2411a151306260874d24763692260c9491b4912f64c4922d111a141434786e70d461954335860f1c2a26e425e874d1292221425f84c11b492536440894591aa1f2a260c74d110a12fc261845512921d8c39c85ff01b2253407280e1098210cc4a283d31a29253672b874d00ee056c1bd81410ec61ce44a685470866146c4a283d11ab922164a480430e7239146cc845702a617f4695807722c6056c6a38d650a36151c44088d50f963232260c61d08aa130c6938d0b19b617e40a98547110a232c43184eb0926125c2158d1a897b195433587610ea61d8c91d8c830a9a154c03b80e105aa344426184c1097a12fc68585ff174e2fec57b8c1521d609c48cc4d118ec236646fd85b91c91320e25d8d111ac6320c7264d638aae01dc695c0e11a4613247264d11a47612fc6888da49a3f155c03b4d118bfe344460484331845344625f84c30aae01dc0708d2a9a1b10cc5ee49b989762624916888d0a0a1a3c37386550cd6191c3078e150ec21d7c71b89b9247636542ff8d05244e155c03b80e11a3e13147204d058a9a308c6148c1517f61afc39685d108f243ac3198cf1a41622424dcce37131248b444685050d1e1b9c335861d1c2a1c1439c874d1c7617e423089491b2a03640a989b90a2614cc2a3815b110a01dc46580e510c633c42758497092610ac71249b99c2a48b4335868f0dce262444685050e9a252425d8609244d26ae2a3894d910a232c4a5c7e303c125260b29238928b2eac1df8ac48a0b1a3c38c86a30caa191c30787530e0a1a6402380450096135c4dc83b5128a1d1c2998967131e1afc4ba84331c6e38ec39991fd115223a445088d90c421da42078583092a141425789aa928f1afc39a91fd11560cec461c8dd11861c024a2c699008a1a3c02584d70092011c3b0875f0e0e1d341a88945128e35946828d630986259a4a3c699008a1a3c02584d712ce251c024804512920cd46e784c31a1925266f584c31a21251e02580491bd20cd46e649458a7225444a4894d128a1af42e8894b0a9a251c27b843312b526e634c80450d1e012c26b8049008e1c1c4dc83511c1238146f18d151b8638046ae8335248b130c4a24e099c121d8c4ab49b98ec61d1c4dc89571c130efc49249b98e0a011c02585330d32011434784d71c0a382468a8e011aba130c28d89b8a45748ac55883bb154948ae1df83c5163927c64f887ce9107220c3e2c8d70f89489e6418e40a44b1ee43d741e38fc6078a659c5891965252e4a5878d12a1317664e85a518b932ce2c9858f18953236076812699071d7c6598c7d98fa17042e185c5190531f663e8c8d0b9a32ea63ec5cf0ba231f2659c7610ebe48946628c85990a174c65952258ec21d7c63d8cb7996e171c6444c7b8b92172c63d52218ec21d7c8bfcc29182a173c6044dfb8bee30542c78bfa911b1a3c44686e69b8f371c6fd8c670b1a32926fdc5850b0e314a6e3ccc318c6166464f4db5987a0f7457f481f919e207a6d8c721118b233c46287009a87232c4424a0991aa1eea4f8c8cb0fc5271e4e392211969271e2e785d3190d223691686550cd6191c4c48e15111a1d3491289c700d60dec0b2816102b60ddc3b189fb0c3a0b5c10989f1186927ee5d783db16dd27c63b183cf13f60ac430787530e0a1a64347853109b227c460849fb9b6a350c6fd8309166527c639686bd13e21dfc47788bf115e47f45f949f18b92174c3048c8a938f19ac32a874d244a191c30787610ea61c1434c868f1b620b54915807722a20f5c1588047141214cc26b86bd0e5a27ec4e389f09b6319ac32a874d244a1d8c6d88373175e267c8bf8c3516de0f746e34db18c3a1d8c1098baf0ec60f3c5648b33076e08046d852258ebe30f28cdc3d91735256e3998521233618ca446c75f187a48b43a386550cd6191c4c4860f1c2a1d8434c868f111a155c2a689fb1822491439787530d321a3c3b180450092012c4ad8a09244e135c35e89c78efe48944e352458d1e1a643b089fb182201dc0709244a48f21843dcc8d70f71491634c868f09b22fcc2268c35086639024fdc9fb0b9e17444f88c8100ee364607084d893f727ec65a80770ba6038426c8c86911b48b43358e150ec21a64347888d198627ec6c885cb0b92321c65a84d90aa649060708076911b309c91686550ec6171434786990e0e1d4c3a3888d1b2145fe03b82d515fd364670a922d0cd648ec9204d339b0a342c6aa8d811a663644120803d019e0cd4017845b22fd490e03b82d507f148fe2a9923ea48339342ff8da4a47f01dc2ad82d507f248f609e8350a477059c91cc0e700ed489e38383d707b60d345b7494f87b60f74571488d8b8a011c02280490096256c504835109ae1af4396894f138e0f6c23c877f11d62374446922713b1262634789892467197c37049899c2a1a3c91d898904be19ac3714e158d1e363633486e0931348cc6c6923d185e1d8c91c8e150ebe26144c4923701ce182291cd2391751)) (q (ReplayFast.packedGroup 6 0x266c01d838900aa1c743aa8985125e255435183bb11ce1da446c88e9105a36941eb83dd1a55239e34a80350076160c25b895f0b4a25aa457c47921d5228e02c80670c6e46f430b8063006a00e4497898d114624cc400894105ae248410c8dbd19ca0a0c6d448a38c6e185c4c6892f00b2019c8de8065006e00e417f88a312820df410c8dbf1a6e0c1c6d4482f832235b2410c037007234f46d783071bc120162198e3e8c6f266c01d8389006e016400a803900ce01546c08d650eea18dc4c2892f12aa24cc30786c504e20f74400823112820fe46ca873105c6263410c906f2096187c31a88ab115e237445f882f104246541a083b506ae0cb231bcd650eaa00ec1c4806300b200540338985125e24cc30786a30e321b144008dc3046225041da8d950e620f7c16b8921120a26341338d2304321da447088d9117e23a440288af11ce0a9431b86350efe132432389651b9b1b343714dc3806e00e48894d9d9f863d340c88e9a9b03266c01d838900b200540338d81046236544c28dc3128224bc4c6821900b2019c00a82311b39370e1e289209b3b0bfc01c8d9d1241136e36684da9b4b09c487b4d9d84020f548244d999f823a640c88f4a9b2b19542734d8180760e246c088a3130a266c351871d0eaa24bc4aa83dd077609c416e8d85871a358e41688e911b21da469189049147228c01d838900c6019c16b8d55130a019c02c80150466018c16b82f305fe24841008d6307ae0d540dc83d50ab9360602a8d65a3c6268a459c6551a29228e01d838911462612454cd55042a0b1c14f48a393360bfc031806700aa0b5c6aa88a3079e00dc01a803912420f14100900d1d5e3d7c0ce89049147018c03382d70d46183c38e82ff05e634cc4d18921078a0804497898d0d8a099c3968d6307ae22cc34986e30c8e188c45088a311d2233c45487fb0c6a0a4c1444d63925e019c02c80150466018c008803907ce413482582951e0603146aec6cd0dcd355632a8d478d921b8a699c3e90f0d34ae3c389a2931300dc01a80391311349e27b85cf0ad5216e45f885a9a4700d401d85830b5612e44af4d1b9a2e3a7c0c88fc69a2f06240ce8e8e9a2b1b243704d0b8a521c3a67ac2fd0e1d338e3ad827107b20e324d5c60122e926267b0900f033a3ac247cc30d114b229445f881491670f541d5488d8512221645188cf0ff5220634986e690bf460c4194827a26e1c02400c03700721f9617587e48fcf23a440047e586e60ca23ddc2011b5d1d4e91280568a0b018c03382d689cf1b2432044bd8a9a1d221c4c6150cbe18a20efc8bf1149015602a8035007648b432a864713121a64259899b0e321a8c30787610ebe1d4c3b18979134625544c6895f0d7a11dc2c9896b083213c431088a1114623a4467888b1166237c2b7868107121da202ace15245a19ac34786e71312223428289b903be366425e861d0e72139c3a68d850fce01dc06380e501c21f946718d0b05fe00f403d80af0f7e1eec46588d5104e217c44084e900aa014c1b648818ebe1d8c3c68bb115960efc1e98d888fcf3614383873900d605040ae81631aaa0b5c3f28329041a45840148d8106a2109c19a8d3301862d7a273c66b0e8e36742fc84e700ee0dec3f2c76324560f3c6c444e7818e039407084e719c6342c42f807b007a23543dd80ae8f2f0fc416b41df897a2624916888d0a0a1a3c3738e1503be22143cb81510fca17ac72647e58cd61f9433586990d1e348c06581e10fbe23543dd87e71c6e136444047e79a461a643478043085a135c5f5855700ee039467a807b015d1f9607080770aa6155c9108e4c8f2f38544c4860f245a223434786e70a0a12f40ef85390caa19ac32387610ebe1a642ff879701c201dc2a98557244230245f58c29182a308c27b86bd12b610b426a479781b217fc70a89890c1e48b444687190d1e1b9c28284bd03be22140a886a30caa191c34c873903c21f8c3f287e7119622f444d882710ca23e4274879700aa115422d836b0c421cc445088e911521f2c26c8bee8f971af431941df897a3854916866b0d1e1b9c4c4888d0a0a26e430e86990e9a1f2c0ef80e10c1226aa3e5c5ff0bfa39120efc07706f6056c0a091631a2a39146a38d6501da345c3e581de9a2f1d8c0cf83d11c091f2e01f87df11aa1f2c09385191c99345603b814101b23444273c4e909ce118422a845b092638ec7168401084934460f08865117a1f923d8c8cb0f62015a434c86903ba20fc3f44d0589d248bc02b48858cd61d1c6f585ff110a01dc070875f0d321a3c4d5854d1a0a13645fa4d058d321a3c26c876117d22f9c2e78df6935713645f548859bd617fc2a98557244237da260c8a3119e237a25ec4bb1c2a48b434786e71312223428284bd0982220632a917b1c5219ac4dc8d99089a144c22480290ebe1c1c3b18739110a0ab46e7804113561d3472281530bfa11742a3888111aa1f2c6829243026605846b28c8d1a8d34161978347025635924d5c66b0e8e153491f42ad855a08ca442cd990a261ce44428d23019626ac7228c838a5a07524d5c1530bfa11744d548858e0a2212260ce15097648b432a8989111a141425e844d0d1e1b9c33587050982221607080770aa604cc29844c19c2a2624307922d111a1a3c3738505097a19ac25d8655089a112426088850bfe00a4216866b1372) (q (ReplayFast.packedGroup 6 0x68470248cf833e345a466c75b1b49232e01f8c8c8f9718443e542ad80920ab2464c25f1291231e3ab8d2691831d6c90d48bf8eb2480a45ec031242522ee0ad917691731d648d3400188ba000244fc25b22990e463ad83908c43183c3104113805e044a319c6110c6508160188204840700c4101441d8066107220dc0330835026e016809a813b00b404e4129807e04a2093c03f024d04b601f812c825700fc0954125807e049208bc02f022d02b601e80ac816300f405840af807a02ba059c03d01650876020821c843f010410f421b8082086a08ac02f022921de3ad90ee886b010c21a46358c2218d2436c8dd10d91ede47487b690cb23a443b481b91d2206a007c8bd001d211e45e88468feb22f43fa47c1917a1f02424c8bd10c9211645e88488f3f232c3cf4841919621123f9c8cb0fe51f3e46587ce9033210440c47ff90821ffa3eec8410fb921fe44f887e90e7227c4394851913e21423edc89f0fb522de45f88b687ff233c1ff489d919e2332409c8cf102521be467886e907f20fc44e4889907e2222458c83f11f5226e44d88b0907b226c41e480f9136203a3fbc89b0fed1e7646b879c8f3723543cd489791aa225a41cc8d510711fbe46a87ee8e0323243804843918e1c023dbc8c10e011a0645d86808f6b22e434043ff90860ffa02bc7b700ad1ebe3da80568f5b1ebc02b47a18f5a015a007c7a1001d1e7e3cf800e8f3b1e74007511987ba1b143ab817504e2446241bc837108223cc3bf438d8eb60e321cac75b07290e3e3ad838e87271d6c1c947698eaa1da23bfc7570efd15b63ac856c8ae31d642b845698eb215a22b5c7590ad515be3ac856e8c47183c31146258c1e189289fc6ad227d139e30b84e6a2af1acc6ae48a38d66228a02ac75d00a9454e0259214a28f1d748fd51378ebe478a89ac0e52295444e30a91bea20b012c8bd51038db6468a45ac761116943de3b0916ea1db1d8c8b550e184a24582869c03722ad41be12b9152823300dc08c504d810a452a118c049046108ce0248232846b012411a4239809208e2225c04b0895113e025844e8893012c22444478096111a226c04b08991e163af87848f031d7c3c047898ebe1e2211bc049046d083601c820ca0970124876457d8ec215f22bdc7610af50ece3b183b28b031d842c045798ec215e22bfc7610afd41262d891048ee31d743b840a5806a0292051c035014507e630d81f8881b1864206411f806e047a08dc0370235031602280c48c8b185c322500f806e44d209fc047027d029e01a80a6823b00dc08e4121806e0482315c6150c5518b630a862c8c87185c32146418c2e190231fc6170c7d082e01c820a842700e4109420f8072083a108c0390421109601d8424884700ec2114429807610a2213c03b084d10ae01d842a87571d8c1d543ad8ec60eb21d7c763075d0ec63b183b08c5f185431747738eba1dca3b7c75d0edd1db63ae876c978b1d545e24e3b8eaa38ea1c4c6af07113fee3b091fe9f8701248de479b8f36003a7e0c4551a093e46225861908121c3a7a5c70f020e3b6a781c69704fa09ec3878ef589f613f40154edb8d2e1a5404991aa9d63009c00f84909d33102c248801f0a05395e35e86349b2b185c1178d94978b1d643ad8bc49c9b1854315874b04b637ea724c65f0e91391635382010511390617983e7239138ee3ac8757199138de36686170caa4822704ce091c5b012c29a4e298d821cb43bf4cbf8e5a1cbc65f4e25838618226f1c3771bc53856870905f0c3e434a314d1030c512c4636286bd1621382629a853108121122695ced51f1a067481a448b891603040494d1f82ce07a2631c5551a3d299e6958a6718a616446314e058312067474a4e0182ba056c3a64dfb8e921d2c0b4837c9bef155c3044deb8d9a11fc26c4de98aa614d26f1c37500ed375661a84331821373e6e781a1034a39f26e7cf9f033a3bb26dfc66b06ea1d2a6decea11ea606ac81a4d859f363bd42618f969b033c6c86084c321753596023804906a9358e2d384191a4534ae69585a70b2a327a695ca810b1a2a42691cf911ff6064476d48e786ee04c41a7488b8d9a3632416c6110d821cd410c86348f570b1c37547878f5620b231bc52b0e9915de30788a11022188c186864707db0d5c3a543cf8c2e365202cc99b0eaa00ec1c480550c6e0f3c4c2893312421a8c38c8801128201644aa826b077e0fb43c389a31ac646521f6c2e312420efc135803b0712261438c86a30eaa0f5c6c24059900200ec1c489850e321a8c367875500ca018c02c801700ce01a413b83ed05da370c4d183b5120a348c3b488d911d2222c1f583b302d606044bc8d2712e215dc30b8709228e0b140e280c3089214da2bbc69f02d61c3c473857712f1239e34f870f08e613b42b743cf8c6e1b3c4cd875500760e2401b803500720bfc38e898512421a8c1e2820111ce0f3c4aa8f5f1d5e0b741358d2b11d220b41c98191120934ae30788a10ff2188c1448647058e1b8a473c63711ce0fb44d148e785fe266c49083c500760e244c2820111ce0f5401c90530efa415a473c3eb0c6d1ff645f87fc914700d401d84b88c6f266c3aa803b071200dc01c86370c2e1c2c4518d2b130a24bc4aa898d11ce24cc351871910020cac1948941076a0d5c1ec82e304321cd43b48341103e237a695c8a30c6e) (ReplayFast.packedGroup 6 0x4f429a42898d5a1ff43d582889a2b193c68a539f83ca153c304539d8e7a142a9cdc8b710854e660f38608a72f077c44853958c42126c9c9c851114d4e4612e8212a71f11bc215538d85b61eda9c5c6510e9d4e2642d84caa70f0d5c29c874ca70b0bac387538383da08c29c0c37322d14b963b192e4a6ff19ac02c8076825f009400f812f2665040607c937481ff04fc08080ff0e1d4df69b987a0a6f7141c08bc0ed022d12e63418691096512b625c86890961129e25684a70d3d21a606c886909c94de617782f506f94dde17c827b07611f26089836510561f229bac15f02354dce4a281248c7300b406a87a089a718e42698448a6e3059406f91f28003000404e536f8e8e11c4336862f0e8e4db6357866ca6d70494006821aa6d305940f4536784c21d429b2c6830d2212d244fc165113d4d8e0718d1ea6c30bac1a651a1827a46848e4404f8daa08bc320404d809a013c3a18368939f26d42e889cea6bf482c421535d82061c3a9adc0f702354d66313842691331f0444c5357810a028a9aac40121ce1944213535398522f8c2cf8c3ca6a31e2c3c78c26a69f1e4461e534d97e22fac3c78bf4816301ec058534b8e160d429a4c4890b014d1e12c820ea68b096c10651f3807647ca9a1c0c307f14d0627c8530a67f173c88c533d85c6349a99dc0cd0196406a99cc07f015d3bf606c80cf1df9219e44d8866a66f1ebc44d864c96872d0c5ab8723195d2d0e38a871716854cd641f87d4a6673bd429852858e3a4a12998c70d0a61439e23390e6a65f0ef4511532da65a0edc1dc8a16a65b2ac41e18a38a6570ac4994c0e105ad4c9e1e38a16a64b00ec01a84b2a5ff1d8c97f42df82c604820fec2df03fa0c42988c2f326214c8e29d811109de1432990c0e3014d4c7e3e287cca63b1b4c34f531b81ba029a98cc6c50efd4c5e409830ea62b0f2c176876f0d160ec2989c111061d23a6270911f11d221544255303849247c2980c3c924731c6c91c43e985e60fa498093028c4b1a94312531187ca09dc1d9530f88ee1282986c1110a1d4c2e8ec87d8a613183c87753079e060eaa982c22f06a94abe1b992aea6070fa43c453018d260eca97fc2f30e1d4bf62fc849aa51b14e494652fb83f6103c3174da58d8a369297cc6d3088a18fa97bc2010e42188a97ac2db11894bce33f8394a5e31be43bf52af85d60c9a36cd2af0edd0fce36c83f2a5df0bd411952ed86e61d32975c2eb06e60c92974c5650b710c36100830ca5cf13c42b5462588321892972c2ed1e0643b2971c4790d8e133a970c39f0e1d4b7e8e3869e91af0f7c46b52dd9e060ec296dc47f1f814b6635b910ca5af19ec2b452c78e3a1aac96352d590da21e2969c08300554b460ba8892a4db1c7493652cf8a7a148a966c53d0a154b2e354923ea5930bb41d852c7878a1da2962c6110e6a2312961c2ed075943be36390eea58309f41d752bf8f6e236295ec7b10f7d4aee03a80710ac54ae633e9262a56f0b8c1c752b581c612ca959c255046d4ac6323862aa55f1a0c3c45201830a060c1d39200a55b05941c152ab85da0c9a935c4ef24d54aa60358562a54f1adc21352a584d60e42951c6db0d3d4a86277850aa53f0bb4387529d810e452a94dc16500ed46e624191b8a53316b430352978fb606ca94ac70f2527101421146d18da21e02948c72311894a3e0ef8620a51b191c3a4528b80420bf2321c6510c854a063d4856a8c8718fc32186830daa444c9408230a5131b5431f528783e2082a942c111078e143c941c76910e6238a940c1ed0c5549fe2008446a4fb1a9429d871f09de166420c850b093649ee4278870a4f31c4c27b853d24bd49de2d9922ca4eb11c431f52738aaa196c3a440b784f202dc160527184ae08c2937c3b50edd49b61e38768a4d714f429052698d6a1db2933c46908d61d22314c6650c51108635b84212219499613b82c4a4c71ea438052618d6a443292fc419249149763a584710e99496e23a91a2a4b305a42b1525784be0df292ac2c1058609d411a52538a4221ec44752518ce61da2927c2770755493691f856c8aef08042bb480f8f5e203c167524b8c9245863529160a49316348bb88b8a48716cc303524191d646dc45c523fa30e1da291cc6ab0ed148be4a287a0a45b1ae43b6522b8d121db2913c6010ea1489623f84d4a4431ccc47788ed241621ec3e585210c8e14e43a8521b8b0e11dc45f52178db21e0290ac6212427142c43988a6a41316dc3b652038d7247fe2d8876ca3fb138447451e384e2478a8fdc4890b5e15e28f1c3c10ed2481c1c851c590b622428dfc6b90edd46f627b859308ee15a28dcc5ad0af1469e3488780a3471d5413883c12371463612c8212a30313c48bdc4790ad145de285916f90de223a8b5c7af05a3203c168516789f215e28b0c4190c4145363518768a28309c41ca51398dae1e0288bc4ef10b3216443d8520a1df099c45b50e78802112a871c79b0f4122e623b88b88aef1c842bb49478c22251a263c6c7098d3f0636991c49caf165488b4e2980863f02702c75b242d36963ab91809a671d648c64d278eaa44e24adc61112b5345e23b914091271d6c44940a1806a0282646c76121cd252612c91668c53185431448fb8e6647f23d2c6ad0f4923a635f90e291bb184472b48d78eae38a23afc75f1a650fce3af83f291ab)))) (q (q (ReplayFast.packedGroup 6 0xf6c1c654b185e252c2a6cc19d1ee504560a781148843198421054d782ea15b2a6ad47d0c7d534e2e8856ca9a3483c1c954cfa24a1dfaa66c4710ac5488e12f9222a997096410554c982c25182a4bc423292e109aa47c46f291d4f7628b85e329924f742a254c98a2e12fc21a54c7807e05243d854c580ea01bca61c6cf05ad530631e8448a97f1b3437294bd8d121362a5dc54d0a6952e612781550f6152de072904ca1e743cc2724a918d261a7426e4a7995022a3c53c859b152152d63b785bea9670244047869ea9630bbc01554af8d9a11fc359869ea7ab32340c1802aa4630b8c1a192310719106e9ea841aa53f1d8c94f52a18b4a4a8224dc475093552b693682db257d0b0e29a86370a5d0aee1618693057552ae87694a98d161dca953d2a7096912c625884b50d6e4f5aa52c2f3249d03ee0af811b26b603ec2bf4cc381c64132540d4a50b0a162c2c48a80993b2a3c64e85a919854efe38693bea1af435c53d85a514bd435e2d585a918953c9e79390dd0986435aa53c1bd0af95296a528a970b1e29eaa52c5970b223292a51d1f1110e151aa50c42328fa100c26a549f8186136aa4ec6af0c554dce9b98824a937111ca2c844a813b01ec04e549980e201b40f4409d81920272a4bc6b70c555256019845b23e1524e2348076a6bb04149ae549182d2519a31dc63b0d9e08caa47c6270cd9523600f914aa7ab4f542a2548ba1e613a23f0c7e103b952260b4838293e327c40f0548788de109aa42c46b0895520e0b4874708e2157aa40c0e3014551fe071914aa8fb10042338422a8f7035424b809ca8f320ac3e9547784aa0df2a3ac68909b951ce03d80c9015d51c632f86af0dc551be2348446868b0d14387546d87d650baa35c25d22a151a68859338a8cf098c1c2546581ee5152009c013003601da17ec1f105f9518e008801900ed518607c811a862f0c5c387545f918622ac8e1545d81f20472a2dc2630cd951663698640a8af021c044869e9dff03640678efea6b311bc9ac53d184a24f426e3c295015932ce06e914a98bb00d4071807694bb1014214459f94ba167a533c6af23ad167e6e38c5d0b36167c6244a5d9966371a15aca67056a515c2d485a514b9515e15a8a790b56312215ac5970b1e164c52c42ab85560ad434f53038a36049a441c0ef060e044a147c029088208ca143c2870cea0a3a018c031029200fc2329302822b04544418544a8ab058c08d513180de44c2a29c26304b618aa4a5c0d71295514604682ab0189513e03f80ac919f233c734818d1ce5510ea2181a3031a337a190c11f02360c840b1874ea89b022c8d553e986e64fa2a25c04700924d2aa24cba7288f0f6c5b34d3b9a6a36b46f083091a7551160658d20a873050c07681249c9f50e4719845b1c9d510e6b8818b19cd026e068807d01354d1e30a861b268d510606d80cd1a4150fe0ab80f5023550f60ba8bac9a7b057c0f44d35a87a34f41818d34a87b0c141838daea87700cc0188db6a873118c22f8e26a86f50dc0cf818d1a5d50de69e81891ae150d606880d919e5298e531864914c150ce2548428a86300bc0198d448bf7393c2fd8e58a85f020c062542d8fa2049aa15cd8f031235caa14c7470dc1509e45b88330725509603980750709508e2838d4ea84335042838e18a83f057c090541d871e06c43ed8834a837049c4a68544a83303dc08f541791121522a0aca41148a10645265413964a2cb420c8b20a8232824056540f9846192461053e98c2a186c9f4540d9be21d0c728540b803e028aa04c145024d211e42387d0a2d7035c8b55407808600fc6b054058b162fe29f8c4710cd9366e05d84d88beb17d46cf93f11b3517d6a0285fb0bea3942a02ce470be2390aa01c393280319fc2b753ff8c2a186c12e820ea7fb45bc28652158d4a106490a53f58cd601da9f9d3f327e94fee2e093f989ee15aa9fbc6150c32109a9facd970bf2366a9f9c5fd0bfe390a9f8c5ed1b2d4f9e01b93e6a7df1c2c30b861b069e0d441f88232a7db018c03281e8a7d705840904cff99fe33dc0ce8d4a99ff06840d28cdc9403397c0c78cfe92971ec44a549bf82fe05ec8d548058d1a1a543848617008e01140258a010a6e13744f18805137d4fa612d820e9afb1a343734c858eea31f46424d6b9c7e395428d8d6a9aa3098c1be4cff9afa397c0d081a51aa233fc9f3c0f7010a46aa9f2c68d0f014f8e44a920d071d4f8623c856c900b174c40251eb88d647aa3d9c7b30a894f7e341868b05814f764228886a7b70574296813ea7b311a42af51eb84ae47aa9ebc401084d4f564238886a7a7122426c47e18fc21f14089498784aa08d249ac63d0e91248e49a89230402261a9e8c1ed04150eae17c827b075549c632292710c7d4f3e317825d22194f360b18118a797039425953c9808e01140eb53c783024f168d893bea7874ef41d853c1890616b42be53bf83024ef41d951b18e1a46c29dec69d04f609f464653bb81ce347a9dcc64f22194ede27b8570a72b10649ca53b58caa1b829d9c6b125970f2c3b746eba37a164c96546e98dd61a0c37453b18c2223ea36bc6d7239d46c62c0848f23614ebe27c852ea75b08b41a841e38f62078a9d5c4750995472e8e581810d3a0eca9d4c085075d457630b915ca74f120c45a53a583024d229d1c48909a94e8612c82d68f57) (ReplayFast.packedGroup 6 0x158aafec1230a454e36395938cabef1614afb442b88da10aaafdd12f093557e601d80390c5d54b6a969560abef170c8c0525f89e2497a92cd42524b155b6277956c8fc306243f052cf89de4b3aafac5a50b5229a2af9c6110d7e11e445b55f1827613f408355ef8c9e013a884c6af0dca442431555ed85e60f9ca86817d1aca05e48d555eba8ae0292ab8c8d923b2551427888df10de238442795712b2557a68da95e78d2a1c3aadcc2e30e3656e2af2c3e7278d578e23294a2abc306049e051b585de46d2aefc6d30c7d5776a58870eabb71c6c3aa84ef2add576633e86fd071956e627795b8abaf048c10a8354abab50fc9c055d386e61d3aae8c3b3075e0bb41ea55cf8b1e4b9aa90c58f2a41573623187b0ab97064475455c98832126aae3c1812a195716a108e1eab8709dc1f583aeab830bb4a8342a3808200f415155bf8b9a4602adec475116d496e35486c724b556ee36388b6ab731cdc69355b782ea491aac5d12723b213c40ba958aab6b01240258644aacb086c3fac7f50fa14cf6395933ca48f13c4ab244e5a48e1392871c1ed046509ce33f8273094200b487147e181de052c3f055b3805e00cc287556f8c2255ba07cc0f9023d56c6244857c99eb009c0148cf4ab5f09e413a802aab5b1224a8555ab87e24c12ad4d20b2761569e05c80e88c431a9c31055a5801e1f428f4c1d303a202e48f455a3a726564aad0c50b2b3f21cc380559d8c221afc45b559b82ea40acaccd20f0721565e27c870eab2b1afc8dd55938b1a4c3aac8c13d03a1563e17b802aab1b46dc87d958b8ade19fc1c852cd89de4b32ac4c085030d40ae0ba95449f0340ac0ce8f80a80747648939402ab0f007c08d55858db61352ac1d35d030d4c2eaa2930b0369560683e95391d9955fe41e87d2aafb42349f58f86a9a35344aa2557ba3b215baabcc1891fd155de41895758ade19ec462557389e205d4ab59544aae30644287556f8e66231246dd3c1237205fc0bd88daaadb14f4286556b8eb6223c44a88c5241a19f41ca556988da108aaa2c58d2a89559e27885912acb11e42b755578b1a11dcaab556384ea08ac0fc44b1895a119c25855618c5e558431552cf8e524b3aab0c46f0845557e23f84b4a2ab1acc8aa52f58e564bd2aaec0990d5a0a2aaadc07100d60b5aaacc4750941555e8cc9544aaab3e1c766819d205d554e35688b6aaa3097c16b554f835206ac817554d88061242aa5c16126b5552623c8570aa8f01b403583829ee34ef48d883b09d770ecc349878889573dc47ef81911d75129625284ab0d3d551627895429d833fa4812818b1d8139fe0cf81a31cfd550e23b856eaa83515c051553f833e068c738553d8f6e2282a9dc47f2a1554e607280a6aa6f1a0ca9ac691095d54ce2018428aa63097c1c1552f88da109aa54d4a90761440635b910d220218aaa96c207005552961f294a4aa574f3ca8d8422aa530faca7e4dbd8ca2190c315862d08ce100435b84229a5734ac6de81a1034a39d2a93cf7b1fd2064476055258096110c01553d985e646147208255046549d62af93d924e9548e34885809be7413425a4def9be637bc3db4c658b4e1644632552189e215baa8fc047008a0752329c65304b218aa8d6c40b0a05464611482ba826b1ad49e7803b0c2a1c3c9ae91ad080a1a7c2818135069a4f4431d9190826b1ad4a29820b070a464409a863b06a954762af815d02d20d4aa8dd3cf00ea11bca8d5113a22608caa8dc20b0c55546625684b5007646baa8bc75909e2230aa8ac3830651544e038825502360ca2a88c7370c2210cca2f8701067a21fc2935101840e44029e7c62f279e082aa87d20b2385543617983e707654f5e35986cd08fe37ac26a8cb327ae12caa85c6db23b55426176950702fa05e48d58e4104523bd494f550784ee0fac1d9550588fe1acc6f58cb30969540e23b8681116e48344488d16aa031ea42b654ff810a0292a7ec27721d94f0e05d84da95a706049e14a7f94fe314404c8ad2a9f70b1c37454f9890615f28dac70d05e246d42c054f78af615f4280848f005553d627f848d0af153ce359848323721c2434f54f18d9a1362a13c75b284d53be352860f0402099c1e191bb0ff243e2a76c649105922a645483cea9d7439402794e988d6111a926c4f92371164e23b85932499539e04c83c31d5d4ea605280872751517e308945ea6ff19a49bf52dd8ec64b72983c763260d48063b192008837117420d47c9829a1f22781c7631e053e460258f909a6711dc69954e58d6e3452a5cc46529714a8638d92a09b8f01fc6e3412f80ca04ba9b7c26326dd49262789248a4bf1c7c92f5171805e45c2a6dc2e329b5220e0a68882a6f718549c2463b84ae18ea981c14926054dc61319370a6ab05249bd532f88de4d52993c3b7265d184e1e2932687ff184c1ff48fb8d7e23eaa47c25d291d530623594c0a9570f2ca55546d81ba51b204dc18b0135134e23584d2a6c30dcc9b053b18d7e4ec2a71c6af1a2902c606480b0a60316a498054e184b2083299dc0cf26753bf606d8efc91bb1cb446e48cb8286232a3e5c72d0f950ab612982aca82303341679411101132ce0418cb2a70709449c154df82be4d6aa28c0e128a14f5e23393d6a85f0374a17527f88ce49fa02ac68700a944162339104a1c300e487054dd8db6030c16254db84d6)) (q (ReplayFast.packedGroup 6 0x4d461086a7040244fc5ec87272c4a3912393c7151122223c0ef886f1026188c2868743062504d61b187251496593c4be898105d22e9c23e8b2b02220bcc0ff859109e215943ae87150e721ad478183b3026a390410a93d1045a597c315862f1846191c207863510da143a1b1c2e906c511f61e592e488431a9c3da441d918a1ea433d856e882b52cc0c342e985d207fc278875914962cac0ba81110b220ee4b26873b0e4e1ca4ab3856f184630245f584731f810ba621081ff18120ba41eb8a4b0b2205d41fa8c2911260ef456042e988423024394853d03fe292c2c8817512fe25ec17584f10eb2593c1978715083a183c3c28c290b9e231cb168891111e2f64437887b118a1ae4286850b23da0ba4173841502461dbc1da962122322b041c58af728721a9c98287cd18461e7435e847d116d1076525859102ea3024278832f18421ad43c28c290b9e231c448888f0ffa21bc43d850d0a1647b4290840f08a60ff431781fb15820ef413590f92872211c20e442188421874b2781ff0aca292c0ba880307ae1ac43b783b524122b041358391106a1ea4ab38e45a7ae2faa401c1ff1496164421084f12c9e1e146148a4b02ea26044be82eb0eba1ac43b783b5158209ac09e91c9042a391440188ab2c8a308c30b86c9260a08b49c28af71dea0f7436282a5296602a40eb4e45a36e56343be856a8843593c0ff8e4509e21d745258c2102ea164430a86b515820ef4135842107ae566c1c88bd9106a1ea4adb8beb0d9a52bc6f586e10dce02ec15b866305ad108652582eb15820ef43ae937b09f61ad40ba897d0aca46148e482151da60c7431595610c8e193c2108c2315ee23741ee958d11553b4e3ae86152992292c1758ac1077a4dec35a898112fa1dc419585b7040e108477a911315ee1b241ee94b31fd93916b068c289c5343841a84885910a391247dc085290121b643688aa8aff080497b88a50621105e77a853283ff07fc60a8417174e593c3588a4b158215fc595913f2c462f622bfd2cb2c9d10a624185b10afd105eb2786b114960e1c30e87151582105c1de826b079a480c3b68bd90b06106404c84292c623024277853d0a1621c4468c1df0ffa4584aae864729f510a630c868d085258f220bcac114960ef4b278417165644fc8248bd8882f2b04525861d05d61dc42d88bd9083202643d281fb064a0cac1b8811b004e007c21480a51d8d0d8e614875f174d0b2e394921c83ff59841da964f0e2a25ec5258c1518421ac430a8417174e0f2cb348ac11656302408884ef0a7a1ca43af8c292cbe480c9348bd90b060264356850d10e221d4439884f0ffa482c3ee88d1036a05ac9888af704ce43e4aae81fb03fe0b2c315862f0c8e193c20787451846128c1b1861111f638a43194417870e0f3430a964f226e30a4b2f966b0b622f642c187250d62292c1da87150e7258c46048559158213bc29e826b25f659b40878ed3082d4bee47788ed0ffa21bc8b8d0f925f6142a20bcbd914962b0404c826b0b0625fc4bd966f15ee0f741c88833106220d43fe886f0fb643e4aae850b0366091420b894a9da72f645258ac101320bac17f898102d645c4b388af707ba1dfc2e98beb0d9a4d24b1d850109fe3a9c76994d52a5a55840e08021063a444c1a8567197b22b0452580992cdf1b3c1f8963b1da61df4775566d97b20264277850d10e221d43fe920b0fba43e40da81fb02d618acab086470c9e13fc61193490c2223ec5f5566ba4d2593ab34c4f925fd5986b308c20a43b1c54277853d0f6e4872b33c88f0ad145be286916f0ad1599606186db2cc7542c34e82c0a73b10649ce9160acbb1d5cb2e5661a27a593ab2fc6c50d7a2bdcaf78c22acbb184435e939aacb702a41625659a24e2282b2bc2c70dcd59563ad8e1d2ad623142b8883125e5593eb278c26aca7466492356518d8e11d48dd48c1877e230491c564f8f1644dc61455bb912211e4add564d89e2044438a82dd02ea0ee439d856f0cfe19ec4138392ac97030c0ea56498d5e4432b23c70d05ea12342c056458c922372acac6112b29590ea5283ab046559061388392ac5f58bc194473b85ba1c5444788950f5221bc409920d0a1a0c3c1c9873b0cfa1c02a8dd51b2bf201daac7c4f922290bd617a958eaa6754cc52e8580ac7f1a4445a563d99da58eea9c86e6ac73060487b510ba21602bab1bc6b10ed9230690388c0aa5b57e4a96563586361c3a54bc5a7152d469e8d39166abd313e43b08531038e57a445a56318ec213e49c24e078132381cb185633807200dc1955631abd63b2aa6ac6c929a958be10482070465448e1f89122969310645a4562d8b9e49e2a6ac64f29aa4432b15c7a9117158a60c09506ac4f08648e156258ba24602b11c483030216c42be56098eb643ecb0455af9ff656bc2bf562182ea16444494b058d8a2c12b0fc3f122d15876892917a88431b3c114837105d63594210937b22b63bd416a80b6ac3707540e8808b01892c163618b04a3bb1b3c8ee561988d614d2b0bd42f039d585612982d6ac27184423c9594ac2353143744183830a060c8d5560f82ea3812b06c3f50f093aee1f781811d75582e1d0869eac13576446156078c9e1b92ad7c4ff0a0256bc34f555f8d66557ab02c47f096548be9178126ab0752ccac1560383523a1ab00d52524e157fe68f816700de) (q (ReplayFast.packedGroup 6 0x1de65fd81ff076a1ac45fc8abb29b620d493b876d148a1ea45e9858302ea11dc3bc86fb0add1de60ba826b0eb611dc35695030ef215b2ac6c1752a871654aa155738b5e1db20ffc1ff070e0f4a421c8430e7a4a3a0ffc3b503fe581c38a872b2b1a1ac417191d724ee35743b68647058e160cab98a49142e2904278826b29b611dc356965d1066293c0ef864f22c22932ab9c3db05c658fc55f9573156d58fe171875b29b64124418883517ae1ea4278957582ea55d2b03c6b10eda16bcac641ff876a563435887150e561db493b85af0d6258fcb0394db106620d43d496450d8607fc5eb886d209255dc30882c7182e0ba460c564597a240ac5f4563f949207fc521563d888a14dab03cabf03fe2ae2ad0c5d3180d56363c78140aadb1b348f355178b2256daa87c6c30ba21dfa915d22b0af94e7636185d30efd4a5e38a82e32a1d412613590491da537be3628deea3db4a5c41a50498f0e55726f7c6c3161110f632b86c9087a18fa6f6c5390c11206e361886c8e77183c20c95a088f713e43b0951723da14ba187c157027d04d609a8b670283050423d83ef2c9e11ec39581350e2a1ce461487570e76305427886b125962cac1bf835d05b6206c1da8a4b0b2204441878811271a37bc30786110b6e3084a728c229037593c23d8c290d624b2c595873b182a13c43ab8715227a1dcc61085830c1e4e3497a88a110d6223c9ce962517b256345f5473b98521d5cb27847b028204d438a873914961ac49658b2b06fe0d7416d811120920ed418788151022482c40d873b0ab23024277853d1bda4e3239dc3970ec60f5c1f58af70e76545c6115049ac9e11ec35892cb1656292c89e8c21209255b45ec55bfac7e1e02ac6c61d27ad55b689f8ac0a3ff1abca96447ba26e2e9c0a0813518520fe4ab5956d076a292c8ff8c1509e211ea8ffd1ff18421ad49018bd90d9e2b04769826b10661ff4b2b955ca3ff1c5435891ff17b22b04abbced304d62344419556da28e55ae9a88c28aaa7449c8ca416f8b2255acabb816e90071d844019516aa7b09c49bd55178c2e565aa88d1271199543e1ae94d582220ee4187548185c60e52a00c76307621c2ca57539d8e2a4e7297dc01b25f54dee1c69207a40e1da2174c6c905d14c5e38a956ca5f7017408e52d78d5a555a95bc1111f3d492e21f840ca43b4c5c46f4803900647b617791b5088644a2769c3bd29b5391610c8831103e0d0270ec5912c993796476877e83ff0f6c17185d103fd345603680b9817249524bfc6b129a925ee46f88d9118a476496b48978d7e5442146c1fb0519224ea87887c8e4f13e42c0872721ed200e27c85370a5e18fc09994cc8e771cac39d479d906e0e5239dc219105a1cfc1a04727890616fa36cc5a9078256e22eac2bb04ae4952174c6af2c0d05be0ba94010729050609a873912fa26045b3816f0eba0ba42ea8a4b06c62cac1bf835d02221b643c28c2907be2bdc0a096290ab23024385853d01f23de236cc73902de0ba452583631656044409a8b6706ba0dfc7ba941f2832047c090901f1fc6007c035818b22963afa2eac2e902de04d45b38715182a13c42ea8c2906c62cac1ae82db0db2292c2c881110e4e204418783c315811c9e3ac91d9271a19ec3be85688db305bc1748363182a292c2788759026a2d9c39587150e722cac1bf835d05b604446f28f750f6e507ca0c8811203e3f8c0c6830e8bab3054278875905d205bc09a8b670e2a1b643c183b50796308c5258b2b0c220d7416d8111271a204418742e9974e04d45b3878518520f6c171875b02de1cac38a87390d620ba42ac8c0909de14f470e88c510621cea174c16f0d620ba460a8ba7026a2d9c3c28c2907b61d744c0897d0a261e74525926f10ca2f6439384bb091243c436685d502d626fc44b92b70d3e1f7c419883504ca1ff43ed8ac10b4e0264aae81b50366035c08781e08e4f05bc1748c1510ca2f645d38785185204d423d86fb10062fac3938833158221b63ad826b108d219624185b122cd211e23a95528e4f1ac4937872688f71ac409a8b6705c61d6c395871508f6308c39d8831118a183c68a8c208e7749bc39d447ba4de04d45b382e30eb61c54962883108f51e763c28c2905d230544018ba7026a2d9c1ed816f0e561dfc937879c90071b1435e86c315ee308c5f580c3088a1224895479d91d643ec39dc1350e4f2d9c23dd4db15810ba63c28c2905d2173c60485d117d605bc5d384f1026a2d9c171875b0e561c54358847b18464b6c97c8bd90c8e193c610860f2a7a458223dc2e30eb64b14418876f15820ed4a6d42e982de2e9c3c284f1026a2d9c61483db05c61cac38a873905d21564604853d2caa05d452542e989e21d6c35881ff17d63884a8b88c511d6223c3bf88b90d7a2f6496d8c2283ff13c4361877f11d646dcb049625076a160c3b941fd8e2a492a0b9c257046d05be61387850f1630a20a0c1812362472a09ac2e9174e0f9c1748ba712fe25ec0ff8a4b0b2213c419787150e722b0409a8559181214f43948727165604441e1850d10d621d48ec8865103256fc0fe8beb0dae30a42e788c70ad222e48f6817302de11ec5ec879d0f9a04940a0814722ae04848fb8f788e4f0ba45d3964f06c70f2c876868b259504d61748ba72c9e2b044c0897d03fe292c2c884f108fa2cac08883c306c6) (ReplayFast.packedGroup 6 0x191c14391b30c6618d41d884bf047e0c747618361101d22ae27b85cd22f50a2e3888739267a2ec49b8828b26f91f9ea578bf48c43099ca76882d1862191c884428b95960f2435586b30eca188434986bb0d9a1b3c3648bf5160230dc133821922ba0a2c3748647105a22ac3d1930118090a2e04a8267058e52dc14595d10ff20f5c3f3829ea2bb4d9498485ad0ed2307c94b88d88c432b2c1e486ab0d660bb43b1832f23ce1b9c31082d522ba11cc34a84830142307c984876911b2476460293b9aa4205aca83515d8d661b9c8f3826105da477430d86170c2a0834336807308de54c425983292b0e44d2310c2610c8e2b2c1e486ab0d661d5458082d701ca4c243b488e103be482c8ae882d0d3a30dc9e5864f081e188461853098b06165c25a8483183d457632386b3241620b461b861722ba193c34f8bf5186211cc984539d80e607a29b8d37d26e216a46025371a67a2ec459a83c705b6210c388872b273a4dc45f1539da73a578460f539d85b630141e38755262613c440888130f6e237c338926ca6e31aa49b88768a6fb1e44614537191be204c9898c04a67b05bc0ff8c04a61f05d42c585c327c11d4e2ca930e81371d4c04d52f78b9a1baa95cc6b30dcd4a8623b88b6a52f1d64b0951dd8ec647728b0c19d2a9d45563b091549b8f03346e3412f80ba04ba875c72f2739189638f86249d471accb024e458d2e57b26e7c71f22c125fe35392f691f301149b848d3a2a201dc40cc04509b5200e020937c8e771c74a5646d18d4e4bdc10088f8883b1acc371416fa26e050420e871503fe0b8cafa816f0e761b443548a5507821da446f886f0d5e304c29e95db254230dc20793b88e7705bc0a081ff083a57d439582e30eb62f8c609873b186105be0a095b7078207fc20e95f502de1c545f186a90ed2238446c87fd224e2b2c13590f910ee23440fd816b186222d4357848d2ac11feeb0d80e103a91cee277873a8f0f373c8238f5b03563aaa0a0d137028114461718e4519c5050620e871503fe1cacadb876721d605042a1859d187a2f8c3c38843166a044494b8817103221cc46985110e8a103c20c864724c230c23c3c6b103fe10745f182e31d461fec58083d919c61e1c41986470c9e482c4168c368ff71ac475181ff083a05045f18acb04d61db44d389a30b3a150c0b787150e561ce4171875b0d9e25fc3fd84ed09de304c4018c37257205ac2ba817b02fe21dc8ff8833109e447c5fa843f2b094ae63569349116a4d34239911f22e35654425497f8c2225fc61b47fb918a1c043fd887322e13a8e0ff841d02822f8c565809904d6269c4d1859d0a8605bc38a873905c60cbc61884190f4a23440fd883310e2338c1c98511160205ac08481890d9e46d4a9983292c76551c9b48ea2a1d707fc0b78c3d20571ac4ab94767877a2b2a368c41d03fe2f8a0b7c16f03fe44dc60f416fa5720b8c39581ff0e2a107481584f10eb61b4490b878507ae4cf40b787671482293c50e847721d540ae52a8be3078240aa95cd1372ce540ae278875b02ea40ac95c94d0ace75a4c20e81ff05c6307c5f18a5502ea59cc5655693883a07fc39582e30eb60ed460f8c3d17c613c42c6913d0e7630c29cdc5a52b714cf638a84f10b1e4cf2875c6110d8209c49cd484386ba2cd239dc7150c1e1cec20c86a5108525ee278858f12f61da43388673118a223c87556918c8e479ab47c4b5095a4d94240948723cd56de0ff8a54883b107489b95b6ad1b223c44a88c5241a19f41c955b78f2204d40ff873914aa1accadb8c1f090649342d69299095e5a3430155b783fe16a439582e302de0f64580953b17ea56dc3d48acb11c64c0220ed1372d1e07fc20e8c3d2406307a20ec1410b0a13c438a81ff0e560b8c3ad8c3d14aa1ae43b7817515960ed413588771062107441a568fa26e49dc0ff8c3cad1b11b40f2855ead1709741964a5bad1616a42d28a5aad172a2c2d38c58ad1316142ce8a48ad0f30742c88a52ad0b17040ba92e6ad07010c01f8524acff59fc2d485a514815a062ce8599148159fe5f085a714a559f635a95f88937106424d47878c562b2c0fd826b077a43e43c3838cacf712247e052a980de4aa2b3cd4ff014a123c45a55fb88ea57ea24dc4e1093559de46296758c1e30c2b39c26b29a159c69068392acdf0d7456e4ce385c6338ab36c271071959ae5fd85c517f159865f485c517d5597e2008424a5e743ec8db92f2acbb16fcad848478d86211a9d5c4e12755595e35486a314c14b7e36692dea8370524a0d5655808200fc1a152f3a5e615c2adec6a92b79593e30786a51be541260b593489be71d6c3628271116d05be0ba816e83ff07fc3c58df3183a0f6c39582e314a658fc601816f8eb61c54278816e9be707fc3c7878b184e593c0f390490d66120c2d68df3278154d6a9a855eac9f07fc3c7878b184e4a64824557787f2074a824c78b03fe2f845298ac9180609ac1de8ed310661ff487c81fb109e412416386ad01321e2c0ff87150b4e55dc61786af0c5e3574207955917e554d6359847108da54d48f35241a4821dfab0ed50f0ba25872b26c6b124dd07fe35881ff0edd591690688f3106a1ea427b85cf0efe19dc2b8563f983a05d4529511d81321ab488e47798d9e0afa0ffc77903fe1e2c60156078d6235723bcc1ff0f1e58dc3bc85af17f5))))) (q (q (q (ReplayFast.packedGroup 6 0x24d41c296330796264c4d1878b133524d61f3813d1c82477c031801504aa08cc49a86551f8124d69b4854d126a52ea7e0d2f92c35004600a8e4107ce477c12a82f3027a541c1d982330d3a018c00881d71f820312958d2b111b9487690e8768adc70c7c1be53f58cd24fd2b70cab1013228e2a3ac68328e95b7e86f8f2909864362b6ec4f92a455b6e366804b008a11fc26b51d3aa16474aa7bc46909a953d6a7a912929ed18fe32a863ea8d700e4a3553d9827a0f9ca8696c104fa4f6477a963cadb316bc0c0922aaa47011c02585369d77060475d870d2a455b5e4b5896d00ed524e0259492adab427c76a81a91f1947b61de809923da4a92b69c1111cf95b4645a86910f114a961de92a4acb70854b2d56cf88f222fc678919c90bf1b0442f56cd8d560f243b455b987b656e2b65c34d038e0d428e2c479115647142675645833a3b12979c5cf09ee5914979839511d65b2633c877eabcf23648ec9542aa9313dcaa4519d8e664672aeec7610d2a123caee52918ec2579c2c04d278e5a1dfa288c7350a2119ce278929089471bec37786f50dfa349a24ec4a30ce61272b63c6170c2a19b2379c3bf0d5609ac41a88e30b2e05d43b486f307251086307875b04d61082b62c60f0d4a11d43da485f87b2338c10c885f053d5b0e12e820cad830be413d83b2ad7f515c89a431390260c4ab5ec48126f9100e35783ab23ba100c9e756bb86560c9c12d92aca03f3afc7ba819d203d5ae68ec90e90ada15ac33b86f70efd467635f919cad6f1bbc3b456b5891a1032a69c47929a55ace391811106215ac62d586a924d95abe042802aab2f1d84acb56ad8dfe1bdc1ee883722814ade2c892b6ad57074404581d4ad5300e401b8328ad4f307c2e18bf4996f31f465b417782ee2dc2a8ac067007200dc0329514a9f7183ca7d56a5975e05bc5b756a38d96479aa91d5230f115a862d18a78ad3f0e9c9de52718d9249c2af6c46b0891166630795ec89371a946e7859909355a760f7827ead371acc24185ad095d5a6634986b3010e44d4373569787822952b4ad6870dd15a4e13395a2850b0a14565565388f2594a935c72924d505065e7814117355a1e07082af2c293e0634486910dc13b1e7c08ec6ace719243e5566387ba0f7c5ac561383fe2e2ab02c5bd1d99344668884eaabf7150c09a55f59172497c448873d03be373aaf6c6a721dd2b9e36186c515cd575e24494f0a72711d4b27449ba726126a140d3012b461e94470884f0501568e98095a311c12ba683e8f13052a41aa570cae107b62ba2140c67f050156de0729356ab470f2446855738a0e3dfa268c69d09a20b12aa7d5d70a4d22be457858f247d53ee20c86a50b3253eaa99c66d0dd154862449349038a53c2978c7570d8611d445b883311de4bc41c654fb89c257ea449c123042a224c29348278eae0b8c4139194a9db1cc4b0e525b8b56496aa67c5a51b9e13043b454ada7ae16f26d2c2c71b494ff63679154a7c3120c2c053dd8dbe1a7a9dcc43f0a6d4df635991dca20f16b48834acd8d662b329b8c5cf299e231a9b5cc03148a165c5fc5313ad0e16a42c78a48a613197c37442818502128293ec4e108ea49f297ec8b91122213c23b84190d4a4bf492f52a391724e5c312529789aa48ce234844aa3671abc9194d338b2a34ca8d0c4892b0934ce35680991a6545762cb88aaa21b57dc08884f127f91eae16d87231185088e0c381d0811f04f436d80c307e2448c0ea9109221a08a4111915d26661eac298808f08721c3416088c9069d45760b3807708d2136a886c3f123424724a6e843f04f20bd2884c0c30db6039cb314d39804200940c342a784a607cc15382308fe71f3c3f9936a90e701ec05648438e1e4d742b98186902b057c08c472b9b9e1064ad1417782ee30f439591468faf295459a83c315951cae602871514aa05dc61e933d17621d8c3958739065e0ed41e5837f10862cd416d8111262620443eb8c1f0eb213c43db860d01f234e23ebc3b5180a4cf45d88177187a0f2c59a871514aa210c16d9313102e21cc3ed8815109e044456587d717c6169c04c81b5262e05ac60990f117ea447c61485af21ed1f5e0bb9203187918d605294ff04fa0ec2319c219186d115e3ac921b09ee498a145c45727b905de1458a54801f003c3eb817689d31acca83870b242247721b0c27725450a2e388828b17c61aa42d58361186e2b2c1e4876911c2077c42787fd09d218846188dcf1809188604c86af0c9e1882274c0990c8e13a461886af0c434434315840f03f644ca274c647013213a430f84a10cfe53ecaae44e9813253ec143436195960a2c5f185ab0d524df42ee933d17624dc438889a7134626944d0872b07921da447081df109e1ff4905836117ea1b343108b0109d218d461844e984ee02643b186150d5e477423984a1093e103c22d862f221a07ec1038647050e43e496f80db0cf209b413480eb09d218cc43183fd0f3d0d86388828b17c61aa42d583c90ed223840ef86110eaa4cf45d8847521de2c0431a8c310c2a1abc8ee83610112029231ac1fd18090d861458be30b560f2404c9371180a1c44354876911c2213c23a849f09c6137c250840f0eaa18448778b0111b2565413286bf23b2482c3fe933d17620bb44d389a3134a26843958419277230c460f86150c5e44348ee81fb040e) (ReplayFast.packedGroup 6 0x834342876f076a501459a888d27ea378cb2154058e160dcc194943f2809542607294632295533e23893e8905f20bc697c19d031634ba9f4c2612d8d126667684991c4d1caeb29944d0c2a30c43dd8acb0d4e185ca8d868504c219b403984710eda4fa493b872aa7d330a48ba93f28f771a3434a86150d0a185ca8496e5289a098c6188c3d0d461c643dd83b527d219b4b74806f180a533c5f184b32dda1b9a9f4c7bb076a30f430a8c310d46268c4d3944d2dca5424346868506e60ddc9fa8b350dce223616382d515962c04100897f04ce22323ddcc3d0c2a30c4b7296ef27d20dcc3dd56efa89a5b9413186170c2a19b4235868d0d2a5bbc30a8617289a5b94131866d08e211ac61d87092de214bc60956f18c2e30dc2198e390a7a3012b77c4d517e95ba630a861704c65ba2b76d4b72aa24c441e956eb99ce37f424b8e02add311bc33656e78d46533ab72d68913465b9472283d28467095c11956e58e1618541928c310f7630f2417c82f1a615a9e23896c6ad4301bc03696c69b57091c1258daaad13185430d94e12ca71a3434286e6ac873804a0247bb966a1eec56555f18c2e1864296844aabdb36a430f8dc8941f282c3248a0e8f770f143dd55438a0e3012a8dcc370c9230eaa84c647289b1a3434286e0a80b1c2c30b861b069e0ab49a553d981821362677ce351c46125c677472b97c616bc6028a5501321cac60f534f84022b2a972c7090e161c0c0e081bd1e954b5e30b86192bd9477e2e08c1ea397326c63c85cd1941436e30a861b29c139061a681c106a1327e6dc861f1c5d026e6c78ced1ae603440a5809a96af03f4a264b55a56230925a8cb510bfe17f486d4b51a08617e481f4b4394aa30140888b3488fb2d5c5a8864916a9105e34586930dc50c4e1f38785062600447228e4123be095417991cb027a11f41c28c9f082e590c1da83a1273e2d0a958c135194d2d0e1c2816102d21d8c9589405183e295459a8c051852162c0888b432bf652bc2db8f9ca56305ac90f8b3114a2306c6008c250e460444278858b0b8a4b9c447889510de1f74aa1850ca43f1e3ca1247e7a69e55ac612447d862600441f38785260e3914720821505e635948e591df0ec65424972847d063a3c0c97f8e3b2a1a3bd40b5822d0f061f9c61c8ac71866306c61d8c0115fa099c35586110d7a5174aab93d88fcf38ec90f878b183e30dc5658c051602184413386ab0d825174aab87e6a43f38ec6018c1d159230d461e8aff04ce184435e92d717c252bc3598bf3248e517444886a724164ac490f534fa69e30e43c68c3aa69f4d449a75425826a2fea983c27d02fa543220bc01105e60f9c6b291df1c8204f40b48c9f02fa05e420b4b438ebe50941c28169260e2d0ca028c1f14aa2cd46148bf52bf64432a5ec47708f22f423f3c7e717c5517630886bf2ca5501661d8385284a1b5c0b48e08a7b32fc4a578bdea6d7039caa84c9f87ce477c0b081690022390412a82f31aca04f41d993d92be209f420b4a79ad422a0453c859d193d4c4e09a8c24882f08b4a928416a60f1b5c7044f638f1a30724c6cc030f1a2fea3c1d31326d50c4e00883e723be0bcc4738e4104aa472c3c1831313131d7c5228795a80a2fea3afd6891496164460a43139c820bcc1f38d65002239144c492ff09f63c0ca86817d09fa00ac116822909da04f49c0876311ce51748ef82550f064f443ca83b50ebe1d5c10a91cb2c6e16dca5e94af06262c8c5958b2f164a2cb45528add165257dc3088f62862705ac1ab8313131a59845f68be917ca2ae452192e70e420804a8d498d82d64c1c5fc8c1514922afc60b85cb131956ee2fe8f48a60f1d5c2e8847922f6224444a87dd260e1c842cc8abb142e2b04ab3c111221a550e2fe81b0a60f223c4378891241630ac5268bfd11ba044439186470a1a14e43a44313943a2be45778aa315e22bd408895670e3e08041894f6384ce1a9cadd498d822208047b149898f2a0f9c09e89888f2b004417983e71aca4c1a3afc75f180a26343af83e7027a4e0417988e700223914720832f0ec60e1c9e895432d4e517452a8111187a1ce4a5e8795186223d4100883907c63d82b53c75f159558ce1ea9196aa870f9c09e93810ebe2cd2a5ec65f234926363af898ca7b3541cb608232a60b0f541d64fc1805208b42244cf18d0652f24c6c01107ce477c602876505e6239c7208255239626343c18c292d4e0f9c8ef813d2702390412a8e3707aa590a4c6c3e723be1e1409e9381166a25ac720825500220bcc47387831852472c60f87651aca26345fa808f27b2552c52a85b9256d263638e8589115e1a8c6188e4914aa14e4886496b878a2b2a3c1c13d297615343a4939922a100461f3813d0f065294008876512d626269c083d492d700443c19217134600563c5899280231e0ca528e4107ce477c12a801100ca0e141e5899a802324143c1921713460f9c8ef82f31aca390412a801102d61e0c90b94a5076a3f0409e9381002a153488a84ed260a005c03494bb089254ec2168215131a257c35e872d238633c4aa1401580c60d5c9b4899b126600544c2892104021c844c489a30efa25ac2c892e72a370444189c313111d3f061f382f3239625e200ac06500c6005435a951a93a71e3c09a89d2926b1674886478387ce005472091df04aa08cc3c1806505e6)) (q (ReplayFast.packedGroup 6 0xd5c86d87f5066a357c506845f88a2117c71993e90e9a57c471384551c45283686d87f5066a357c1988e19141a363c69a8d451b6e0c1c0a69431048201048f8882916860db269ac0cb1a5b072c68c4d1d8c9238ca22fc45108be1164672d5f11c45283686d8cd50feb35140a682411b6e07ac183821b0fde20941b247a184824d1c6db81eb04361fbc41287a11b1e1fd45068d45029a0d92506d3471b6e1e846c787f5048207ac10d87ef104a403c6af814716860da23fac3070fea057c6a247a19c4e03640a88db703d650ec120804104361fbc41287a11c9e335c1b547f585fe4d1c6db83071a8a07ac807811d1abe03ac19a8147141a1fd40924b439686335e39c93e908e21d0471540039c4e09040208369104a20a43f7821b000607ac8f88db71c9e115401c825922a2388a66ac3350662357c658c1c11c312d0e39f8e32961b020c89a4a0d84820cd410d4a079c322546346888d9c621f5e3c4877d00ad1cae30b861b05220a7411c8dc882af305c1008abe80f330b43c78c2080af1f5c02b807907ae1cac58081570d1a1a5c30b9149268e0af20abca0700ae254430a888d02ae36ba446c057111a281c1e8488d8fae2c044d187928faf223403c83d70d2e1c2c1ec8bb1134e268c5064057911a01e41eb80570d2e1c2cb5487d707b22ec44d38a0d866e0eca503c88d00f20f5c02b872b0d1a1a5c38586150c3628345d883d9140e5aa44d382b116021d2c23e96c3057a0b1419480e113e9281e30d86150422281c03c4a0d8c36185403c83d706c60844503c88d00ae1cac15881570e96191c6d68dbb066211f46d449f58e961d340b193f480f31cac03c8b7093971a5434293cb0966518c89a49878c2e186c12982348f271e4c024868d0d2e0fac91487938e161e4a4b5c0370c36186404580f7005520861cd83d0850b0b8c135937a80f301e414287d780ae1c2c30a861b0fae1d2c92e874d0cd65b0c194816328aa004cb748b008faf1cac15846338396041a2bfc167135501e630a8079076a015c3958b3505b630c41588acb0e421a9c3a58647168615fa23ec6170c36076e12b823480f31a1414296ef0c6637e43b7807882af2cd49a78c3080f3015c6f087d719aa1cd434686950d2e1c2c30686150d0a01e41d881571042480461e8c31183e295435185970e7613c4602415780ae2cd43858697076237843eb96a9066d01e602b8de10fae1cac34687090d2e1c2c30b847d1ab6055cb548325064e452407a81c70382072c8d58d712522361c689894700f2054406582bf015a2bac5868a0902ea1f7c0ed415782ae2cd24a3c70b0c2a186ca70832488fb055c02b8de10e561c2c30a86170c360cd46e082352292095c1928e170e9611f20abc0571bc21cac30b861b05fe0d640ab8dc1046a08e415c9145229201c46898ddb1a76083c08c8d70841f01fca08415780ae37841ad82ff0c2a186c19a8d5b12d6251c0388157041e34d24b5c2ff00ae378430a86170c36186407a8d3527fe083c70b80750c6237fc09c844a928f071c0e081cb1ae2361c68980cb289e28243ef81db023a50da3ebc0470092251a319c6330fad254659a896b187918ce02b870b0c2a186c19296c30e560ac402b874a850b1cac30b861b052208e431983f9050a3712319c72b05222544b2986170c3608e402b86151862269c4d182b10c6635bc52a89871afe039caad93f50e95261e86d86150c32063c0c58dd319ca50cc07295ed2ab64fd46eb4951934e268c19b49479ab60cd46e04141828232c247ec07300ea0e0a232cd931afe18c46d3445f88be119471548f98c2e186c4c347bb8892388a3c9c3372a0d015e02b944c8da32e0499e8cae8a2b0c7c9f5433782f205f48d542b182ee30ea142c6331601085e5d896971879058638f96e680af546c2ee87bb0e8e1ce430b872b0c36098c11a864700ae1cac34686950e12185430b8047008a012c47e8951140e283426b8533139627d42198cd71c6a372c68e8e391ac2118410b80cf0a2a531c4a388f70e321e4a02bd6530f7619a43a386170e56186c131823500ae3744158816122c6436cb7180e51b5237041428ce48563185430c8d37290e550c6e44057ade25bcc30a861b16025b0c15886170e56098c11a868d0d2e0b1402b87bb2dd2191c1ab8c0516e230c44d18acb067a0cdc38f93f506f6380459a8d571a5a0c24368405780821eeca8d85dd0e8e1ce430a86191a8236cc70f8e1b005e053c11e846111f2362c06c948700ae5084a0b48f98f761d1c70f96530cd2098c47c89b92842276a158c61704c61eec58096e92ca619a4a8d87470d1a1a5438486850562182426c81651372317496b89c923e6282c99289b319de14bc21989f2ade7594c3dd866904c6458c16a8b00ade31cacb7846338c662dc2b78d6ef04322dc2b77c617186d5ba634686852c870b54373551b9852546c3dd87470c2e1cac30d8263046a590c3468697058a1c2438594dd25ae4fcc0dd92910a5e5ba2b76c0e726d1590ea8d87bb0e8e1a54384870b27e6542cb2181bd25225ba665b8e4b0bf23952b72cbb107b22dc2b21c74727e61c240e08530aa3730a43dd874727e61a34342936b0dcd501613189b92ca522363958b708f77185c30a82630e5619b403983828e57513434686850dce1cac33486470c2a30c43dd8acb0d4e268c4d3861b1b7e) (q (ReplayFast.packedGroup 6 0x140018191033a35cc6c781bd013600140018041032235cc0ce8d8f00a237246ee8de70d1a1a5c3858e19057a0d34149833115bd014634686970e16185c30d81bd037606e4160834f0471010600280030136379c0a686170c360104676819d0162363a020c09b1bce053434686170c3601040298dc9055a1eba020c005000652dca1540058136379c12582471bba436c6db40038136379c0a680031abe03b4006811300a20012006c09b1bce185430d82ff060e08446db400581da00fc713809b1bce053401786170c321f0c3e3894523e2114472784551c46112c2898129065e0cd423e8dc88007389c04d8de7029a0424017870b0c2e011c059804110521f1c22f80051a3200f43d687eb2d1236dc19483071106044c6b980eb001a080c10281dd19da0a0c6ee8a2b00060da466b8d1c83bb186c30c80352d5d001602087c7008e026c6f3814d0c2a186c0028db700722d5c6b980ef02260bfc108400580821f1c0ee8ddd1c4e117c05980470136379c0a6802f060e220c0898d73000a00345ab87ad006a1fac67682830405077604d8de721b636dc44181c51ae5010602880408397094c1578fc2808300bc71380b30136379c0a691f100823724002809b1bce18540e591791b6e0c1c47f41cb82121c2c30b82ff06521f24197914881671144230845519ca38aa058c0531b920ab4503409b821200bc384870b0c36186471381cb0166372402080510162377411f81eb1b1e052c10d8e19043a0a5468c8045043e026c01a80830c6600aa04dc21f03d602cc6e480b11bba08fc02081cb005e33b40ee809a843f02c46ee80b31b9200bc0208051047e07ac6c7814b1c4e072c10d8e19043a0a540e48d18843b072c407421b847e01043d8880d05261fd20f5ca07016637240588ddd047e014402081cb005e06f46b981c10386357c68c8143257a371a0eec6150c360a0c9a28db6816302c40598dc900a2072c3dc802f03d6346410d8ced03ba363c0b28a07043a027424c8e2f21b64dac6db8291047a45d40e0860110e6357c71594c70f7d08760c881bd1ae507760f58d19043633b403d80b10166372402880410396389c3dc802f0296436c0ce8db7013a08f43d887e30f7e02bc27081dc843707ac68c825f016637240288041039600bc34686970c2a186ca7080e51b6e08f410d94b705ae35cc14882c500fe08746c7814b0f621efc056421d82ca07a499083eb24ee0f4a10dc61b0c2a53846db81eb04be02cc05887c502121a3434b870b1bfa0cac1849135010a35cc07781930226052c0a18d8f1abe4dac45d82c483d72c3401780b31b92014410d8db7047a072c02081eb1b1e052c3d887e319da06748b6421b84be185430d820c83d7097c0598dc900a2072c6db823d2656386401781bb037e35cc6af80ef02860cf440140b38396389c12a8fc30166036c0678ddd055e3462059c0b311f20d246af814304aa3f0c148821f005e1ec48f8880d0fa2192c3fa8ddc816709547e182910c2a186c0f587d10f82086c6ee82af1a3202cc25d84c329c2388c6db92d7049238ca10dc2550c2a186c122820d1b6d02c63e680b103d718e447c40b1805e372402080b11abe050c3d081cb0f5a014671380d519da036c06780511bb9072e22886150c2e1f8471340b18f7a1fbc70c821b059e37740e5845100d202c40ad83472a62011c6e480410fe200bc30a861b29c236dc0f5823d043a4fd471986311c4611a47158e27029e117c3d647bb819221ca0e5c0b104be056c02380770382072c01a8d8f1a3233b469a88728163185c30c806f01c2039468c8e2719da02c425d84c30f750b3e3f78e19059e035c3fb42cf9b9208fc10d880b059d1fde0e08d8e84371fbc70c8dc90436377414a8d2c8fc311847278e2b0e8e516a10dc7ef1c320d1c3de825f11760bfc9f280570436072c0e38d8f1a3238c46b98d352672172c3f047f581b60b3a3f7c3d712a1117e06c80cf1b1e06fc68c43478d1a117c1a387af911a38623d0c6150c3608f411f8db729c2377222fc32f0f9a117a395c5130c2e186428c851f1c5648cc711464b84be185c30d82350c730d24197845fa872357a10fc041007e37241a48d5e8007351419789871b921c2c30b83570006436c10c8db706520c1c51540538006014c19783350436357a029cb4300a5086e0e081bf1c321cac68c405386ae085438580530e9639045b6405384c2014c039806500ba26e4b63405386ae1a3434a805308be0114025944b1c4e346426b92451c45014e1ab821b21b636dc0f5943b01ce000c14882410d1a1a5423584711c4e388c71585f900a633b410f80cf1a32020c26a80c4843f01043d794a31a0a1fdc10f4053808218e402987ef2946341410fc433043d117e13080e70d0a5b1c3a6937f13561db210dc2610c2e186422896c70e9a059c71384551c4652142a6917480a7035471340038006014c5a182410c2a186c1b588250fde086c0f594e11b6d014e0a881471b1e357c3468e310f02015c3be8cb08007000c12080410c2a186c19a83311abe386466a81cb038e363c68c8d7329c2054469a944f28764af2028cb0d1a31000e1ab82150c2a185c5a1845f1abe4d2c19a80031c661d2c5c7864b1725000e1ab87f508be357c19a8b4300a60144228868d0d2a4fa43a681631c4e1e8422a82ff1c46000c6c892d68feb) (ReplayFast.packedGroup 6 0x18e40c347d789a21e8403b80c307e204f49f681d4844754ec00994630f4201dc11184d08f93013c117874706a5145e2e285d11379088e3e38011027a0fc400b803b0d9e1acc28b82230ac6365422485370e1a50a48c242239146180411147c7827a14c4704870d2b55145e8c7969b2b1e11246ca856289a31e8403b803500760fcc26887c70f923a8c28b87d7139227f42e3969b14051f5e01a803b1d4617242e989bb2d3626f23e4c9b30b9e174c4d795ad13511f1e1f987c713590ede4bf83b711091f1e4f9803500763a8c28b89b713ba172cb4d89e089a31e8403b84d10d5e57e228bc5170b9e17344e445178fae27ca268c7a100ee005c268844b293e1f241f987a100ee13443e3851713ba1f5e2e889b68f930fcc3d0807709a21f1c3ab80170896468428b89b713ca27a423a84190d4a24a43e49595114207f487a89ed100224ea3e4c26504d6571c4ac451787e61e8403b84d10f8e0fc42e989c10832270c00b844b0076249c3e485170fae157c4e2866d0c9243423ebc0390076200449c82010efa41623e4c41900761df485947c7802e112c01a803b13e6282c50284190f8e27f48d089c908663b64496809912351f1e2e6949f139113461f880170daa439411794eb09a2542a3dec2dd0e46169435487bc8f87106487a47bd8776481c1c747a187e61e844d347af8092011c38683548f5b0124022869d0d220b123d0c4e50f42259c2e989748f43012c02480470a6e1c341f8835489cb012c40c409d813a130c272472b88ce597a325c17905f6541a31cd0ff027a563c061918a8c674c4c53d46318ba257d22a2c6a52729146e2df93e10b71143e28790cf09864332287c4c9098a432a23ec6850eda11f224cc579056911f634a87090af20d2653c8a811939031e23e8349006a031c38586150c3612642a2850f02ca020c28d94e104be4134a9c955126d21e4c93b83d303ae0fc48a74083806a020a2a2c003081e1a5434284af2641143e23e83492642126423e868d0e16185430d854529c20ca428785b30c021d343c0805707aa34ec2efcb330f162cc22b3c68d0f02015c001840f2b8a1df4a118e548a1f11f406381e90a8a186c1a4861529c2126423e8035018e2c34826850f02ce01cc38583290e121c0c30b92910a623e44059955b0f260f3469d8b45144e05d458f4545893211f41a480350106146a299d48d26e9126623e849926e9146ea208d0f019e377a287cd07019e35d224cc349018e523223ec2490692365c0678cb31a1104a601a861b0c3204a21a4c34901920354124868d1b2e3484725878100ae1df40e18e1a869309243468ce119fa33cc0678cd903861f5c6754249a86a0d24586824888bf1cc417192f2869b5594092434981ae03646ef434788b247c2167c26323e50b0653b8a7d086629aa101c2031c79092606c9444847b03c4a0d421f80ba07a2041c61b0c320114041802b0e121c2c0df81bb020d087669d8900843701eca0842058d1a1a5426c40038c2a186400194872899080e728851b1ad10776277850e82271a3434293e90dcd03ee63d8c84800b001472584c31c7d02ce6b580b30a2e14646b040b39c72147c6b34053808e03f40ee40519a62367c0d58ce0800b13142648e348007014400186070009000e02886850d2a12bc71780031a8a03ec3b682b480a3000c6a2943f022635cc00280511b1e18047158e2708c21a343c080571c62000c6a2815f0bba1c243428d5f0a621cac0a480b30faa222409080530a8e379c3c5831f0ede3042089c0511b1e06f450340539c56389c23080050bba000c6a2868d0d0a1d042a3943f1abe044c37040519c6201440ec86090009014602980050bba000c6a294551c4e014406c89f080a7000c0298d4483d71c24023804b0a6504a602292d28227185c30c85130a36521471140eb8a2a1dba058c6150c2e298a04dd58722950106342876c800b1a543848e31000a38bc2bc80411ae6159c04d8ced03321784547409b800a1a54342809b095e4c6a04dc0031a8a50fc02080031a8a02c40e740418d2a1c2400285791c62000c6a2868d01ee010404d8ced27ce0214023804b2a46061c6af84dd239e1cac63e89de8137000c6a28041012a1a543428005096e34647178e310d1a389c26c84990bbe13146204041808a25aa002c0051c4e38c40018d450e121c2c2f485e31b1e38aca32809a800b000c6a280411b1e1c240758d7301ee51947158005037214c460440eb80063514384870b02d6026e948809a816703c439581268163057c07181e881371a5434293750b6e007c25992b5229501060018d450082014e0a2943f1abd01067188e2701b2000c6a281e10fbe1f8c4a28d43008238aca2a80518006351407580f51abe1caca0440419c4e38c40018d4508c20034395800501ea357a006c5452bf6151a002ce310006351401b868d0d2a185c30c85130e56145c6af8e23008e113c9ec91aa80071a3404d8de7029a001400180411bba01446768035001a014c6c7942b01ae021471380b31c6217a40588e190f12015c0f088050fc646ac8f780fd06ca0ccc6af40b38bba281c058c0411bba014c6c780d70136379c0028003285605340e381e11abe38c43ef80ed0e562514a0440538082377404d8de7029a281c0de81c1038635cc6af8d191c6203bc39580cd1c4e049c262946880a3)))) (q (q (ReplayFast.packedGroup 6 0x447a549ed80223b6a4f4c0111bc527960088c6293c3004491d48c9802223224efc0112421277600891c693b700448d749d3802232324e7c01123a92736008915a939300448a8402b802200aa03bc01100ed271636289aa915b086445649c395c20f7c1ee8b5a9383024424849bd8e324532456d19d115a43aa4ddc2372566095c3a849b983ca37da4dbc4ff09f2113a4dac147024925ee3aa897a8ce71d64339491b92364e0a142c6ab0509134616e84d0936717348e249af8d4a57224d6c5dd196d26ae39793709353161497e48af8e3622ba495c59d1255268e38288a286c31d8c1b043b784d60eda4cdc6c52d59264e38a92cc930f11fc6cd451187b214424afc72312bd143e234850e930b038c9b4497d8c325af21f7c3ef1d7519d63578acc84e719d413948d18e3e234239dc7550e7525e6359968e92eb1654985497184a2544a4b5c5912d0925963aa95bc92bf0b74a6a49598eb238724aac717271925462c8958a928b1c5c97a49418ec253ca49dc5a9250924e6008847104c248ea499c32327a124be20294868017050c076851f001650b221ac43507920f1c552492d8cfe19f43ac84f10ce6599a495c7232645060e00881831ff524a64d389810f1a58dc4cf45f38bee17cc8204605a3724f04926927f22a611a42568cc30c09249e45c93971b9d2486ab6915704c21acc23f955f095e0394207800323ba0b5a48dc6cf23664382422c3d307aa0e7c19445ed8d86172c27b84792c3a14842f684ca8f831acc45946138cb2351a21ac6131445002e3e08845015e002c21a491381da4c0a485c1252afe0f82482c6ad02ea09acaab490180221d243a68263253523fe1a992ef069d23e606186db07d64992451c16328c122661208335111b0daca3c812a9113008c0138186910b00443869523249600aa441c149024d21ce3be80af1132176a42fc01100ee488c130874a908f1abc32f862a9003101ca42450f8a5a4f6c013844a8a0b1b2432b86e089a31c741dd953c861b13dc2b7406989de1fc2033c19d03123a2a032c27110bd018e390830c80b3143c78f8f21097e3c72008c011226e268a01dc7592a0500d636693a2802301644cd87570022019403180350076019c034967d125e2614362860f1242099c353850512be134475188012dae25e44b2897d104f11e48cc95f68a0b59f44c289210d4e004449782670a0a183c3ab806500c6019c03496072dae2594b2888a11b9e191c374482587ba09c4b0748198b225892400c5b311451f2618483071d7918fe2ba818687e7044498b405980b20fca31cc719101518b6364863e80b31c6c3b2801100761e2c497899300b20e24359898512422414b49895e8b4b0b6c3f844c18b1e1c6c354923f11710a0620c85a5098100e6278961c806f1ac432a86390e95005e351871b08321694ab8401192420fcc00b967d130a1c7c3e4806500c600dc01a8039007600444af84d124ee25e44be858503d2241475189650d8657dc23c87a908422554316893304020444add910c80230a0440c801112810a0600b967d130a0fcc1da8905227e0ef44998dc312a900461f980172cfa261400888010501206640c895504d60fcc00b967d130a1064001871f0c1e00443e4875700ca018c01b803500761cc4a6d8827106613b427784f103be211c4b889791b9e43d44b28647126647ecacb874b03d2241418a8ec690330fcc00b967d130a18b4140c933227e241200bc3f300221f2401d899b0e360e2402c8921002e2614359895f0b4a106426089331002250414289551b860ed41408904850b0f6c1df828489834b1c26090f490071ab48fa40158caa1d22008c7c9002a266c00888031325203e398882689a31ae401a803b09a1200e4af87c924ee274a268c4830b6212da008c99b2cfa26144c9892107e60044407880309a22502407c41900ce01941c18933007200ec100905106ba2502008c3f300ce019403180690022203c4c9967d130a57d44bc480fac6e1f242d789d31325202e2e786ea90070bb4a8a47f78d5e18ba3f8c60f1b611fae10094e68fc33d5c75381911f99164e35485928faf402c184901c8f93485c4d147c7a7c615aa3d0cf592b963f3a31cc3150edd18b61e58dc28ac739cc7a8818b1e7d145e0a88f7889a305bc4aa43f380ca018c03380692dad088e2199192802f1a8c355892a80230fcc3d080770446276c3d08077002e0044ad689710b9e25e2008c01701860fc43d0807728c6004c09e912303aa004431c81e8802f088c3d080770a2e273c3d08077002e0fc42b1813d0fc21f1c8c784490c2e013c3e484d08ac7145c11187a100ee26d42e989cc8a2f088c3d0807707e6276a268d63128cd088e1f887a100ee005c1f994630026134409e82230fae1f1c31685630f9211248c785171392280c2e189fc8a2f145c4fb85cb137518b600b83f1027a1f843e3854d0c5a472417583848c5b1f1c2a6801707e204f43f08539007200ec1f9822f089214dc8c784ed26de18b43f589b3140a283c4fe858d0fdf1c7c90a47eb807200ec09e8017045e11243e383f10fc24dbc316918f006e00d43f581d10c021fbc2e889af13f2358c48947ef806e00d401d89a91216358c4e047eb802e08bc224918f002300440c347e1869e0d4c386822f089214da3ebc7a100ee134400883f128c6004c06191230fae) (q (ReplayFast.packedGroup 6 0x24869c48890917b01ac1be43ad85f605e41d648838d82589a42ecf89060e415a41acf53034639d2411c1a91d39189620c92130c49203601d88098dfa5342403d2310a3e470a3f9c25d04c60ca23cdc2d5017a51d437342e585ca1e6a3f6d50b07e21a744ee822929b909e616e87f0845f193cb2440ad845e09e2004c0cd101a20243f68a09117a002405641498292151c4a688828fb3162ca6b47c7acc62b7c1ed8ae48eef185438746f980f2171494046ed80f21714b15434d924e4a3492f4007847e1fcc3df80ad000e00241a6467989ee5b3c2198645867a149a2f6c1d12686073a13cc6d30c8a110406183f1058a09e413a82f5005604dcad5442587ba4c6220ec4770b2a15a21f6c25906490d0603c887f10ba10cc2f640798f1a01e2188c6510e9501e618886c90dda0f3c32a862d07da0d043e380790b8a2bfc6ca822b123610745d791730849107620e947117c230bc39587d8884b0c4437683cf0caa18b43e3807911e22dbc398950f17e6248448d844108762f8442384250b0e30bc85a905b0c3e431a1f6c3410f8e171447886c50efe1cc43978b6f175e0c4c60843418df21f1c47885c506821dfc3988b6e868319e43bb86ed079e085432a86f90f8e208c5b782e307da0d023ecc5871c2919e637c87c70b8a23c44c88835172a1cc43bf8679072a2a7237cc6ed0f8e171447889910df2262c61a46f991e21f64a8786f50d8611e437688070eae09c437c88a90d421ed23ecc7d90dda1f1c2e288f11322201c64986c90caa0f3c6ca8215161237bc8cf82c728e210746478c43135231da3ecc7c711e217143ec89770d8a1dfc3978c1092ef1bb43e3898b06231f1c18847d98dda1f1c2e288f1132238dc61a46f98f8e17144788991106a1b143bf86f9228205d454e46ed8f8e1bb21cac2e302ea0e523e3c0792c6d14860ba87c680f314843ec89770ed622cc03c85c511e226445ff4977a28e148240bc17525491f1e4788835071e1bfc3e347d980f21e3c60046ed8bba1dd43f3452180f214821f2c62d0caa0f92290c78d18050f9621687490a721482188c5c511e2264461a40798bba15942dc914706221714478878f1322201c2ee80790fb21bb42b285b90ed605d450e83e514a209c436288a880f301e4188816b0bba15942db89df2db613a23ecc78d0b8a3232376c5650fb216da03cc3110b8a23c43c789910bba01e42b285b907ca257437647d98d660f944db86eda87a29421f2cbab02ea293a03cc31102d613c42c185c511e2264403c83e526222fbca768b6a80f315942ee88f10b720f2c2db85c50f1e264440b875700f22fbc5978c33158a293c57d95f708f21c8c49a88910b3214e47248c2a862317742b285b911e225dc2b285c50b06260c65887d90bba16dc3c7881707961bb403cc95d29ca01e438f83108ddb0f2c1da85c511e226443768bef13bf55b48ab826105ae03846f547d98aca17742db876304ee1f643c994ae8fb30f941da85c50b0626442ee92e907962fbc376c5c52d721f6427889912c3a1bb45979567149d0f962b285dd0b6e0f9435989b687cb185c13b876309e2160c3c785dd0aca1dd41f285b72c3a52bc9a643e58b721b54398872f2b6a303c30b827712de2db42db89df045e0f948e44cb18f1a32365d788f10f1e2eb44c8895d175526de36a93b486232bf403c8b31158e2944362811104020f0c3bf86f90621264635e8d269317365457f49838b0613c42e288f1106a1f1c1da89778bba15944afd1470b711f1e3e383910df25b22408c86b10221c8c088895f270e14324bad599248d081e103911284a30944871496f8eba1b24358869e92d35aac17a4963844e1964273495d8d6222ca4a9c26104a6139a498c47f2796038487384d6923f1ab43fe884f013244ca43ac75925411f6e240840c864324ac39184ef2b3d077649881dd12060c842cb87db12d21c6c9418cb08fb71aac48f46278c4e0ca20eec93103ba0c8648183c9123d07764c88931005a00bc4b4897712061c6c2d481dd12ba1aa44a9876912c6237c471886f0fb656cc0da84ed209107764b489030b521c6c4c5802d006600bc2d6924d12de077443a886f0fba237c0da89bd02d6260cad8910712c614044db88470cbe10cc1908f9492a71aa44fa91a90ed124c64cc891f24ee00b40179637228e16bc1da896912ba240c4bb86ad12ea32340ba872312a60f2c49847538d5a1d4a646c5a7005a00cc3a9927b1919335e0f281e700ed256e35e84330ba6256a66ac65f14cd0cee43d84ef0676576a65bc71d10150cee19d8526915b0f7c4564cb18b1e323264ec6ff0725323627895b293eb00b40199558802300444fa479380221e4a19bc011066d321600892e498f70044a024c6380224fd2620c0112bb92e4e0089492971f00449e24b5b802253d25abc0112d3d023e008808e89d3004427448d38022234a5a2c01125bd2d0e008960088f7004423d4b1f80223dc217ac01105e92c36008912895c30044b234ad3802257a2566c0112b5d2a3e00895e4950300447224a7d8022549253cc0112201236e00888da94ef00449e34a63802247a2515c0112369289e0088ad2941f0044a584a0d80224f52505c0112445281e00893be940b00449de4a01802228024dfc011137d280e00891b093fb004496e49f980224cca4fbc0111de927ce0088f0293e3) (ReplayFast.packedGroup 6 0x3a44817456181ca217a284c06100ba158224ac509092a29626fdc70f0e960c546fd4d1b81c2217a3d0cd1b0f413c1eae883d29d373e6477281911ffd069e0d081a7031e3cfa18dc31b250d166e2cd8a449cdf166c2c28c1c83473a6c7838e6f03463dba74dd0191d3606a47a64f1f963a2c9458d816f16613c76256846d0909001e0a380069e0f06740cf8eb8890b12b40118485254d3aee24280928c6b0bb431a4e1f9c3e3aec766818b1fe53a9e0cd81af1d0d387e0c681a71d4d34be8a481f50651337666e8e1e80cf34bc033818b1cdd3a4e0c4819d1d253c0e13e80c49abf1a1434a84ae9317262c19343ad87560eb46af498b93160cb2780d6a518053bf60c98fce9b931c2ca1b8dc89deb283c193430f81ea0c3a76dc06100ba156a003c335000d3b4603a8ed09db30bbc194455f80de01ac2af4ed180e2157a752c5730b7139fe2368405292d39ee0ae8dda9a3723547a2818b1cf5233e7aa81a91d49158e46785631a36580c79b4d2f80ce3cea66fce8d033a3cf266ece7f1da206747c5482f905e33846978cdd0312337a75dc1a5031e3a3a756c2611a6d3aa65288a2306ba28ba753c1a31d293a4675481971f9d3a2e6cf8d87033635b2732c3b9078e2eba730d35d07361052727ce651c9e398473581af1eb1399673281a3033e069c73d4e65aaaa06840d28e729cc306b48b08ea89c9f3a7c8b08f509c3f40cc7ae81a91d59386e70d8e1e9c9711a42264e4583223a92720c26b284d38fe307861119a138e65638aa9267a2ac2108c21105fa1dda71bcfaf210e0cf48314e339baa2fca182c3051e923d3c1818f509c634d1c12c92870e1d387e70f8f2b028e3d3a717c333067a419267ac4490c3233d2715c2f506a1388e26c8e1789b6121c22540d98066036471140d781ae385a6efcddf1c2d386e0a58e1a9c4f0e5c3874ddf81b6377a30dc20b005207b4a4d421199e6084430d870e9c47116c0f147d78092094c03b43058fae0c14183900c998b17ac66245179b1e145a70fc14d0296050c7d24d37808a34da1b4c33506d1387612c825f0659032e0658e1d01aa033c7304e1d9d4a032478040cb81a203640658e649c3705440a28f2e9c33011406e80769c2f4cec77e8f069bfb096412f83289bef2eac5cf93b11745379e1a890e10ca258ba6f1cb850efd378636a95b49bbf03347804ddd8096119c03b434783ea4524195404380860d1a6edc0fd027d375e3e38b009ba311c4370420f852e083a6e7c3d91601372e2e185cb183d37266b68d831a620c9c6c383050326288a6e3c6850d2a12ca6e2d01704824092184c3050612413a6e1c24f2b990abe1578d6184a608c21b2d47906c9357e960802a93e70bcc4f946f989e21be2467c5630346233a68dc193032e39aa2b1cd1b0ac5001e14a8006801713240054a9f9abe358244cc147113128de8988d1e871b115425f800a806f28dc01b9203228e0c543a58647226e0bac5179147076a2a7c4238dc3142e29345208a4514aa373cb2c94da806f28dc54f8dc30eb636ec17782f105d60b648a38037108e0ed418a874b0c8e28bc4848a171492293c526826b0d4e0e34419920b2be620b45218a1d0d9a27748ed4a3785d6370c6e29137146d37166e182eb0eea28bc99e8a508b0f29042c38a48953f0c6c8a34a37946e4cf454f4dbb9b76370e1768a389b770bac6dd8a2f07b2485c50e4dbb9b760f6c52a4dc1827e07326ddc2eb145d36de0c396b500550d661ac8b629b6713dc92988aa9b63153430443618f260d826d4c7232619364e30b93849b23163cae79187247108f60788461047a57ec0a44d8f829e054c0aa8f4e9b17059c2ad492d8e5e0b742e7892d1add35fe27787ee9aeb169c3f74125ab4a04926b9c5af245535c638f8723145135be0ba8393241e231a6b5cf411f9206747484d678b9e22e26b1d0351f1a06247fb41f583ea08d2031c2db0832018a6b0cfd10bfe40026afc5e70bd63f2a6adcf01202a0a5480d4d579fd63d1c1838fd49a8f063c0c48f9e996332c48604b858e621cb43978b849a8b0f641ee8b76972f18445cb48d3a786234a6a0c19103163d4a69bc0e100ed34d6b5581869a5b34b47768e7d032a3a5a696cd2d200e06ac7a34d2d832206647cf4d27808e01241a94d21a792075c0e880df00ed3476024825700ed346616e84f102ea500c408452182ea0ee4a8085209a1f1c7c888954499e707c41084ceda6ba1c3c945818699d746fc2db4ce5a1d21dfa66cc26b290129b60d481a31eb526de2e785d114d920d641a8ea1205206a47a94835936e067c41a4cc58bfe17f486e4cb18bf2430a64ec3df1439324e7678f89033a40c2452d0a51f12141c857406380c6229487a4c8f8a32052201dc3bd00753236b0c874898fb31f485585eb205931f62f385ff206115de3538576988705d4a6940fb98fa03ea4d6c1750df1004ea318013030d229e03a80710ab5187e85b90c90c3e4172450c6c30efe43ac4c88731170903ee07d89ad198900ee13586ad0075127635e872d1b9e106404c88a1114e43a4428849d0efd31064768990893b179c24e4b95a1f646dc0ba87d90ad619fc64e4b0985da0f2ca5449358e4624d2504d053210e0c1c7bf49b7ac8a3dfa4d4d36121c21f924c5c2ef0419260e339888e83ef07dc34f497786e61d2a1c8c27107ba0e424a6c48d1881))) (q (ReplayFast.packedGroup 6 0x5cb1b8e410b6d005e45782fd0aa20ed41ea929f1c824a4c1c48a55187a307c5f18c31002e28b2720d15717e922be17e8539115e0f2c7208c28915f22bc6144e4d8cbe3932720ca55183e24d459a48af876a22ba6e5c1d50736073a68cc6b31aa922be61e8c1f1b9622bc565496d8d621b9a372d3650dc922166cd86891ab921de25c86e68d4b0de403b438f89e245dcafb42fd8aa615441da887707a61d743588d55071e25b45d08bff0c221af444284f910ca565c5e98f2505fa2f945fe84750d4a0b645d0896d076a0f3468c8aba910b35545ff872d148a2fe4b35911923ca2bc21c7c3d30d6235543ae88a310ee154c2a8838f1302308c30886bd110a13e4432959717b23c9417e8beb184211d435282d9174e26041da83cd15823466515816b1c8122163588d5518461cb45d38a4b2c6e160c1da85b7182a41248ab84f117d6379ca23961c871f0f4c3588d552c6e160c3ae88a310ee154468c84f910ca565c17e842b071e2212792c6b10d9a12246cd90c8910b13e4a918865079a379c82b8037062a0bc4515894d0e9605fc323888517a22e7c5f78bed15722d7c1ed849c871f0f4c68c88650aa21d7427c959705fa10ac3588d5511460e3c43b449b8222504a1c7c2d909f2548c43283b5079a379c82b831514562534586874b02d61034323842d09363c94419838f07260f6c1358aa89e4b172c361885b24164eac3e58bdc89372e7424d8ba89a330f4cb1b85830eba228c43b83b50b6e455c7928be914862e7c7ec8d1907b62c8c6f38b5e9e4b58dc2c1875d11461ac46e586c31aaa154c1da83cd1bce431c86690cb108e0e2485a8f24a19b306455f8b650e5a536c1ed8836a1971b0cafb84790f5201e41ed8aa908422da2863cd5512ae2e945ac84f10e6258741eb87c70d9e345486448778aa230a45d883d30eba1ac44518d55186e21dc43290c71aba2fd2864cc630dc5431e35f90c685fb211c1c482fd1f59431e5f1875b180a2b2c18d826b29f630c243bd6371852301452a859d076a307c2db8d1902ea455c59a8bf5261e2b2c6f3889504d62dc49068876a16f011c0e750b58e8e37ec96c4de7827a0dcc4bb8de72701086e14b821a945b16a498089bd1585286e87e84248ccf286c5168a6905022a6a18dc0550d5e0c6ca2986668637211c1c4831b252922be35588aea1670b744bd5049a0922caa832c2f507f11b5636a9582a0c751246144ced83aa074ca8f852b027a0e7c6764d1b808a346a82ec5e7207d416629b870d2d96073a159c2a905661a7a17ec139027a0bf282bc2f905de0f32829c6870d3212ca828cc25026a312a827c8b521e2123c0624dd78f8e5b946eb5049974e305468c8bfa9fb32f945cf8be917d62fd40ba86f885fb58d417e4f6b9ed606247ec4f7783123dda819c7270b7140be659904d03ad406e64184da99eb14a467a5019a84a30927aec2f5069d027622a809c990b070c64248038b4e200a687c1791eb9145e0a585168df3161437c458d8b1a343a31fc0910c7d366e3668d9a8f371b3c3cd46058b5a18122f9c5e10be5045e0a181169cff038c73f50178e8e52424b7c61712dd40563669224a01b15349d7427384de09ca310c6ad0c41100e30a8402a0171c7cad14a6387e2298a04ec0d501393ff63ac945c9fab1c7490e4acd8ec22b327e6c077141e1fca7e5d457229503f60ea951f01fa00aa790cf211f8730a45f585d118293ebea1f81ce9f2b037c0f446678cce1d2a770cf951ffa06447704fada52651f429b4fa59d3613147334f9988da528215ed5a71a3a0af25aacc25243e2d527accc491ee1379e1f882eb1bce1f927aac4db040a342a624c58b0b4216746244ef188d2112263bc76325c10e7e3b1839f066e1c3a549cdcb15252c5e52a8a430b96292a549d66117e92a36525968114892a1619983311f59163e2c78c770b52165c6384a75897e13147784a6fa062411c0d68f5a9387270c5378bcd07b22e62537c9c3162d26de53a89b714de174c5424a75951a2a4c2e68a749ea3186430b86950d1a4a5a743ce871ea2063c0d28e969ea33f440cc8eaa9e93295479bca490b9e291a1a5c1d3039e0d2c1fc4efda6c634b20d3cf511dfa069c7ac818d1e89069e0d3819b1e6d3bf67a88f49033e3bf27a8cf551ea2069c7c34f559e9240bc0c48ff2859b00241664d479eaa351c7e881951eb5351e6a381a11e8d3d568038f9f0312411a743ceed200e062c8234e6b9c1a06346bb4a01a96e393a46aca011b4d1e863d088d51cd63a1c0d58f369cd706640ca8e6a9de7262c1094e679de6399c0c88efa9d1f06547474f43a42e585a73fd40b26e939e673c90d4990f11c42ad4c778b1e31dc2c88c868b1f29ac539858f14dd37ee3a38379063a39fc6fd4f25ac6a1014749d3590e9539e62648f249c8b294c5118a1d09a228e266fccdf031606247384e359c6a3d0c7498fca9c6b38d4749818b1cf138d67228f5488a70ef41e08ac883c734ec51140d98006078c06c84531c693e2e01081da9ee3292c5ec85a717f53d760be82f900553d36036837c9e9710142814f49835a069c0ca8fc69b3b07cc118406780ce367279dc47f22553cae238874a9e43309c5f58c15115e2fea4bdc71b12f539a6385870913e1235646a87a1031e06947344e8f835606b47474ddf832206540c98ecc81af035c6ef4e919c3e) (q (ReplayFast.packedGroup 6 0x174c5f550e383020f4a820c1810b7e4d5c1e98e4e9f3716dc9ab87869dcf1d7445391311db605a42ad8b93108611b49bc8db699273b9c7cd819d208129b65368c92a1bb43f41c850cd8a72191c6048c29182a308c8668bea937f30246148c15174e418c9684345868a0752402c057100a26fa86cd157263529b65368eab033e39f286bc0fb1d0d435601494caa1a318f41479232869f547c1a7507f8e1626fc948506d805251ba7dccf15211e3ee483f906d000f03340035061852e0a7483050cf974e30a41ee8af6a19b13dc4ad50cb8e4a4462864c4331b653b167f68f7f03223b12829d3df23c9412675e8f7303223f82348c7610d121a442419540a07b349c7ae4dc78006103c6e3402d805e00b47394eaf97c2307490d8c1098af096c1054543a092150a3e4ce730f923aba2a1cc470a86315a662d03d198a414a81eccc5208a179c81e425d84ba3bca863d32f1d4542d6331866100ed41d60f794e0a0bb2f9429d8be6a0af2734a4d4fc7a0ae3f1ca5f50578d9a1364a5f86551c2d1b9635986e4a0a717e42f29040a093150429d8c509c2b385460985c717e9400619989b4945728ac1934fc788d6136a74fc2dd257d196e32d843b2511329674f81991f8d2a5e86b8c67152e32926cec33520e929be537819f1f3d2d0617a93ac959b1c6c38c871d168128863678acc8ccf199c541425584aa36721dfc3bf078a28825c1c72f0e622e0a7ecc5c923bd31265618419156d161e624858684f31d6c13c4f219e422fdc2a18c0e9f234cb49938aa49f1f1e3c5d64f6387722c8a7a3c2dd00d32f4c0348bda9c530bac1b98e2925d53c962ce85a117a53c862a0853b180139be6138a4b07922b025a8c27527f917be2f78b508d4b0dec3524e5b886a294c56483c316653906720845315620f245d74e419472285c1df8a529c4f318c3a44e158b9617245f3459b8b36168c2ce8c028b37166c52945ef8bc217ba6fdc1fb108d17be2f785f72089117e4fd845f16dd379e32a95d29a331cc45b14bcf9f22234a146c28d108d2c6658c919b179d33e67fc8f8f03223b5a676ccb3014a022426c4cd38f0e41346a349ffa0a612e4ac149d79b42062c67c49b185622e945b281ff183526367c68ff703223b52494c9291eb63aac0c88fd092eb17ac82e49699dce3e6c0c89000925324a47a3818b1cf924a60ce81891d2d237636488d68d6f1adc9e748d7915e54ca089c68d0d0a044c370472b82d247da2eac72b05d2441226ec6cf0baa1b8a15dc6cd09b9088615d86cf0456088492a48af88e21ba243bcb5f06ba2c8a0a0c14119a5060e3598876802f005c384952303051bb64eb89ff083226c20c1c017030616d634a89bf1169060e0c180170082060c2a8801727ee1a3434a86850aa616dc376896c8307060c4c081830aa2005c2a983b527ee1a3430a8685115e1b843238bfb184e30840b08bd8830744dc46b892911ae16d400b818307a5235e2da96dd0b7e005c2a893f70aa622be34a86852ca61bb69e5885e8b6b16e400b855127ee000c34686150f02015c3c68c03185e10646af8be08637346c37342f99c8e17fc6cf422d845a00aa00bc0170aa60c6c3b186ed07961ac42da96692b2e495c17c82fb073a1d2c36e869f091e1234b6e802a8b6b0c6c37680170aa6154468d93bb07961d8c6e585b50a56389a44dc4f122dd1bb618d8763002e228c9dd83d50aa6154494f82ed1bfa14ac69b8dca8b6b1d8c676431ba26e0c6a2bbc17512e90c6e00b83d32c6e15fc2a985510aee13e443295972dba0f3418d842b05de0bc442f894d2c6228ac16a8d9b02fe36dc1fc852d0ff515de00b83d32c6e15fc2a985511a361ac43ae88a3079a379c2bb86cf05a60b54ac190b700ed15de00b96370afe154c2a88d1b0d621d741fc81d3296e4d74ac1863f079a16dc36e84b31bf61d2a294c2d305aa01da1a7c969069d005e89b8016885f11d4a77433f89f216fc2bc42fd8d121a44373424d881e0e2200bc2fd0ec6005c27c81812dba280c387401785fa0c4c00b824d131a58dc2db915717ca0f2c3ab83b50d861ac47268d5516c22fe45928abb17fe2ff423c896d05b61844353857723761b3c1338af086731c7459f424d802e0bf418983b50a7209343589637079616dc726915706721d5c5918b5f17d22fb455c872305b61cc4278860f0f6e15da19cc6b11aaa58dc2c1833916ce30545958c230e62589416d861113050ce62e586b11c9a355419c8c1916ca2ca455f8c1712da0b6c2bb86cf21d2235c57a43398eae11e4afb88910f5201e419f833907be2aa42cc8b68867f1b3c4b64339943a24d456e424d802e0ed429c824d067e167c19c8beb17b2309c60a86cd0d521c6c278876911be21bca38850b0832308219cc2fd002e093419f83130672440c3c68b6f183a2f8457f83df0dd90cfe8ab8beb06731e345f9424d876a093425d833e849b005c2e583390b3e16d417e8313049a0f3c31686550a5251f494f838927a2385491b8c2e86730bf425d8017076a0ce419fcf2115821aac61343399a320c4c126c5cb0eae1d8c39c85131cde3d8c2789625115e224444787a9253e482c03c85b911463e7c842852b0a521e3472d8fbf21b22dbc61a833f11960ce419e842f0fa6231446e889b0e3e093432648afac4a223c3c68b6f186a2ccc398861105b619ca00bcc05115e) (ReplayFast.packedGroup 6 0x13dc2cb95748c870ee445d42cb82220b2a30dc71b0e322efa188c6430ca236f4188927304b6186a449c73326c2224c9c04407880e2702217d20b10f610ba582cea321ce405204bd137012d280e2cb873b89ee1ca42e6843322f636cc448920b0e7a4ec2217d54f2339025e04b8a4a86731c741e387690e76236433d957a812f025c614409ba7661d8c1f382f31502543447386932d3203e44b691751251025e04d8339085e280c582921f184a025cb1b85830d6222cc3ab8c09130230545608c2309d2184435e8af713be099c5f589db1c921a9c6104097867210bc501914727660ed4b1b85830eca05ac90f8c09182a2b04595879917f613dc46388b102221c8c44788950fd221bc3ee850d036a06c429f809703c12c16501842f150f16dcb1b4a03885e0ce404d87e722fe39bc6208b8305da280c97680152a0e2b046118b6715ee2c14543826707be08646d29156950f2a1c66a8b04970739bc1ea855d17053106217917f184e05ac7378c15158236445fd4b8397061f0461387571812260460a8b2b16ce308c27484f70e3a0b6c57b956f07be31025c1cc27181230545958cb717b1276e23c91991155164e38e8592885f0ce421786b113b6487c61287af11662c143d3c3eb199910be19c809b085e1acc9a88c251a9e22cc5c18d7f07aa4bb46138af715822d9c6118bfb07be26443d39300970706049a88c250d66353c4598d6b0aba2c12217c3390302026cb2e842f05da58a43f392ed002a2c1657b8c0917d62d9c4568c22885f0ce40c0965d21ea1d5c04d87e707aa570c2ae9377160a2e0c62b842f15ee2cac5ec8b672d620f7c67288d898af197c4238c570ea1379e1ef877e9aff060424185810e121d8c4c090f5140a52ba501c7251706280c6f38c249aeb103c6d449db83021ac43b186cd09124d2466687090d3e0e648a347ad8f26192c1f5937d07561eb44ed4d6b83025b6c58f4d4f8f2609dc9fe4d41819e43cc99c4cdf83024c52669c47f06c11ebe1f38a8125fe1ebc5034ccd830226fe9e48a7686732e9c6148cd30672026c5fd8c0915821d7c66683bd25da26fa666c72f17f63054595875f02ea0ee416e872319990ce619c8c288a8b1c7c2a243398672480c6048cd301360ce48a38015076a0f349768bfb17b22b046118b6709de09ac3088ed3101e20cc38f87fd184237ec87c4cd3a43e3092408d5111021333627b8cbb118d332e16e871719771d6cb464ca782ea5522645c4f72b1921761e687708673309c5d3885d2ad6309419c8c2917f630245a68b66945b0b745164b4d8b5256e2516c5a922750ce63aa809b10ba4bb419c8e49246e183c3518c8b1b2a332c65d8ca7169a33342778a2d05ba1ccc95f4ccb86721d545018bfb165630242778e9f1459322e8678bfb16562bdc2d484d098cf08548ce4b4b89de4d7a19cc71b067115ee28d857a961f10ecaef4adb99be4332252c0a72296129c25286b3011212ba04dc09b0ab110be56d8c6719162d2c587842f199532e6388861124b52b86251925a952b09dc16b48dd8d9e50ba433c8dd0dcd08ae11589dc8c9b40fc7ff818b1dc9118e231864d10ce13aa543cc151812309c5ec8639184128de1768328943758443704a038e5e1cb465c48bb87ba286c46648af8f521bca42ecc2707822e9a155d0dd21d5026e89b8a4b115e28dc04d9131114e0aac35882d70d9e443c0ae8d8d0ab50aae453913101360aac45796370b6e0b5ca9d88af013628dc4ae94b728ca392c543448f9b46353c0ce8cfc81370aac51b848f226216e48bf8e871a8e058c04d448f855622bc51b85b928ca45fca5b87868567217484742ab9496229c8988edb115e0aac24782b30912542c16b448f9406541c16b42b3946e22bc76d9131114e0aac45d82b30d6244044598e4b2a7241fc24789a3150d29ee6b58d411d42062473a448f8ec216042478f810e1e318c570815d03a2443c1fc48bb8af63fec4d19040856716fc28d87091346530c159480583a622ec0e742b3a2aa28141e9929d0ac50aae3b088af146e06040bd817f100a29ecb1b85730aea3b9c35888a7226249742ad815d05ae0acc15581d4950f302487a8beb184610cc81d8f97033a3b8a53dd465115e28dc53d90e3140129ee0c08761100a51942c18573181230a46138bfb174e0f04adc8b67270a0f4459582dd022244ec3be8f8894bf14a402591a0915f28dc6698a5f115e156c0ae81cf149622bc2ad816314f641942dc4a7b9a8e1e8486c80fa94bf334c51b8539115e156c0ae8169039e441cb1b91010e96160c323865f1aea2a1c53d8a5f1afe2a526baca3719a622bc2ad815d039e441c880931b0d62058c29c8d751251441e52588af0ab6058c898910720833fec8205107915e156c0b185bf22ae43d46598928a20316c4a7c507f8e1241fa866cf4f1d3a06447e250418f421a442be4cd3946e4104669963720cb1ac42db8d5522ae43343744cd3949616e4a32913120ca455c07d8cd2a0cb45fc7cd5041949620140bf81810ec228dc82096370d62480c2b985751aba22bc2ad815d1aaa44c476d8e4b26121b9c387842b0d9e1034832961a9aeb30245ec8bfb21ea13bc36694710dc630843238d74a0830604a329131146e41048ab86b3220235547258c09184e2e9c5f58c23078210cc87190a6a20328dc89894652082455c87acc091852)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc45d897725da4e14323853909da1fba45dccbd168e44fc56b48939b2a2fcc36185d3180638cc61a84ef11262ccc1dc8cb6915309e45d788bb07f209e461e8e6f123630444fd8aff1bde09c45f08bf321d6174c23a88ef1c42460c6f986a1115225065b788ad186922ee13c8baf04f230f460888bb12822fcc6f78aff12ae0ef456449578ba61cbc21288eb21f623bc1ee95d910da2b224a0ca2d17c122ee48d8bf317c230446f78aff08a6174c397847504e20f7421288bb11de23ac8c1920b2c9e43ecaec92f10d4222a44a089770c8e4ec432f8cce92832d4c1e88b4f08660e2493f90a6916f2b8c0ff8b148c3707fc660427984f2186c5d882750ec22e8c7208b9d173e11d42e985ab0d521b3c5d0871b0ed223844278ab12dc20f4c4018ecf1c262ea435795ea8c37186c13c8bb117460f645cf8ba115ca13bc2e9872f2cc643ac5ac88ed115a21ec1f28baa8c3709e45d18bb107b21d8448d8b9d0c360ed41e38957163a0bac97692af20fe268c387461b8b562e7c23a85d30d522b9c30d8bab08661d545728ba10e361da4470885b2416567426782992339186e2d586a915ce1d54364862d0caa10b44bb91b307a2186c3b488e111b2216c8748b9f0ba611d48758e11099e22dc14d8ae491b72ec41ecc78b175909e61ec8279182609d44a0838b04ea0f045ea86a90b562fdc38d876911c22fdc5f386c3154e236c6064aa7809e57bc553494192822f542d58bf70e362d8c1428abc954f191c0b08c0a92830f046ca8bd50d5216ac5fb871b0ed223845f38c0d0d86236e308886d15790e2e5b181ff181d09e61ec8275071609e415883d904ea0e2c1e08c050e3616a45f186a90ed2238446d88f397ea30dc30886bf10da2b2a46dc04f2bde191c0b08c3084f309e45f18c050d5216ac1e0871b0ed2237c27786cf0eaa46cc46d873705c659da46dcaaf11e62e4213cc6cf0782365446d86a90b56250438d84ef0ed2238446f827908ea2a9c8d98e3f19a21afc4368ac2954f1aa42d5871b0ed22384427841902c2200c49d864712ee2a9a13cc4ef192a46cc3998c9104f205845b98b3c92831b3c63c8cab2366184435f8ca9137a23844368ad491b70f046228c5518da16a427791b30e6631ac4de88e111be482c13c93b116e62cea1c5c3d904ea0e2c57042758d9e1acc24185ad128212d413a929d00b6236a570c3c1159a174c3db86a90b561e2c600871b0ed223841e98ac71c22206a3dbc78b17bd0e2e39783c10eaa246c57086a90b562de436185d316f61c6c277876911c2236487490eb07a638444b2838b0f6d2dee36185d317022d841ed90eb09462dec4774b818d5236541f88c5717fe1da430888e116f721b455d4b798b561aa41e08be50e3656e43b488df0d9e2d7c6ca8bef2366576c5f682dd02c22c8c5b9c64712ed2b8639786cf07821d545e886c30ba62f4c2d484ef2b722d746ca83f117ba46cc2198bdb112626f45908f4711bd18163c58c7e87b30f64579891b07b2304c5f383dd07822f542d584a31bf50f661ec8e7507b22c041ec8aef0c0a2b3c48d8aec959f1b0c1e086a90b562bc457d871b0c221da447088df11b22b3c4b246058ba60f04364862d0caa49fc30291b315da16ac5788af92b72106456f90a512ee0f42567d5db21d20e2c87548f384d6402a1ecc3d9159e2b845b988f317c628b62d692990c060794a9a48f3945a23ca5b9cae10d922dccb4d91b923ce538c4974b7397c630ec388925b0c1e538c6184ae187820f743c582ab180205ac38d93c115c22f7a155c3dd05552b3e5fa8acd8f162fc2479ccaf197232aa165c2dd0595187e4798c54898f1b2493a860887b30f6430f84c712371acc24185ad27824a6466184b4898f0f0448d83f9098e1b1c13883c107ba174c8758e2111de36944b285a9155756e45ae491b92362f8c6028a2d8e36496c3088c3692371b1c13883c10e5e0f742e990eb117623bc47590fb2cda576437f896516422f741b988078866488230fc8070c3e46e424185ad25321c3430181e7294e36fc6b289e4900f2fd41e083dd1afe201a30fcbf507822f945e88a2d12ee191c32f816117d90f66364862d079e195493f860523662aac56683f91236187c567871b11e62b8492d83d90c1e2da230fc6c704e20f742e990eb0c3e3884477896517b52b364bb83d1159a2dcc5f1967524b52dce1e0872f0ba622eca0990a495571b248d9862d0c0a1954555897717ea28b61e083dd17ca28b459144c7898e1c6c4798ae124b60f645cb48f39a8a1b645bb44c784e21d545c08cab18aa1cdc1ec8ce304321aa4263480787ba1b14397827118ea2de410c91951066483490588f3100e1092567cb8118aa32a41ec871915c12aae13883c115562df46228c7907b24e6a555c3c1159e16a4adc8b7316f6402c5554acf987e2de45678c730b561c641424e7596021e2c57e4ae1878216ac5704e6f9e0230e26fdcbf717aa2bcc38d925a9b7b2d9436c8bf89b4b2bc45b08bd304e2338c4b288329aff1b645af4d6b912226cc905829d2339225e27782db0e46225a6a7d2ed11464aba65bcc0307a22ccc8538111196e507c7c446458c8a4672672c3dd2c4132de725860898af1c6c3788c0917fe10cc4494c41a24a2efa611cbf3177e3072604c71b0e3a2c925dfc5cd194d203e38f880e970723648ec88df0eaa) (ReplayFast.packedGroup 6 0x2aacaeb803503864c6c87383d308a6446c5f04ae3a90a136a555c1e503ce122427286d327a6135406081c3037e110421d903d19ae098c82b48af812e055c4e28609051f13944578ed109121b34aeb803529ee03049198029051e274c0e4951c915f122427286d324ea4f4c26a813102d203042208b41115d253e4a78b18938b055c42f8096938707546ed81d2915f2c344e9445f8282117c36c465d844a197432046d9998e584c664461f97122e6c5718b8b07ba14922ecd63f187a304457f8c1d17c20f742ca89c48a4b05d44e240ad82ae44e405644d18d5216ac3b4430d97a605bc5ae40ad89a22ec42688157012e02b4609830d16060ac2186c30d0a4a261c158452587f20f0436685bd0c3e180c1e98ced115e3e646e7911a861b2b9c36886d902de1492056c15709a20f04272830d018654ecad6950b07e202b426d85bd056a121cb3290e70fda48cc16383d3026e42b485190a9216256047db84970a32316a186cc13012e217c197852510be17646f58c3b202a1b3460f830d166a0bac8f3915708d63ab4130813103ca0dc430490d106a117661e082b518761c445f186a9138514961e084bb0aca00d4572842d18761ca43888be3180a1aa42d584ef0a7a1da446f886f10f64c5c93585250bb24cd4a1c49c38ed223648ec8c8b183d1b665cc8caf13861b62268c157012e13445558b0307b12aae1ec885f930e217a268c157012e13942688aab2a7656b4a8585bd05fa3e0430389390c052aae1e083f90f162aac1c58c01169a2db2555c7c707821b344c383d319da2aac3c185bd213d2aae1e080350b5251f488d8bd515562f4a581c0c319e213944dc8fc7111614a2268c3c102ae025c27286cd09761344061953b015a56b4a8585bd056a385c1e98ced1e26114476690a928e6033ca4544d187821e2c268898715ca128c6078afd19ca3002268c78b09a2303c42fcae70b7a217a268c78b078213442de885f09462f7c60085cf0981217e30381e503ce180c2728c630aaa217c37444d18f161394aeb85a901822b9c5ef8afd18021aa413883dd09a21c6c2ef91e302d64d2428084ff158e47fc575d00b18592b9eaeb80bb09ca26e463186e92aa21d2a572c5ad2a09261e36689870d6613944dc937f2ad916a62d485ab17a52b868eb81bb19e12b5e32b8b0e959f1a943a6415b82b603fa30fc61f160522be5c68b77155e13dc457958c954f1c945c348a993ca1d22186c2dd0e2205d42cb83c109ee1ca46658b8324a20c32379c6d32b6a25dc97692730cba155c03b8cd7130e02ec30393d30b790a666f080ac84eb1cbc3998c3682af44dc04b82750532055c61e86f3175d1f2e219861109ee45ec4d989db112202a4132920b18ce0b12379cc1d0de6117e608817508bd1bce60e8c1102ea271c3678bf30d8611e46538891112a1ea4905920d1592114c1358421072630bc37e95ef0076375461a8be12d221f2a0abc27502ae2e945d18b9f22ba1ea44718ab126022e820abc6f302ae22a24abd1b318611bce4ab815782ae165c5538be718861ea43798abc954f05d42cb83c10d9e1e2c46387a911c61bcc4de8ac723662b0a0abc27502ae301c6de8a5b87b62d920abc275180e09d40ab84a3084b0fc49c08977287e197c4d4415797d20f4425183c10d9e365460c8611086610945eb86b323ce363432f9391089a41540ab8b28884b1b0c59496b111c221b455f4299853210945d7491b89ee1cbc2ca961d086613dc2ca8d6b0839109614c809704ea30f448d89c718221cbc5f98bbf0f5223c42128afe9237271c65a8b0b0e5e109447591b718450a6604b82750532246c1ec8bc717862ef45e682170b2e22ac3d488e3137a2f2ca718a03175528b68ce829d853a4b8a48dc91b145a22a64548c128adf1bec37a86fd197615ba454c59717ea22a44554a2d9236255e13a8c1e92370f0448d859702ea255c2e8878b22860e4457e49578c0a0f0439785cf0f164464583491b84ea128e3c58c1a8533025c13a87390946246c5758bc717862ef436385970b9a11e48ae88910f52216c90588e3042e26f45e5838924fe18b45d5861108664ec48ce92e30996090c14c80ab12ca118a48dc4a31746128c13a872f173e2e9427b859722ba587444787a910de238c3e3891b175239044de491b8cbe0e244bb840f163a36a45d044a384ea128c6098bf5183e2efc454c7a90de62b2a251c275094622a45f38c070ba234641e0911915e522a6454895712362bd24abc3c10b2e1f1c968491b8ba61cbc1e09119084a23ac87d8ce316c9128e1e0827509462f9c412cc0715e62fdc23c85d109e22092251c8a90ba61cbc1e0878309461acc459891b12ee4bb4323853912ae2bd48648afa92af174c3978425223223bcad48c1892370f0448d8af515ba42cc578491b8c86446459444a38f06174c361872f078216f448d86a908ea255c4bb8655159e09c41ee84a325e1255e354878307820f446048e0b0dd6468c57a491b97ae22ee88c8aec91530f0413cc72f17d24cfc577427584f22ebc13c82751879169e2d3841911a221c44c9427584f2304413c82751151224e65681ff16fd09d6449827517c22fcc2e983d3180630e429e8e41159202648578ecf0abe029a449c893182227ec5f990eb11d643ec5b78ed31591224e13a86cf0ec20fc44498c59193246cc52d8cbd0832)) (q (ReplayFast.packedGroup 6 0x1eb21acc6b311663064179878317f213bc1ac96cd157d0d6621988e1085e237a139c61b17ae16ac5eb83d527522afc04c960480d31e2c3aa95e1199a0f5c1f583e70ca201a45938bd515e62fdc4b98b63181e16ac35496b102221cc416d8fd511c2237c46c835b06b2213c40996b303f6211c605860f135e10643f8965109be138c27984f504e501a660490eb11da23ac3d1806909a22c82034c72f0eaa5ac45768bdf16ba22b416d8bdd062201a2328cacd16462f9c5f28bd109de1aa449d840f08320e245f646438b9a1d6435f87ca8c3f1884617461b876a0f1c49b8b290bb3060458f45918e622a9a2b7c53d1135149605280a71966007c983806b1b81121e807811900d6586a22fd35700d6270a0abc10f227202b60ab8bb102ae2e8c056810f02ae117c061953b15622e745d095ad174a173c23b8d671122223c427887b2a16136c4018487085a51f45d4926b24c22eb4328948488bf025c056810f0d62581c8eb845f084b1094b034157821e44e40ab445f845e47420abc10f015a025c0ab86b12c0e109411791d704c20b5c061950b09b6200414c82b0871709acaae87f923b2449c68b4157812e02b4087845f02ae1ac4b0391d7084a0984117852505ae030ca8584db10020a641c545258d62581c212822f23ae0984272859102ea1cbc2e788c7111e21ec16b80c309b610b4235919319ae37b20abc097015a043c358960723ae1094130822f18024cf416b80c32a16136c400829916c100ee23b803b077a055a22fd02b0d62581c212822f23ae098416b80c32a16136c4008299136110968eb826109ca1092229c9b918c510968eb888b116626e463188d31002366a155d13f182d08be2af9398821f44dc08780ad012e0aac5de8bc3178240ac5e384790b9a16448c08891111e21bc43d8425179a264c935840f08662eac93b822f176e49e45e54425909e49dc8a38bb7076a10945e58389108e103c0fd891f156910964018ab48557043c5d18097015a043c21282ab1742114c93b8819111e21ec4378891109e164423c85cf0a4a117c5d645258b2214944c98b9d08322ea2292cbb51792200c559445f932649ac2078433045e2eaa229cbbb24ee14f438a85cf09e22eccb16841d24922ee4448840f045e498490586471bed10961558ba30e5e173c27b8b9f174220642c88891111e482c43d83e5175610cc9d8928d1b650aae8158ba4821f44dc056875d012e043c173902b0556109493b8bf508a6307ca8b889105622f8c0b688f288a71d6c8e58ca119361b4456a8c55194e11e40b6826b0d5a2244ace8caa884b0aac81582e7021e49dc3b38425180a319460f817515962f8c4ae826b0d5a3ff461b4425991231e46228ad102ea10941358b7d05c65342155d02b05ce043c155845317ee2f9c3619277180e05d42c88479157a303c2b78bd488a7043c173902b05561d7439784530d86174c29284ef24ee17642c895172c3a223c1ed887b0c361ac43b783b508be38e4563816d24d610cc562456f8e2a0ef42b7803a8c372f7c5ae926b02da34322ecd2770ba61d743ad8c1b17ae26c455f847502da09ac3568c190866567443e926a8a4b1b0c93b8bf917a62aec2ca83bd08bf09ac01d86fd1add114e1558be50d6249dcb1b876f0b060ed43ad8ab917d22fc45e894bd02ea4b4438a856f0ef62412155c45308be0aac6039517112a483455e84251da62d8a155c6c324ee1cbc2e984ef055605d42c895171356224444783d707b621ec292857715520ef4135880910d915de97693810a7257f2292c42516b90aae2e9927717ae0aac55f84250d5a18441de826b14b64bc222fc45f17ee43ac6208bf888bf0f6c2128b6088a758dc8a384250b060ed45f3843125a22fa2218c3db16bd0e4e135967085cf0f348a342ab92ba306213cc5af10b907fe7b18be516462fa44968be682e32f945918ab917a244fc5f6416da1ca53ac2048d92821f40ac0878b0115e249dc57a86b124de2bbc40c8895241a1b0c0ba875b15da2a8c13589050dfa0e4a087d02b021e49dc1388bf50d8e1d9c5f184530d5a2b2a087d277021d04962c88576821f043c2c19636821f40acb26812504f2209408786c507ba09c439784ef0ba643ac968864311de23ac87d91952bb205b4630886d15b105b61ee90eb11de1b140b6939310da451c1e68aad1586197c4bb416d91da21ec2e9872f16ea2cdc1f28373100e317a092c3dd04e2117c0928c47192e11d40ba85d113363812092c3dd25a22fe2087c7150e4a07fc1ee84ef0556174c29e90eb02e205b447688eb10de21ecb0493172b6649ac967968305ce043c218812488bf0f74638852518dd114e60f8c0502ea203213cc27917cd055e377856e8283136c2358f80815b02b45d781412272055a0a0c0ad02ae025c0a085d92b5a117ca9d80c309b656b42de950b090e139430384530db6196c32e8cd68bb3025c0ab8141053254ec061950b2b5a136c24385bd08a748cc301428f85d60ca20a0c9c5015a0a3c22986d9129e05040ba88b711261b142c8861f1356186a229c28f012e055c056845303ca1764ab68deb202a455c2358eac88a70a3c4e2809702ae114c30385bd098f37ac6598b0488a713944b186070c12131c2de8169026255b46f5901521a203042208e2a851f27140568e6f138a025c0ab80ad051e22bc6da86030b5a) (q (ReplayFast.packedGroup 6 0x579cb58433991660f3c32a969519e108b65b8873704590c461f5910311f20f54169904b249d0b9660f8a8f056108ae115950a84e70f1c59a422d966a16946184227a60e577ca2c816d0876089c0bc81371a4105b6aef9459088208b2055d1cd02ad01a60ab91cd015630f40558c1104e6055c03480ab06721b3c176950702fa05aca9483b507d615944e3864b04ee1d8c27b872f17e611e436185711122223c0ef831110f60e0461a816d133e2b2461c82e517c225f48f3802b29c6191cab18c2f03f61a9c389862285cb165423c8571112a1f7444887fd109e1ea44478759133a26645648c3916de02643568d330c4206cc25081b509c630bc209814b0c1e5b1438981e104d209b446282e50fbd0e0639783e518690ce6055806902ae09cc60883390b2a0f543d68be086731cbc27b83eb04ee1e4c3ac856517e622ac44783d52ba2493c3d6817d05b20ce461787f116650ce6357840309224772139c0ab00d230f419c8c110aca271c27b872f04e50ce62b287828593099c23c875905921bdc37d83812a1d0b2623c875922f6587444886f521dd09ce5f988ab2c3a224457f920b10b611e43ac8ac904e61664a718c2e851b1c5c088856e84e730d46ea8a2c84872bfc1ef8b6e815701a40ab80ab048609cc6098bf50b9a0a3214ec6cf0d5e197c1c491dd23ce5532146d52905da541c0b583b515963644602427382ae0bb4a83816b2a520ed41398be70ba22af46c88bf684e7055c176950702fa05aca9483b507d6192c13b87930b2e15943b184f70e5e173c3c588c71122223c3d4887b11c626f414684790d861b3c1888273185a538c619427387ca30ac4c786af0cbe0e2413991dc851b259c5f88bed0d9e1abc32f83890d3e09ce53c954c8487055c05583eb04ee01a412195d107aa05ac609924f05b252942cb875909ee09cc8ae87a9166a238c21792c70e6e2aba139c4f70b2e2cf45688b7d0d561cdc19c424382ae02ac1f5827700d2165cae883d5086a05ac927824329a61ea447189bd051a4b1c492827315850a361f5924f126e2cb4139c4031a1d090e5f385cf0f5a2c8c2c98bd0815701a4055824318262c045fa915d0f52238c2e682731595090e2cb824317ce17445798abd051a09ce23c85970eb21aacb6682730de222448bd428d8ba211e43ac88e111b247642b486fb096a2af2121c5970eb213dc39785cf0f16090c23c915d2c3a224444787a910f6238c1468afd05922b1a146d20b07ae1cbc2bb829d15be0f941468afa853b0f7c1648aa88487173c27b8aef159a2ae4121930117c9090e362872f11be236443d90e90efe0f5c1ef857716bd02ae034829d18262cd45fa80ab078e165c8ae87a911c626f46188c3b29c6280c61b40ab8b2e45743d488e324da19bc38e83c725ee26f496386751122482c42d85cd08f21ce445980ab162610cc9d8919d1366132c12180cf08c502ae39c859722ba1ea4471926d0cde0f1c4de888f10de2244905885b0e3a4bdc27b80ab195633441268da88157173423c84332762467497184cb048602ac23144d198620e246ba8c04853b01a40ab829d17ce2c9c2e883c70f16303c2688bd50d6622cc606872d09e62d8c16d897b17ed13ce2e883e705e64c145fb816b1b222af2268c5d1078e13045fb429d8b2e13dc39785cf0f1613448ae961d1122216c905829d0bbe2b741ef8b1b083e22cc2438b2e883f1a2cb19429da2ba1ea4471888f10de2244905885b07ae13dc2cb87590aca0f1c21796b1258e49b44de82d905b61a849828179156e13cc459829d0c2a0e24207841f1b52140c97f8b6089e72bf461694e3090e30ca14ecc2b0866467414e8af889a32c8c2e7872f09ee1d641e3871d0dd62b345778bd10d6622cc5f784cf16be0f9c179930517ca05ac6c88ab8899f1b141ef82db258a379225ac6ab21dd121e2198a2c885f238c38e926d0ce21c02164c6ab04e709ccb66428d88661912139c6ef21dd01a60ab809700d209cc60e410d8d5a026413383c308ea3aac67d84870f6a1a0473e88510ffe04340d0849f2aba137c164894a84e730f40c08ccd07ce0fac1eb95e10eae30445f9899f18062f8457f8ac921d62c7cb3f8475128223bc1da884f0ffa166430f406982ae025c034828d04e6307a1acd5d50fc90cee35984b484e757845fa82ed2c521d545f18c0516022b2c13985ab0d5211d4133930111c2213c3fe85992b3a30c43108c36851b01a40ab8097051a2fa42518c0717f20cec9808abe867713bc2e9872f11c2237c46c920b10f643a41f290eb18320f5c219919d0aee0cec5b243118866216c90584cf2cb64672146c2ed0eaa5784666962907ae09cc14686c3062243ac55e8bd517ee2bcc35582670b5611d4980900b11c2302c42787fd2b3a1884606431191d61e8c188967f0e364c043b486a9156d0c4647587a311de2aec5e98af10d56099c2d596b712c90a365668be517a22bbc55c93010d52026413388e120161ff41468bec84e70ed41e48925144d01a60ab809700d2307c0c095e1199a0f9c6098273127a0f5458f42738e3a1d545f18c0516e20ac4b5884ef0e6e0b6c46f87f1258a30c41888c3680d3055c04b861b00d22fa42518b29180e09cc1eb83eb07ce43ac57a8b6511d622b43d18c192d621f045eb42738ba61cbc594871d04e61acc4598c1906b22d944568af507aa) (ReplayFast.packedGroup 6 0x69444888950f52213c3ee88f105121b0c21782910f26477414e8e9925fe22843cc88f5116220e43f483e106861ab404c849f036a06cc271814b03c110be0d288950fba224442794bd0eae10bc3568099094206d4207838909361102144c17d076a5b644b38ab902e20cdc14e828888772fa455f8b29180e2fe41558c19013204441c4843324fe39da0e6c2e90ed6025c2d9858302ae5b641e4838708c6137c20e81cd03ca1804a0f848b297a0a34212843b01320a4432583eb262239f474b8eeb19f20dfc09f80ef029e3b0c7428333121510765e98b2117aa2f5c5ef8723022252f42b741cd8b661dac26f85832db210748078121023e01ac0138025003e192c758952b018a05c40e6839912de114a26fc0a5014e54e4b1d8023004201bc03686e90d9254ac33644c7964a30041ae8b608877109404c86ad0d861d5c25a88191122223c427886f0942200c20783f329c64f3c21d96c087e730b4a0983f3181512d65fb8c0108821ceca718bfe884b2a945638abd15761094391856e851b2f9c5918bf1051a2f92231c2e90ed6025c2d9858302ae5b641e483b50eca1ce4459846303ce07943009321283e25a43cc88f71a86131c25a89611c4d12d61e484b50915131e1f593c91c4d12d639c8757085e1ab404c82891cfa33ec77586c309be053c2a485470222276c1338adc89172afc5948bf901325b4a231c2e902ae1dac45980970b66160cb6c83c90916107429295392c760f5c1f583e726121aec5c2817108c61dfa245c12127d64bec035801088c723ac8db845317a620645eb445387920aac21d842e85572afc59482ab17f11076b6c841c88832ff459294ef15e110ee36186ad07ae0f9c1648b8524822bc2144cbe715de2f940b882671ace197c423889103f60a22217cab9157a2a8c56286c31235109655281111575107e55483df154510761e48928849b2fd459a8c13159609349348c310402307c2e6927717c64a8c602424d8b0616cc2d78be3183e301423b80990d5a17344558723227e04444488c311136213c29e9593049a30ea201cf7d1fd6065484b43c9879217442e78be6834b52f42b685710b2a13dc5ea418f9d82100c0d2818f1d19100e2018fc48343107420f81a1031e3cf220fd5791ef510767e29025032a3d3a201c1991d390f26ad08be8878f0d8c98a92cb039233c2117c09705d208bc0ab43818d621b34b0391d10dc1090e75e94d9203908be35886cd2c0e1094370822f04c20b5c121840286871cc43ac8aa5157a2adc56182db0b9e13dc307872124c6107219ccbe307be2d72174c16d00d208ae36b815682db025c034815702da08ac1f38ccd1c760f1c1748243187a2c446088ac9183a30d45f08aff0b9e13dc30886ad08ee099c8cc841c84871394540876308a508ae04b815700d208ac0b684cf05d20ce46668c3d18222b245f08c1d0132173c76b840304850ce619c8c3d08c60d0a174c4cf0d9a11fc3599015160a3a8c220843b084e0ba4329842e86870fac1eb8339099e304461c8aff15921b141a18c1d0b9e13dc3bf88ed11d621ec8db841d17c24054216926b18050d0e1f58aff04ce30e427281812bc24e9428084ff0bb22d5c601848b17c247fc1da85a7185d05b6115809700d2055c3b1834315020e040b684e508a6055c0348097078e131c1f38ccd096a0f243c584a3083e30b45ef8639181d0f1e1f38ccd29c60f1a267c6cd196637ac67644b58f162b1a0b6c15700d20d0c540876309ca05b4229c2770c96030c47c822919e22d120b6c069012e055c115816d06850f1e272896315ae335c229416d89ca0e041f38ccd159630ec60f8b010d56099c38885972d9a23841e3896315ae05b466b864f08a752b430343c7898e30dc5f182278c221b0443a416da60e2a041f3876302da089c1b8917c87030f9c176876311ce4d844bb92ed0de6095c2388bce8687025c034815707020f1c2018342883f1b3453386af29c6198c3308d5d085e556c7568e168687118c3c58afd181e2db456386c507be099c1a184a30b9e1dfc47587a3260230021a1d5e1068630045ef94e315d5100e06188f92a16136c8378f80878f0ac41c0c1570456025c034833999aa0ce42728343295a181c30181e70aaa114c352874a868733349d295d7006a13fc9198e2485cb29b43be883484570b94034815706860e0411586cd083e475c6ae8261085e1a74b19422b88c60dfc3ab8c11166630e45b7835d0806307427b85cf1bea2514476822b15fe090c98c438185ca30f21a1c2e5012e01a40ab8c3d06860f9c1798d65078e217a1a1cc1116662c0c19c8c350e5e2dbc3ab8aff04860d0c60e84f70b9e26441c088ea86871d5c9d28c0309da1c8c1a14403933e12d21e3c3e705e64c140bc87ec870330d430887ab18050d0e10c83df0d7a184416d872f099e230ca2f881d0a3e0d0a172c06902ae100c172878b0bbe303c4cb86cd078e1c7425a84a310162f7c188c47f2572479c130842e85cb139417286cd166a304c15884f707ce0bcc20f930523ae35740b58261070210bc23f8be28457139432588f904560c42265cb2916ca0d7460d44b587aa1762231c72f0b2110be8e984d88807025c0348157085e15942cb8435080510be30d898709ca0f542ec82b508071b344c384e5137216f4090860707aa33b40f38f871bbe114c5708ff28703)))) (q (q (ReplayFast.packedGroup 6 0x9967b78eb903223f72117c1690ab5088e2f385f92129087e9b481651e9906de359848313b228820d9c05b043d06c60c88f9c821f556c8ba410b8d72334a04dc733044501a60db809b021e4734034809b0216451a04dd137013503e6907930e8137177407c8069036e2c9c5f38e15182608bc6079637228e25742c183b5181a184439682e704ca2f542d88bf7180e044449a95f7036617f444a82db0fba2d8c04d81b084cb2af439687570d862c9c23a84e1223e1ab404c884b10a643a442a95950ffe1dfc266826505360f5c0548af324321b3c16382c5050e4f441008847181508be07c878f182507fe16e8300836b300449a8c1a81f344dc18380f90b8e07fc0da8b350d861cbc1178b290b160aac21684330c5a2cba117c1ff036a2cd407c830700d22c9439785c70a7658dc4ae85b1165e2c84219911723f907fe18381b5166a1e3c59841b5836a0b9c03441b5860e03e403481b50a8207fc11789350f1e3012117c78f183d07feb11878f045d06d618380f90b8e06d42c584f70512223c437887b12563014600872f0d860aac21983e517fd06d607c830700d206d461d89971802306c495818110e221ac42790e921d60f5c5038ac7223e10a45ef41b5860e03e42e3806903fe307c5fc872f036a10b4219862d183107fe2e386b11166480c13a81ff125606d44388433109e2b1488f8bdc845f30145f18acb125649ec88f41ff95762ffc4748bd281f30c1c0db82cb17d2170427b858b0eb208bc5f8854116461c5c0ff806917ca03e44958111173e21ac44d91d90cf64fec4aa816b07d22d7a165c307036e08bc0ff806907de2e7c07ccb230eb62fc42a085dd0eba2f942ac859d02220b2c6a4860d01f108be0ff81b716460c1c034830b17d217042c5875920ba2f94391892b022221ac44d91d90cf64fec4b5816b173e0fa45af8737045d0c2e90b8aef16460fbc3c2885d173e2f941eb85831ec613bc40841ff836e0c1c2ee934d060e06dc1858be90b16177470a8bf5164601a482e8be5064207fc391892b02220b6c5cf886b11362d7c8ec94bd27f6026e0b5809a861706dc18385dd269a06dc591830706160c865fa872f0eae38545f281b5064210b4308862d17dd0c2e16d82dd16be1ebc5cf43078156042c8a38068860305d4987920f2c8106ce4c1918080d344dc0d98b33036e01a40d9878d16690aee2c58b948513162c45541b3836e01a42ee87e7036e01a470a81b305121e346088cbf1c6606d460142ab88f222ac6d988910bf24e22144c1b3036e01a470a8bf5182630dc13a8433036a30120d9c1b700d23854316842d0b3606cc3c68c1118061cbc0dac92b25aa44b20d9c1b700d21b240d98c13187a255c0da89bc836f44e40db422f85b60c820e6c3bd04d602643568e56836f073411781b718261e3c60741b7845e07342ee87e70d621b34155878f0e5e17245988997158e0a2460d858b036e2f7c600892b10d64764463896b02d62eb427489de836f13dc2c583c3243602646998891112a17fc3fe87dd0dce06dc163955d050e19f4180830b08ad0a262ee84890ab23c8414442ab845e07342ee87e70d621b345658c3b166a1ca42a082ab183e0aec5f1847f180a25645d8836113bd0aee2e084f70b161c5c2a087290786486c04c8d331122223c44a85ff0ffa22743ee86e70dc206dc1638647050e0c1c3a242ab966a2b2c1e189a700ae08bc0e685dd0fce1ac43ae86cd0912480c34f82ab17c615641e68e06853b2f4c04c8aba85131d8472a869f05560f34857822da65a3e4458e41cd845e08b40e686cd0f1a455cab691b3058e191c14483cd228e30bc5d78b33076e2b22144d56d0cd61acc45986cd22ae24c423f836105ad0736117822d039a1774543822f045a0734144829d1cb61e347578baf15922254b1f82dd07250a7672d83d50f1a17742cf85bb183a2f847578ac901321ea4766807907ae4ea2146ce65163a0f0459941cd8d9a1d8424481cd051a0a743c68c10853b12240e687610d9a0a74146c6b1228e41fc14642ab8302281214ec4891b361774b2e818126ae17241e88e411d9e0a743c68be0853b02643c68ac885131e34599422d8512015c1178b3518262b2c60f86cd045a1ac48a383cd053a2f8c23f937d13bd0a7690d88910dc2077c323865f12fe30c2116c4f70b161d645658b3507aa30f496388df11b221bc8ec84d127f618740b58175045a15745d8428989121d8402b822f134e304c14486b10d9a451c146c69f079a0e84502428995962cd461e85a3258e06d60da88de84e722246938187026e3d72126d07d000e41aa0e6c04500960aea0dac86f125630120d9c2731879042e174810b2c6d06961558bd6821708bc1748157012e5b6412683c9076a160c2d9876b039a05aca7f94190512107424594bd034a0a342128891111e22543568099109e1ff443787dd093e12840d989f5036a138c207814b03c21f8c14e879323ba270417e802907f60b1c9e7955d050e504c134826d1246042c3cf429d8d5a026425086c3053a200c08883f315ba2c9ca71891b165d0a76361875709690a260b596d907921d5c1c388b305122f4c5e88b2117aa2f5c5ee881909e21b0c39181110e5e26aca5e86110866225c448888f1136231442d920b10f614fc17084871216149a144c73902fa05acb6c83c9076a1d941c3843b297a) (q (ReplayFast.packedGroup 6 0x181c1728e1b00d20c040d1827303020c4c8e685dd0b7a124c8ab86b30f5a196c0b9942f0952035c72d84251f7214fc80e908908b63442172d41904e701a40d18313239a0ac4180868109c6158c65981cf008e2c7c2ef85bd0df60c2425483b11cb611041b0853f0565068e03483011b62068c13981c5038e01a489b813d0562403c09c828d06020b940b5958920a649343388dd7078509ce0349137034604f480781a70ac632cc0e983f90d9e4ae430f85bc834701a489b828d0a26068c0e896ab03aa50646598463048629b441a873f0efa3374158834f04e60d4c8c7840123d64f443fb41a38602181c0348301051a0d0c0b594191c36072425a83d7226e0fec121802d0346092c1f484f9249a575c1e19115231e548c2a785d5033a1ba40748ec7216a51aca09845b060a10bc8b543c38562131c7378f1f07b21ef41e143fb87d24934b3c43e98c12152c37481c9061244dc2de8d3911124ae436786c90c760fe422490588687073c659856305be1822180c0690eb61c5c3ad874d068606cc18085d9069216e48e68d1f1cb6221426890b086030a341a1830b293206cc034812f060204cc0dc81bf03823174819820e86031d6c02a8069226e0a341a1830b293204bc39c85130e9a347c44280df0dd219541f481bd20a623fc11b8cf523120c021f4d0330e4e134477e434380d21d6c38b879900d204bc1a191cd030216e41fd8e4f110a455c9ab43438f3201a43ad812f051a1eac09e81390c6e071c3c283e90f660d0a1f4c1c5038e16e42df95210d66355426e8dd72052428478685eb07d2426a3d5c28d00d21d6c09787390a261eac0ea8cb308c7068c12188350496118a3d5c069025e1eac72784cf226e0fec3d9c2fd22cd0fee1a483fa8f570a343cc83d702d6160c63e8bfb174e309c4608ac08f3301a4097903307aa069a3cac41d056217142e584cb21e20e4a3afd31b22ae2374373475ba26e1f9a3a2c27102491b6636c8e371f660cd483344e989d21d0e16189c90ea10fce1f9877d203d06767c18ec9033a40b2391d033034d1c8681987a089c74e7c0904007800e41220fbc6b10eba1b2427181f68dab1b5484b471b8a9a1d3238bc0170e991c4644484488e0338d42fc85ff0fc11bf682d908105063b52309c61304611bee345888086131b3467886e6800f0994328830903223a0473180071d6905ce37386e90d9205ca309c61304711bd60c58ee88de7563c29887050e1217f2378cea50a611bbe65981ce8dd72f645958ac10fd6308236dc7c705611b6671b833306623eaa119c63d04650fee26883fa841f15c47628691041e099236bc37f1a5a19742b846d59e5242147df800720ed047e090811f00d65232368ce2f150a3ec2363cf731d7a06ac84646918d225b5235bcf9f03523bb2348d08d20fa3c4c766821b8496086a340c069025e069a33ec5310e1a27f22c9c5931fd1083e125820f1d1e3cfa33dd29d2431083e0cc820f1cc519d630b86c90bf919c61fc866f9bae421a32ec4cb0562171420ecc25083a2caa32dc37f14da14fc12144878e4a1cc45b64243848654fc2434653a0463f9c0c48f788ca33cc47b38eef000e3dba327cf2f1eca0cf47ba43f387e63df2243c48720391916263853f114918fe56d853f125118e616d853f2091188e6eb8ec488af421c22b90788c4322d42da869082ab05540a68f848adf05342b7461fa74e59e230ec04b08022c3230dceb51ece0674809460d8ec6582a2fec3132b05174e76e819d1f2515be0a38f3088c7090c70d856f08c5171e6eb90991412504a2d3ca751f0514962928d9885f713f417d8106875b4f241d683af087e2a422d2c02b13ee4ee220ac535009627e2109c53109fa1c34a59841513f20e8410981f885373b3414d8ff28b3f42347bd81931fd1166e01184488b273e8c77d8fdf000e3f6a2c8cadf2cde2bf22bbcd2d0a7e15c6a9385710332065473845719d1a06ac79e41a1834214fe29f84ca8adf0ccc446437d827a04cc1be455d9d22387c7538ca4876f309409a89d113aa0eda2a4cfc9032a3d4a29ec53d1cf114fe1c985d1056114f625f84c51e450d3e09e834e8a4f1d0caf145258a4a39b40c58f388a4b06740c48e888a2f3f947bb902089eb145c6c784f48a4333a46c4819d1a7d118e2318fa68a3f2e7c5f8933d16bd13d6811814d02a23d5a279cb6718523054a768bea89d3154c2a8807689c7185c36a412b82563bda268ca931f8512d601f803d1ded129e8148fed03123dfa250d42f2aed127e09e93312309126e7f88ecb03223e12245d4431b0d10968458fb520f61094788448790463d3a231cf31033a3a02184cfa11df2001c7eb430386123d841818f7488af3c347d9800720cd114e7f78f8303223b22220ccf303e21ada21dc4790a41107e20f8aca885f0c143e4819d05063d7a214cdc713fd10960039068883b0d745b341118222131a126cf13049a3eda1fdca6f21610fce813819d1d8507de30b94b326ba210c5a1863f03ed0fa62628bea87872f7c1ae8b5c876f11843d9439390ee2fc21b0cfe11ee6062480e412f8242047c16f812e86870f440c380851c9d0c863af8794861701bc9ce4307a11a3f840ca8f72860316e41a48fb720d6226484642db9fea3e240c88ece8597039494e84a6853706447c3428982be45d4373428780da22f213ac15901fd) (ReplayFast.packedGroup 6 0x1d7a0ffd6d904f1068e92194fe833b0e6c1e640cf9196131403d80cf2215065638b876e8257132c20e85c30725032e9a680cb056104463a6801719d61dc203fc07f269903e6088878f01f1044659883b91759032e90f80cb184903e63b38bb080ff01fc86780f9183e2c0459a81ff176103e63c78bad07ba2bf2065c6c3090e1e3c0658b6d1bce2bf2065c8eb236e1e3c60d8819180101fe9a6807f184a2e9c57b8c292196305203fc07f0f1e2cc460d8bad0b1610ea03fcc1f16022cd45d880f9119900b637486e708d61b24224400780d2001c0168047019601fc2a682c30ea2098423580db99ae36c203fc3d500fe00b406d81c1199a06fc0dc800701ce01a48e6900f027a0eb472d83af253a18e206dc3d500d201fc8e6802d201e04f400380db038e52dc0ce40db80d201fc8e6802d008e1764807813d000e1a042b1858301ca4a742de83af28020f5c72d812b06c101fe0658069005a04cc023800701b6039c03f854d26ce13a203fc069005a036c0e0878503720a341e8900f027a01fc16d81a11d8901fe034802d01b607043c281bf0372001c073828d07a2032c807813d008e144c310807f04ca055415884cb13f61df42cb90b080ff17740888fe1211e422c8438f0b019e01fc262887282230ac42ef81110b7a3e246f5853e81b7032c0348db1226e01a4003802d0272403c06583d1027a036c0e38195033b29b40d08834832b0394ac4924d26ad036e0348007005a403c1e8828d027a011c6e483610ac6069c15880e50c42177c08885bd1a7e3e2435982cb0a7e1b748eb40cb87aa001c034802d026645d48078047019617641078722819700b48078069026604f402380070eb61c8c0e38785296e035c16982d509d100b61ea80cb005a01a4003819d049a036c87f84e50d9a24e48f391d71cb6133c15a8cf103760a6a06dc1a3005a079400380e700d209342a587d7033a032c38d9137032a06f41a982430302036c72d902f0d8d090e0d1802d03ca001c0738069049a152c3eb8195037a0d4c0dd9137051a1b64121908f2116421c785877d098a2df2121c28d034600b40f2800701ce01a4126854b0fae06540de83530376032c38d913705620e4c139804b172614a412c824284e7177c08885a71f1106560d18069033a032c38d913721ee065418980db04cb167c183819b035a3cf20cac069033a43dc06581a3005a079400380e7049a152c3eb871b226e0a3418380db06a21c34a91853712723e042738449004651fc0ca82b5053509360ce860303450676003802d01ce068c0f280690c0214d4025819d0872335c29482612ada475c67881bb209e16f2121c2b11bae28242ef419d80d2068c0168601033a4d042de419d80d2068c01686010a6a001c0ce846b298a479a0cec6010a6a012c07381e519ae1f5c13084e71c11032ea0f802d87aa068c303802d0196060403483130346001c271871b226e16f40ce82730cb5067606594b7000d04ae15884870071032e03481a309c61bbc1ea8562805b068c30380070346093414683d100d2138c70d871b0bba44dc132924d2b6e090c304854b0a9e00b452f80352bae035c21f81c9069d00b60ce802d14da01a427c91370a260ab4197918f2a463eb42948ec70ff6116c0e480cb02560904127861b19ba3f04119412b896a47c468287d1098a04aa156c0d707260b4c16a84bf098a2e4c69b8f0e84cb001c2de86b304ca09ce9eb847f1bd655b433191d284cb0f441468069000e068c271824d0c12152ca5b8521111234e438d91370cb60d3c1328675089109960e490590cea0ab2126c3d10685068e03480070eb604bc38b874d2776154c0d1420f8b7228020d1c723140216e42df84f902fe5b742ba86b30a6e22cc89a81951b36318cab641958d66441425940d787f2375c41a400780d20c0406b81e503ce001c2a687430cd61d42003c3d5000d036e15884cb0a7e131c95b85de80730ac426583930072131a003c30101ae079c0348007027a403c0dc81bf03821e1472d80db041e19ec0aa824d0db505567bf8fed032a427a06dc0d7000e06e472d900f060201a428981a30c024124132815501b5068e06b8007038206e418081e70346093694e83ae834701a418080d703ce001c02381b90c4207043c281bf201e04f41468601061219ec99084a90c8a19ba003c0d7060201a40d18e5b049a0c4c1399639000e06f440a81bb0d8e1a44265859718722ccc1ae8b6e800f0c0406b8e5b00d209cc0f381e50c061ba437d854b1a3a0ebc16f81c3000d09ce3008273037a05f41d5841484e714d4025867c849b068c72d830101ae079c0f28069049a06f440a81bb04e61a4417e86030dd2459c2a58013056a198c4bc4273a26e079c0f286010a6a127c374905308d634746eb8456849b068c72d80d700d20c04289941f209209942b780db21ee1e0c14d40db849600b42ee86010936114c3a0846101b62654a5141a38602035c0f381e500d232cca0f81a3198601a487b830101ae079c0f28e5b060e180c37483090a9634742128fb9049a19442c78195098a3be20d1ccb30c0214d43748309139211ac8a586590b3506863be82b081fb01a487b81a11a8d035e1ea8069060236c403481a306264734180827302fa05e40c082e501ae011c0e381c5075603f44fb86070b7a455c304865b27b612a43ed40d78602))) (q (ReplayFast.packedGroup 6 0x563c097d0170dd1033e2dc83491f6e42a476690b12afa033c789410d80d2001c07c803902ca038c9b4854d025604f4086412b8a6a012c646890081fb06e429840f98072001c0b280cba3ee519c374408597ea2c0460f8c050e8a2ec201cc069000e00e4042854d0195021601c808500d203e40039259007103e600b9146810b001c01c806901f2153409780170e8e1c8c07e8e4f010a44d437440fd80d200e407c8551000e15340b485b90ec213e4b6e85b501fa097c68d925706fa0d1207ec0f90072001c3a386e881f3001c01c80cba02e1cac37440398c1201a400380fd04be0df429a804b00720384065875d01f232343a4853113d21b7c38484f909f61dbc269812b1c9a5a1c109412ba6560742065c069000e03f412f837d019604bc39086f107aa393a01cc069000e03f412f837d01962014869812b0a6213e401c8dcb079904ae00380fd04be01a41be817106fe58343f340fd8c1201a4003812b019604bc07e819d0e92098c1be85350a6213ec269896c833b1c840e481c50f0a1bc42f7878719b634aa07ec069025604bc065800701fa068c3a4826306fa14c40ea84f9033a00e20d1c12b00d205c409e8069025605c409980071aa21ba20b8c0fd00d204bc06586f103aa208472740fd81fa001a095c60901f3001c1bf960d0255032e003806901f202140658287209904366a892570dd1032e09e83132b1e032a07cc00700d203e41bf8cb301fb2014131874881f304f437740cb9a72105201ccceb1c9d003657f8b010f1a2bda003c069000e003418982e6801b01a4003800d00721c6c03fd6070d62475c9cf84e504c201fc0f38939139214d40df84da80ff581c35891d704c213949cf91390c12152c69b88d30a52406c296844507f219b46e5913c8073001c00681ff000e58dc00386b1019601fc0de80fd00d200340f281b901f249dc3c2812103ce1c6c2c186010a6a012ca3e8337080e47740d182b1007205c4761909521263df4283829c81fb0b9c00340f98196330c03fc00701f201a48e6800d0196079409081e70e361ac407e85770c0206d400680cb00d2001c0f281210e3603e48e685770c0216cc2c181e7056200e403f877d021a070429a804b28fa05c40d1d0b524c105c60b885d1034901fe7618feb03223df201cc07f0a7e068c01c41b5aa0e1b3c8b286e10dce0b4c4e441a38562164420f83df06722db404c87411dd503f693b932081f301a400680cb03ca048438d80f9226e03f2086cf751d7e06447f140fd8562147c4d885d1079a08b416d40f9a26e01a400680cb03ca048438d80f90c020ac428f8f1f1362174495b84c7080503e600380cb001a180c2d99320819744dc00680690196153c2a5800701f2506438d86b10346196c086839b2a3e03f4088c6cf0a521b9a07ec00d0c0e160c07c8069000e0034a0c871b0346196c086839b24861774158807f0eae0fcc1c9853f0b2200e436183df083e0ce44a180fc821b01a4003800d01f2506438d81a3079a196a07ec93f021a2c6a07cc069000e003438d80cb0a960b7c07e863f0b661ac4b1d80a5014e54e43648023004201b446b8423041618ba065c609001901fe24382b0801b001c034811100d20034003875d0d6201fc36680f9019657fc24f81c30eda37ac2db40f9827a13e48788489231e548c0bd817f087e16d42d282f50d3e07cc91e40cb80d2003409e807f000e583435884cf0d9a04bc189875d16aa032c95d93ef2b0624a42f38e34819704f4379870080ff01fcaff8069001a58341898b55079a03e463e407f80d2001c358800d2c1a0c4c24f958f07e21dbc1da84d100fd003600681b50376032c0348deb000e1ac43b7876d0b6e13e49d283cc836b01a40038111019644e400680070eba06d49e6824d25522d54158921f132e0f340c083a1066e306ca5785c51f3506d606591390255032e00380690196044635881948197001c358876d022257fc0348111001a06e49a08069001a04440de8785000e06e429a830b0d621dbc0dd81b30b6e06d41d08337019647744be86cf058a53047c041b583ee1c42088c00d000e1d7403481b5022206543a684f9240606040bd86b5002e0844a7f822d18fa1baa0dad137000e003409593cd0a722d54954934d056206d42e5921f24064d5c5ef84e1192506d65aa934d0562487c0da8b30825733145aa400d800e01a4006812b227243c408886b10d9a133c144824d0dae09cc10783cc84e704cc0df91750611083e107810f07d64482107d0f122ae16da095c069049a1c5c00695ff00d2001c358800d041e09343b683cd025604cc0e09175199a1bec17e83b312de459488284b30b6d04ae0348007001a09341e686b1061614d4704853108861c34a83812a81971344065420f83660c2ca4c936318ba04cc29a86b10ede038c1e6947f205e0fac011812b821e00b2006c00700d2003489c90f10222133c0978adb0cba24a2006c00700d2083c807800d0f422b6c2b189290ed60654095400d841e001c3ae8069001a14ac12680170d620f3465981d3072e1c3c34682659ba2044a126d147000d0036107900f000e01a428984f51966187c6628111083a194c35885171dfe11840068887109213ac24984de8487331480c420f800e01a4107812f15b6158c494871702571e54adf812a841f073c0e8946d1e86128498d910f0d72) (q (ReplayFast.packedGroup 6 0x594c00280d900d245d206cd653000a1a343c0800b0459020e00596a080a71e3c5254005800a002c346868504c900162ee868d0e121a1400285b30c121dbc3c0806900a60484a1f83cb0a6202b417240538d0a1dbc990868d0f021774001840f0e12185c30c8053190a06e41cf81bb0ace14c4056820514b2113c1608cee80d3002c039811280a7177402982e526421a5c3858c85037e0ecc4f6813902ad014e99087090e161c0c29889f105ca594c86d80690396002c3858dfd06524cac089835511f900160028dc720fe16f2002c697000a1c2c041805307621824346878100ae39040e08e130efa37e2041c6090d1a1e042ee85830e1214c408388fb27ce16b4041816d040a0362083c7090a621a343c085dd0b061a5434286170c3216040b680d909aa521437040058c121a5c067800500a6070478340cf81c614ca002c005296e594a002c7090a621a343c08057019e1774001870b0c2e18640838129040a113c0598119000a34946818d0102da03b428381148233002c3028c8081d70f045d640d98016185c5238a4f1492294439d8a42818f1e2c52940118f162942005c0d90016004434686850afe1b9a005c0c703d6012c023800b01662442063d44d018e0044346868512721b9a063c74d0022594c07381651c4d004606383050e1603ac193829d002103ae008805d00360474b299347060a0044063800b04390046b2983050e96068c23880c70d0a1dbc0058189128e4d1c00880eb02c6158408c40eb8006103c6af8d3b023e0be42fb8d31092a365a008d653060a031c342800b0006103c34a934701d64f2c00881e281d703ac0c4d653060a1d2c0d18471018e1a143b7800b0d1a1c2c30b86190bba15342ab92330636436c2b083251cb606220a2c003081e357a08fc0030c2a2cfc5a48b3881d71a1406394b481b3002c001840f1abe0b92063c1a3002e047c0b1811b003e031c89a8003081e1a543428306802f153400b40c7823e068c16f83230a2a03ac0b1943f028a031ca32800b0c2e1864919940701b23cac2ad40d98c2e1864919800300661a3434a87090bba1e047a8858101b226dc6d1411f860a1d2cb44811f2ca6000c20786950d0a52dc183c4b3060d047e0d18337002e594c13083050e160ca42388697079a0ecc995811f0e06156c76d815d1cd1047e130811f0f260b5a19bd65304c2068c2388003081e155c4e5830780160b92182c1a30e8e513211fc241047e376217ace5f0be23962172c0030c2a50520d1d3f30c12002c52541898006103cb758e0319ce344c04e8dfe82331a5c385811903120ec472041898006103c34a868509661854b758daf14c228941008a18823f1a3434280e50dcd03ae1838dab048a36b2067c00308b611747214051924e2922005c68500a2002c06793bb1af9033ea26805100161d1c23880cf02c6156c028800b0e121c2c3428195002e0b6c948851b0311033e028874700161a343858685019e0ca486d86e680a31d34075874d00a2552c08f82e500a21d3418f8006823f014408f829d27cd047e3a681a300a21c24005811f0a35068e028800b0d0a3fec28a8e8b0ee60d247354189869239ac745411f8d0a047c18f876e80a31d3402880eb81d601bc02d8c7b0e9103ae005936880a303ac0c481a300a106260c4800b0006103c34a86150d0a4fcc25985b70dda41fa0c4c0eb00161c2402993f30a62025a075c00b105e4fcc6598749040a03ac96b800517d503ae6838d0903123402005c68d0d0a1774075854d00161804182400b8e161c2400580eb28ca4a442a682f50d1a0d0c3c08f510792015a075c00b0c121d3419c83370d0a03aa19cc74d0e921c240f583390a5d0d0e6d18d7b031633f2183cdab1bb1002e17a8003081e1a5438486850c2e18641838579096e01441a1854d24661db415a82cb037633dc6a58e5d1c8e38f40dc8d2901aa002a1a1c603060f0bd434683430a9a18043c08f5100ae123c18385af07910c1e1a1868d0f02153418343438e12177434286090e921d3413181650686001c0f392cb139214bc0ab43438006103c17a86950d0a12cc3a687490b7a0cdc0f5900d0673499c63d43378d1a1e04183c5dd02d9002e22d800b1ad10c163c0876d02d90bd617a868d0f0215342ee830124ee05b2180c68d0d0a58ea17ac5dd0d1a1c243c087490e9a098c30480e302ca0bd44e4852f02d90bd693b80a685cb510c2458ce1032e35b216dd4652a961d32165c6950e12160415a8d7719ee06446a542c3877a0e2a156d40f18490a7600d805d02350a3607282cb014d09ce6a68da1033e383a11ac077087a08d2126c06100be5b1a116c68d0d0a1b84a6793f316a905160a28d83028e354a0a2c14502a2356210fc6cf24a9084e9c18ed904610846012811a841f0f4c78382ed2a0e3c0a0ffc07505ad07de5f8816f173d045e98f811683e71b749ee41c583163ada0dad69d1db209fa0d8c68b03e6184a0d2cee90362400a0d1c003081e357ca7f405199fe01420cec6f520850666374936d0dcd05c67478e7303323cfa086c6c90cd903e630b876109124c7201cd15f0891001e03480070072059407c810d019f01a40038039043e0c4c1e6914700d203e4003803902ca033c086c54d03ce04ac09e8d510979033e0868069000e00e41ab851326d2087cb7680df027a0c4c14683d1019e) (ReplayFast.packedGroup 6 0x1d942a68139226e160c374864726120154b2b876507a639041b4818902c2290451c8a4d143a0efc52a41198df61ba43678a6307e20af495c94fe822b1b347114035806a18242ab85550a9a1d9408a818519aa0464a5641858c12155c2aa81150a5200d42a68765030a270c3fd94511bb657420c2c6090a9a155c2aa81150a5200d489b80550eca160c1eb8139143a04642de89b7030a479c35d8194808310cc0204195942e2954521822d149106160c283a5074e05e412691ad03e5046602a81811a3604620c2cead023303fc0e74115806a18242ab87650dd20bf463181151b361ba42a6864726120bf489b85391c9606542d68b8f271e15cc0c28119081a0eac50641158c12155c3748c6305fa366c30486e90c8e44dc2a685390eca04540cac13902e729245228a47149e295452184f112b5045630480550dd215343239309006a44dc3b285830b5a05cc58f83b502720eb408a4173874a15cc126412983b607d401480250a06093201ac609226e155c2aa854d0eca04a466a94ad2bae0f4c72093d7091200d49a1844b0a1e009c014964b28aa08e409c8d9b18c601dc3748e1d04be1b6452081eb146104a630491370aae15542a680550eca04a43598111028a05cc89b83f90a9a01540f84173a26e0fe40ca41458d660154374930902e619ac3a380ff055a0fe41e98e411de6262c36c8dd714122c6a094c6090a9a44dc2ab855500aa05140948529032a07c63a5815b0ff5065675680ff03a904a630485550aae44dc0a287650b7a153472580550dd24c24335874718c64e3c07f82ad0272348409496ab059215ccad383011b6e0f4c17781f1032a171a0a2c05507f21b3c29486e90df6318c0a295a687a309441a843c9983e13045f143c38d5e42d437043c194b62e921dfd39311c10eee4fb82ca826b291409a8a3883c7078c52843b9948a0d34526430d861a2e721dbc38325550c361868bde826b04d452843b39446285c3e18a4c875f290c52388ad149d0eb653b85d907ae0ed40b083ad148d05865358a5702c229c21d6d0eb11de23ac90587a3276226f454c439f8e9a0c54182428d8ba640e2000c001051907ce00081f2872700042fe438f800218321c5c0011a1509d6000827482b700040ad437f800212921b4c0011a9d0d860008b5086bb00049fe435580024e121a7c0011f950d160008c7681ff000407f4343800239821a0c0012b050ce60009634866f00044d1431b800258c218bc00111450c1e00096be860b0004acb43018002210a17cc00116890bd600094b285d300048aa42e5800252ba165c001253d0b26000935c8583000418b42ad80025182080c00102010a9e00092fe81430004050428b800245f2132c0010d3d0936000870e849310cc527423f993a28ba116c6ab059107de0fb8b5e827704ec20a421d8d161a4c370403b82ea00ea102c0990ea5080e0118029091a274a0f5ca33143e0a0450941e394724cf4517401194a6004452a41cb8d561aa450c41b18d8a378a0d1ca1d022639120cac3bf142a0eec5084189937a1da438e8a2882a730e45b7933d175d0516000931b051a02943748f8b057d04e62ee82e8826b05bc5174129a636117c0e94121a1361314786411f8002532208ec7250e5e2a2207cc4892692136467884ff0d2603e208cc0010ae631da08aca9b14d20584541411387ba28e207cc0f915c5041e38d871681eb16141c740d9854e06c2059c71b032902c62f08974810704f4b0f4033828e00ca03ec551191901a62d0849c80af1cdc33c40418b9a36ca019c24106d1002e2c589ac800b1c7c31240038e660d02000c0050006000423e4003a89a000400180690106347a001c0050006103c6af800500d2000c0198e5f001639fc02b8cf6801700141808cf71ca2000c6a585071cbe002c39e8a7e806700140008069010600cc69e8d4a806700141808cf7000600cc0028e510006141c1808cf700d2002c3848c4b14b2150c0c880fd1aed00060008005028900060028041000a000434a870909310006000944c80af00cc002806929be35dca0f800b0006103c30a80b1032e383428a8323281a327c6344033892e391a000c0050006103c0198d5f000100ce0058471022500062ee8069000a000c728845d060233dc723849701aa13ac431886110821ee4019800128f6352c03e94df1aed00ce002830119ee000c728845d00d200cc02b9375283e537c07a8d771ad2065ca638e0d0a2a0c8c6f882471b71015e0028cf71ca258dc0018d4b0596141c0a781a9000a002c30b86152c6e17746278c4d18a2314c38986a30ed2238490580b3085a59cc02b40b3800a394403480031c7a0ff420d81b90405015e89b805680d30364059806881b30014059847d01b202cc00586170c2a001495d81071cbe0be4156410780165a9a058c0b10016299206cc0050166002c30b861501b217d415640d981b20014059800b11aa369c17a863281b30014001840f1abe001405985f5020e036454b41078166002c00285f520a2185c30a86191b3e3944723824902a6041ca42846b23d6144c9f4945b1ba608fc1db4107800a000c30a80b30016309409a8ca30826367c72881531c7a0a2c72e40d9800a0102059c607000b0014030800b022501a6005824d0096012402387090c2a185ca918509016627bc4f189e713d619242fd8464800b))))) (q (q (q (ReplayFast.packedGroup 6 0x8b21ddc01307750f0e00983c28223004c0884035802600d2101c0130405118e0098a2a88bf004c5674235802608d222ec0131151116e00985d888af004c66b4455802642d2229c0131c4d113e00986a48897004c294444980263f32221c0132a3111060098ef4859f004c167443d80261fb221dc013120110d60098938885f004c63144258026253220fc01316b5023e009808e85f3004c17c441d802611ea20dc013163d104e009952c876f004c569429d802627ca133c013141d06ce0098a0a8147004c8f94077802627f2030c01313ed017e00989e880bb004c4f2405b80262782025c0131191011e00989dc808b004c4e7402b802600aa00dc0770027242400985dd226e012c3b2826700b205b2009c05d00b607a40094019862e0c9a009c04b0eca107c209805b00ba017c20d890900c20a74009801900961d9402280470036372c05185bd03650a7614e85dd226e012c3b289092dba05b214ec41f083a5b7404b401b8092177420d913700961d94484805d00b60114023805f00c2001c0b6924d00360a740098dcb076d006e484800700360064189831b030d107e89b89a6883b1e34025441b808a42da133d13704ce012a0d9c29d1c9d012e4cf804b2c6e16bc0d985af2dba3b6c20accc5012d012eb1b805b00ba017c20a80610026011402381cf1212017402d804b008e0af40f4441592124ecc0034413933e1e344c04267934e1e2c4cb422784ce089a203c5c322f5101639a8882874b14f4b6f42578f6e2f8a0a5c14b180903ae07586d32b6a4be423891c104ae0e94b1e815d278601da1d2d2f9074a1954a6643a58a561b4cb3d8de909aa4b6c344878124121f9a075d2f908e2470412b854f11a5009e52880eb1871007600e8023004e00a413f83a4880734d40e843fb804a25c21f9ca0f049905162e0814487d748d475143e99402069a1f0ca4b07bf29541ecc78f14a10efe00b839e874b1d7435882f88077165401d4377a28e1ac432f8e490c521d2c00b83770ab50e569548017226108f628c85e304790da600b88a68087093c021436782ae05b41b1800686b30b24ac442d984c6272210acbf517ca1be45f441db800e288a005c175001601e437b86ff0f521f6433f86770f39068e1ed873100f21ea43ec867f0cee20dc1ca414582ea162c9fc41298d5e211c02480551c9a076c6df928681b7001c52a4059897a0164334866b01b501662a6821480930d643358669009215346d8821519ad012689b805900920d64334866b0cbe1f0493b805502720da429c85571c320c1c1b38cd70ac24a6495c81290d9e068c50e953705b224bc0a282cb07aa10d43c18ae886d30d9c66b860886cf006402d914a860f1acc366830722ad01661ac86690cd60d9c3048cd706b2197c4bc92770b5a0d9c89b85dd003a5b6c10a948702da085414e804b008a26dc487805912190d9e1ac865f12f219a43e086b324ee14e42a685570c0244dc58281390346242408841a38b5a49dc71d804906b2197c32387c1143a0b6401a81a31222245c486891d0dfe256a16cca3515422a2c53988ad153901261ac86690cd6197c93b804905b2335c6d8813912f200d452942d98096011c93b94bb06cd01261b48609074a5b6c024801d008e0d6432f86470f8249dc2a694832a5e0d44b4d82d905e62f1409c81a39232244448b8915121e243438c81a2874b0da4303927706d218242a680350272294a1b4c3590cd219ac1b48cd680b301646c285071e4d0da600c947e86b30da43748f8106b20cec35984af0dc21b3c1c8862b07490eb60b29256874b5314213802328fd0e4607293a086d31ba47c083590676182c2ab855506d2017ca8443698dd20d6430585551f020cec35984af01ca279412c862b084e008c89a4367827224221acc3590c021534b5192770bba0d9c01a816d12110d9e2a696a324ee17740b68a5286b31ba435986e10d9e18249b59226857b001c2ee86010a6a055c055931502d90a7e0558172845b11c403b82632d15045e08b88ca842b011c71641f58796001a0f8c1d3039e04f41fc417382e605b20f5c3cb2a51076e1c487771c921014ab441cb85d64bb44bb88e7190d068e308873316964ec20cac26704d60f820c4c14726e60d9a0c2d26f1c8102b600380ad05d648f20b9c007161202b20b0c6fb057d052e3c58c00823337f416b409da7a6136c3699232806b00d432a81190d92479c04e876502e5046601a83cf0c5a1954304854d0aaa155c45986e912a614a4b43823119e241b204ec035079e0854364865523ce46cc31680550eca160c30485bd0a9a15542ab878111661ba435082c70a525a1c72095d728de454c01482031ac205ac09c8d930312199c47088d9143a1b148c1912702260e4414f8267142900d602a87650bba18242a685550aae44dc01a8139023214a468d81151c96058424985ad136e0ab40a5930707ce44d404e835904a24d8204ec76507aa10d478a8ecf21560274853414b87a6390478a90ab2062429c7c484550986052c4344161806a1d940b986090aaa00d408c85570a9a1d9409c91370a5201543b2858307a60da40b08389108e4354ab4416183961d940d1866682331d94304854d027200d489b85570a721ba417e864718c6366c0b0811902e72a3c2de41618b5a05ca08cc6090aaa155c01a86e90cd6046417e8c631b36) (ReplayFast.packedGroup 6 0xe220a1c059073d04ce2518c1c81f343c407c412d831a129a095c0091ccd049e19c8e30809f0bac027400b8b8a002a08bc5c5034503c62a9807302663822077c5c30555015e2e1805681ab262c32f874a81a7127c84e40d18d6612ba064c64f01923da419a8f3281930ccc1988f2c80631b4401840afa53a0dfa04ac4350c0500fe1818a08805f05c414d40099966025401780091af200fc7e780070aba0c7c7f4815106463f4c1238e9501a20bfc0f087e323de0db4a1283170c1102560179007007e3f3c2f48ffe807f00240178d79020100be01780af033a0254004943f0c9a00fc11e8e86815f002401789d7062d0256303802f838600ba03dc7050a6100c683886d11f760cd4848402f800e00bc0048ed5031640d4a1f8fbb01e2065c84f8323063e4244018832f066a41c4004943f1f76051c0af90c5012a049c03d8211055d01ee82d82471daa420437e807a812b144c14f85e7217d01ee06982d10fa500c601780091daa50fc7dd8197213e0c7c84881470646416c12382ff01e20d944da402f806200242ae802f0a2a063a017c031001200bc807803f01e215741ab8333028e40043e9882b00f602541b58241126607146e2409580620024017809480f700c4004802f201e00fc07890010fa620ac0a3833300f6091c1b580958e820b7c0ce402f8062157400482ff06460c7c0c7807b048e00bca1f803e80f740440c58eb2807f3a0c0c58fa88063002406f815f000e06fc0f485dd00621e1401f877d009a0ac41899169063e047c3b882171c1d01362a6812a807f0bfc7768fbf032e42c4191831f20be425c123802e80671d84080402f81e20ccc0a383652001002600487a101be06fc017832f006603c40e1898d06660cf42b8816526d217740188513007a2734228854b11fa069439c8148807b3adc0c88f6c8063001c01892c302ad00ce79a81911d0500c6003815702e652ac115820e805f1e8401781c3131900be00487a101be00c401981e90bba06fc14f8d2d1e6a144c3be80f1005e04b2019c7a102b205940b38f350ae206940788032806300243d080ef032200c40ac816502ce3a0c2b881a500671d042508188806300240c887a101be07a42ee81bf053e34b474185130efa50e4017c7d30faa20f441f85d702ea0f8a004c7a101be3a546bc8f45001200c401985dd0386001c0df898d1a5a3e8c01f8143005e50e40d287d10faa20fc14f8e9b0efa144c2a580d50bb6006c25d84bf04763b84a4a838b1a460bbc1788fad220a121453e403380623e543d040319e8a3a543d0815902ce3e8c0d2802f829e042404a87a101be00240c88007287234b417f87d30a3220ac08b802f02ca07942b895fb22b200cc7ef96871fb500be084809505fe0024a1c87cd0f8a4d5469187d310561f4401f814f03520a6c3d08191005e07a42ee803d0ae20c741678fd3201200c406a8ffe807b45647ef80a32012093c02685268013042404a87a103220cbc00480df00f6263401e81a5015e3e8c0768333067a15c47ed816526d227342ee845111fa34b439c8c8e815f042404a8009037e1e8201ec7a1007a06fc7d1403d80f6263401e83330ae101ee0e187a0807b1e8406f816726d2070c2ee898d053e0cf42a589cd1fb5002608480950f420644733800903823e8c0a681430322042404a807b065e399c064803d0f7e1f3c4658513015e12d40d240af821202543d081a9053606440178e9b015e039caa384ab0e8e12dcae69008815f09149b4407b821202543d080091cce06442b8807b03823e8c10d87bf0f9e02bc46581a50a26347c122c5dd053d086e08480951a5a399c7d29472815f064419a8fdb019200f41978095021200bc3e794b91196244c057414da8e63e9480340af8982402203dc09502121e8474d80e700da15c40a680091cce01ec064803d065e06440178d2d000e07047d28fa30b2602bc1c68d2f0f7e3b846e1863d2011002608480951cce1e840c8898d001215c412983331f46056410d8109012a07a43d04009812a04244c6832f03520a6c3d0819102ca00249b480070bba0bfc18e8fd3048a3f7ca98878500b205ca122c0c9052e091414182cc801302543d080e7050e12ac74d82ff063a0a5c7e98245050600243fa4253812a04244c68e670f4215c4129821b81ce086c2554253821202543d081910ae20ccc7d1815906623f6c0a685dd019200f4197802f000e086c7ef87d704a6114410982912b821eec0ab87bf0a26152c6a187b1034a0d7c2a344c19dc2144c83744b78f42092c1228571113e3f4a25ac519200d12960f796c289430bfc0034261837e1822051c261014511ee9ba8608833f094c02d418d88f606340cf8f40893f55cc84c44658d86172c26642f785ee093214cc1b903825b42027cd93009e43942328299081253a224ec501005509261248a4281eb57ec07a410b879a042c4ef449b8eb2209a24cccb328fe073a24ad3b30915123e189807e8917001c52241618d6e42c205ec42f017a1e6c8378160890f117c039845288ff28fc51d9181147911f66b191f90a9111ee7e481931ea510960038a4084df4b9c2b6847717a502065b08ba1267a3002007c08104e209bc007433f89f2109419f439f8d62451c00b839f2411119609e95aa87e713e417e8580844b1b2432c82250c8103ae22280ea8027004c1f9422d8026)) (q (ReplayFast.packedGroup 6 0xf4cad38011045a001a130d24d00b2054c30386090b5e077412c83d31bae0fe4008946529fe20d206bd5b7089600441e980d684b34e7c30385af03ba152c27c858107e63e042258ead03e1077627c845b05960f520a9d02b04b249340c0816b04fa09840ec80590562054c3c581e3175a2f7c5b681dd07b647b471c425984b209f602c939f09f207040dc8299137e16046b9943f05fa54c41e98463000e0042130d3410c02469a12cd0f70c024d02129d3af087e094a12bc3bf0b6d094e27c90f1049f05fc009423f88f210cc2e68921276d054611f8150848f001c7544245863a4acc0fc424385da5aea120c3370a3508ee18a824c826f12c4a3e4131a55e04dc098811a8393001c0d4d315037a0d8a0d1c3bd057505a6030852e819758dc00781970e9901de003815727660fbc0b64035806a01dc3048242806b00d403b82ed0df60ec43749465064e520c3f98313291101de01a82ed0dd21d8c03b80350df643b417683b10dd2195433481c9038e0c24704805e80ef1d1c00c4035806a01dc176876301960ec434991b320ea047c19240cb806a0b6c03bc03505da032c0b4946507622a5403b855e82d344dc304823a806b44dc176832b276600d41d8869304ee41d41c891b30ac6004201ac2ed06560c9c06593b3006a43b4a7e955b05ae1a4c83a806f2366538c1c18251053a547430487e6806b05a46628609006a0bb40e3832b276654a452583910de2393a0b4c03505da0c9c0e480cb27661d8c126838b1eaa13e40b494891b620d244af83e9074a290a0b4c313006b0bb419383a701964ecc02f81690346181c01a91970705068e02f81c905da0cac19380cb2a520f9c0d48391012e52241e781a30e8e3e04a788126847f418478282931e1108f60658a9484774ecc3f3402b8ec60be413e802a824f049c517421b9fb2301c2e28c128283014c1a840cb84be0fb2063c3270656096c227948880bf182420a405386de0dc400d405180a6059439c80cb0eea014406381650e4a1ce4b1b85830b5e291452484f12c3a290c02f95312c0d017e3ba80c72c6e160c39285af1492014452284f12c3a290c1b7960701ce012c16b80c30282542a028c21b00be062c1b9801114aa086c02f818b06e6079c5288113143a1d740278a4f04762934324877d2c6e49dc2d78a4100a2291211dc16504571b3c1e1421b80be0f5c6dd821b29fa0f2c18f822b01ce37f4008805d032d08ae02f83d7043653f41e582771e0e06ec90c421b80be295411f83732766004202fc23d04360c4c3d78f4903ce08ec1898a470f5e29240f3816500be0e14a338a5104b646945269277148249e4522405f80be0dd493b845d0456290211ec21b03ce0b9c11dc01100be15540cb422b8cca0ee210dc2230436062e52a818b145d088e11f8a54843705941eb947724ae09dc8f04211885e1ba2107c7e703c60ac410789b11f1e045c3c78b6c841f0ac47c78e3905621ac413583bd243e480c5b68bdf1da620cc42787fd223e557428f82c71ab9082e1eb878483eb13bc8fe84330a7621620f9c1970ea1078626284bf1e2d077661c85ab17bd07165fa8acd17e504ce0998c1e835705847c481ab1d9d04be0978196836717e41118d9d1f7906a6a9483e72705069635984b2834729b42f585e7119e31f20cec25717c1065e304939902ca114a0c5c3db147104e602c80a58bba04e40529146829300f47ed412794aa0ebc50e41158b0658dc08a8c03022a01242d48a44822b01242c196372cfd03b6303800f80b2177489b8035228e16bc07680dd001e029452340ed806a0454b0340dd936e02960fa8156801f155c2aa80350d6204444ae85af228e44dc30085830a72015402480590bba003c98496070dd21b9c21786bb014a53fc07481c906ce29345248a4124be2912052c557055a03b406e8127014a008c00f8503049a0a9c1cb89c2824f4c6c0528023003e140c1a5824c81db03a449480a91492290c12489b2801f049c39c803512ba07742ab85550d6204442d79147226e180402480590bba54e408a844d032e1b8435d800f293a0e2412c814908464b2c444818a801f1134a9c8583001e03b41e689771cf60fe43fd40ed8a7212541cd83671492293492f8a40801f1cbc29c818b092a0f2c27782df231a24a450e8a231ae206741eb877f11de23b48c1886f10f6142c28691930a4603b41fe81231b960b1c1eb82a30152038415081b3001e355a0cecd1b03a5062e1e6897707f2375c7fc90371dae42ec0c58248832f54e439791370a72015436e8ead055a065c50e86c5033a074c1eb877f11da068c43d83cd07f2073c1aa812309da148a0d1c3970732093474c81f2833b0bd41a0838f068a102c2484115806a257435885550aae016408a4127806a16bc89b85390092049c0ce4115822a3ab48eb419d9862307c602925f17c5065e494834306cd049e2aa8035228e01540248389108e4c249498126806b065c300803514a5065e02c81388277007c012813a832304f48b48006831f0c1caaf40eb888a03ac26d82610a6906368a380171c9258dc35893d70d9a16dc24490f1071e0f320c4c78d14950436a9c80a72c761ba4037806d021905ce18b92ec80fb01f42274171a5da0c5c4d44151a0e6420c14a8f1a829f053c86085e52179053e2fc85e72185053627f840c8293082c8c680290846) (q (ReplayFast.packedGroup 6 0x6c1948e0107a1013630886bf0935001602882ff009a0bfc003803700c6480c520913714aa292c5228a8d000a2c5c521847509c2451c4ae8a4f0e5a07d452380170e92392432385451499001601b806324062a345228a4114960bfc3ae848900ea291c277853b0d621b34132807f149a00141008a1680ff211ca3881ef299501d601b818c80c700dc5438037149601d40318a4305fe042c8df40758b0648b42c34063949244dc52a80632c4a2912031d13714aa22440ef8063148e451c00b87491c92191c526897f142d018e36184bb006e292c39780ef12ba0922028c051239a0bfc06d82ff00a2122c003816f2c1a28ba028c2ff000e1ce41f08037a26e49dc01b404d800e294201bd147076a013401b80990aca02d40288495084a01d445c827d03b6001c1898a17149a28bc123806280eb22440ef80070765014601b83cc809b49dc0268051148101360288a45016a01445268051013200dc2b2834d1e9212f438d82630a9a18240f3837d0099014600380378bba00dc02886090352055c02c85dd006e014430481a902ae49dc04c80b500ea0ac471c830d01021ac403f80dd0a3e2ea43188bac80eb177401b80510c1206a40ab80b5027a14d417586090276044c235807503ce1ac4374814105ad014629c808f006e49dc04c80b517c630c4602841900a1023eb1b8601006e49dc05a85dd019604740ab8db1011e1d7418b8929014e54e4036810c811f58dc30085dd006e032c08e81570a26023c93b80b5085614e42c1809902d653fca32826f051a324c5368891092e1dac67d80e924be03ac624881b17510476b1b860124ee0f2c98a863528ca29b2047c0372c6e160c93b80990eb202d455b8bd317b613c430786a7011e52f45e885690d8622443d490ef08422bb40f58b9c811f49dc2ee83c7173a055c1de8db117be0c34392808f1175032eb1b8601006e49dc04c85cf0ba2047406580eb17aa2f446d883c7061a0bac047819881d702d493b8c49006e026420c8c0b17da03ac61586bd00760f1c5d4411d8ba2173c5e98abb092a2fdc5f28ba101d600ec35e8bfe819758dc30085390b0649dc04c80b509e2032c55b8bdb17aa2f4438f86a71b6203ac2858bdf17ba21c4324928e8197026427896370c0214e401b8583016a01445618c0b040a36c44268c2d10de1c54285405189e258dc2c1871f0b1a142c0b5817510e24c54558884f040900deb1b858324ee02642b280b514aa29045268a450e3e13c420c80370a721fbc92f850b0c8e17447a48871097a290c07581df14a207f452740378c1206a40f39277148a02d45268a4114aa02643ae86b1019600dc52881e300a258b4523918501060e0408e4141a73e1b3c37086e708960b4c282846b0a6a459409e943f038206fca9883291a5e1294162411d83ce07041fc93310a6a0d5409d8113081207fc016411383ce115c4b88140821b1ac443340958c0e0bf404a8f8081330264b6c93b302a5026605a85dd0eba044cb1b92770b0616bc5fc8a4902ae4e7c60b8ba5157e2f5c38f83bd04d602643d2841903f61ac409c88d1183626c4086887106aa04f42768a5d055a142c14785390e7a0dbc30485351dbe11ac22b4113800e09e452440db800e28e205ac11d24d2538c35a80db2596089c5d5872d0506044c05a85af0b0617745d284f102ae4e7c10481950f8e01fcb0e81f6844f49a414180db0d6a4b2c11382091c71089e93482830b5e1ad405a822701ba036c96589b1041349a4a7180b50d6a036c96585b3227a17743ae8157273e0d540ca84fb04125582113c26b023a49a41418113016a44f406d86b525960ed42d785b30bba2f5c18682eb02ae4e7c0ca8aed03320f740928bd084130c7412880ac832b1ad436796430455047656592690b5e1ad406d92cb016a047460f80dd1761047693485b317c5044e05a92690b5e2fe42d98bd30d6a036c96580e995762e8406ec2c300760b1c35d86e6816b036c35a92cb24d20a0c0f1926901b60a0c2d986b50eba03a406e81e7016a18242af835509fa13ec20940dd81d249a406d913d006e0654141819929c6295435a92cb143a044c36283b50b5e16cc2c185dd018a008c010956122260c7491e80dd023a1dfc47788eb236e43ec23f95d9142e29044368a4281d3036c0ca80e9044e18240f284550dd2527410482d6844f49a406d8195227a03a401b82830332538c52a86b52596287408986c50b5e16cc2ee875d044e291c06e811d1da21dfc16b88ef0dd2482c3238a432762293a113d39f06aa152c22a92932c9103a6934828301b61ad496585af0b661d7403781e70c12157c1aa81f109fa4a4cac4834124c21b7407441998eba0e049cc80bb1eaa157a0cad26901b61ad496585af0eba538c14186cf0dc2198c33086cf0332115c088860902ba0d0488740db85ce036c00392690b662904934828729c6125450b8a510b5e292423b84f1149e1af430887250d5a240c4838a230eae160c14b8569248222444478875044e2514339826d04d2065450e8a2f05c220ec32583130f3e10f4523841104920ffa14bc5af1492174413e848f14850a1e93482838cbe003c0f9427d800e3d220a5c14b18050986131948884b3003c30440418e6601020eec31b01ad054e0038a4881af44dc0a986070b5e18242a58059273e49340ee825928ca035c37482612cf2) (ReplayFast.packedGroup 6 0x141f88080809f01ac03783d7009d0136035808d228e58dc3588019006e16dc1ca8065009a015c8ba808f0dd24c24497806280af00dc8a383951989013e6eb86cf08963452026c037226e000c614403b8d62222c227842f0e950016b1b86b1003200dc3ae80c3007601ac05080048077222c366844b017a3732002c5b71e76431cab64003811a013c8a383cb12ba1dd400c80370006306401d84d117d200144c883d701020f02002c019000a023402791470796257460c8bf9174a01e447688eb10f643ec7698b6525da021429c809b180d00ee01b8019009a58da001c08d009e58dc00c80370076000c026c5b700171b341884003a28e0f2cb1b858312ba1dd43588019006e1d7400180b3002e0214078823b0e92121c72485b709da13eca4384f3011e3312001c079006e025c0058bab173e000c5d1403b811a013c8a383cb0eea001401b83d701021f1c831803b009a58dc00c80372a7616da026c037228e0f2c5cf807907ae02045ac895d17561f1c367877520c658dc2c18ba11032223c43d80571746005c0788cc522ea25b201dc6cf12ba01e4135811716d61af401d8b5d2a762d845af804d0d4e46cc5b4404f811a00143588079003200dc3ae8c25183617149d98bad02ea068c0058117039a215c43c83dd0ef62db45ef8afd009e54ec3678c3318022fc404c85f90bfe1b9c04d80692dda020c60740998032306c23c8037184a1d7411f8465181e02a41c9912280d300643ae8fd107263c84034408d800e01e2002c08d000a2a92046d3b3006e2b0400c8abf011a44dc565408d80f22b1c558800b022e0f5c0408aa880f3285c03c8a44810b451c00b92ec80f3023404286b900f21dbc1da8005148e288c00b83cb147209ac0028a2325da28bc00c8a4909e2257489b8e49149e29545268611101d023e8ba82fd2569023601b8a4b226e0f7a042c03700322a1a03cc079041600dc0028a2300f20f5c1b18a4b14aa062c04083d880f3006403c8a4881031d744bb865f02e101e601b8a4b010202143c28a5500f221fc01b8a550e5e292c90d8a410b821d74b1b8583148a22fc455912d08e6290c21686cd060e3a8c8ab956d09ae5614aad80bb0145021601b8a4b0f5201e43c28a548103291401b8a4b010a020403c87a92436290443f872f0b9216148969625085a4054521408580322922040c0191492020452a816b000a288c98a8037142e13dc5258759147244e41fb83f51486287451784792c6e160c2038891112a16649068a4d19c61ad40c24081806e00644c4808114aa13dc01b8a4b0b8215ac44a920d1472285c66c83f5145d020600293b3144501a601b85592089018e3ae824c8033001404283870102018c3ba8757003200dc3c7920303b601a41ef8bdf269a083c56384750b961b0c18d826b223e1ab42ac8f211096394c8dd4069800a1ac4040806303b61dbc1da9203010a1dd400c803712ba050c70a808d17a2290c55c8be517de023c1bb81cb12ee2fb41eb864700d1023e5f786bd16be10c4a6d90fd1bc5023600c80630eea0204002920303b6050c70a895d010a02345208bd317aa2adc5ee84ef0a76256c04d864710f225dc87d8ed316b90236002808100c6480c358876d03b6050c4ae8583010a1d5c2708475011e1cbc0468a4515762ffc88e826b0d5a45c2047c4750d861d5c5238c0d157a4474308826b0d5a44ba046c08109c2006401b80630eea001490186b10eda076c0a18e1512ba1dbc1da8583010a49f40fa8c2b149e2b141bb911d04d62dacaa9884a810b020403180190f1e00140429203163a2e7c5d68ba1173a050c2e5895d17462eac39781f4810b4ecc0ed4081806e406401b809710ca292c0a1800680c744dc01b8c2900c601fe89b8a5480cb0c543a64063a40644dc602801917ea2f8c00380631c2a304c93e853b18622b2c88f884d10f6538c04d8c3680c7050c18d82b0803b001459a4019a28e58dc03180370b6200140ed875d04ae00640329139003a1d343a4823b02b615cc2f6830b0876037c07c401dac6e00dc03185b1000a076c3ae82570032019489c83951a3e01d42f6857302fe004cad6801c80eb057407f401980c60014b1b81db0b6200dc3ae831b06aa0bac1b9850109fe10f400c876b25da497418b855b013a1f9470080c106a2104c870401986e60bac3ae92eb0262006471483510d6a4e2c103406380c601960028cdf03b5018e36684891b361ac43ae826500c658dc2b9800503b644e41aa8037041e4062031c037203200140ed8489116a4d242ac85012a16018c04684d880c7331401b937526d206d2028cd8103c23c6426490b8808744dc3c683870eca085c148838700a2375c3c689a513422dc43c882710eaa338c4198831241a460c90588e500ea30dc36082190e6a1444032882d080a0a94918824b08b203340a3933700861c64414806306d901d615885dd0eca1b241e780d9236630c44de858926a60ba460f4063903e0b74360827104321cd42888065258a20b42029231054a5954125835b01e6033428e8459245d014689b805100c6086c3c687650bba1f9c1488387180a01543b2821714aa16e41e48007031e072c1eb808480c71e343b285dd0fce015452a800705d60dcc9768107003101463c685dd05221d9489b87e70ec22954003831b05d60dcc4bb92ed1b7e19a432a83172262)))) (q (q (ReplayFast.packedGroup 6 0x4402181150092016400787630096291c5248a41145e46f407983e70f5229340b888e3017e26f202cc00f00fe0cbc39880470092045402580590d56004403f8775148e29245208a4309ee46f4b0e888f07ae088c43d86cf0c860f945274059801e011c025804900fe1cc4197801100861dd466a8a471492290452684f7237a1c6444787a9101621ec47883b5017e54a41f28a1d044606c2025c0111e6e01fa023ca510f1601fa01fc00f030202a2008c07f0eea004402c8188806306f4018814500960bcc1d6803f27764734076403f806205140de804b05e60ea41d5881503760604a6581e503b6001c3c281450756039c01f82b304461b3c02382d3058a08d44db404b828a0eac40a80e7249e58549b594cb226e001c0dc803f06a6088a018c1bd01ce00c4176823d21d900c607780312a9603bc0f280e7006201740dc85dd037a1e14082853505b2012c233933104be003c69c8077065503be0de80e727764da43c280ed8e9a0072018c1b9037a17743c281e5020a45a407686010a9a03bc0f1819f26b600c40ab40ed83720794998935b064d035e0b282d880ef5924106400f801e01dc30080d703e619a4335845681af44dc0a340c59bfa1fcc3744077a26e03d404a857c801f003c06b81dd0f5e0512007d13700ee010c3d380f50406050c09f80ed0c1251bc303800f018a00849388126801f003c2af413fa26e04fc07a81ce827f1774304815d028639ec09f80ab0a02010c035841a828758343d7814281eb03d40c0804281db03b489c814781ea0042076c159028e03b20acc609028f44e40a18181199a56c40e18601028d055e1588b6d0f1602620a9c5970b562f5a0a6c6590cae006a0a5c0950675042e0858040828f03e43a44145800e010a0a1c0f5008500360a185dd239a00320a1ca1d011e04e457b408f811e473473a41419e4a3dc209ac76104a502b603980ac80c30fc403040778bba01da099d191044104c63a38260825f1c141564129891a0532091c13d0de5036e0ee80da817f0f140ed403f807e0cb451140618f0a177400380c305d656440c891232392017405f822900c2445208ec6c92571045e0aa8f8d03263fda07fd14903da29f40b440c9a39a0072023c64b008e542a058c0b101fd00c601880c9035a1b62077c5dd0a9603ba086c5dd08ae152c06141058186010a02ec10d00ba152c02586e904c6115a02ec16700ba0414aa39531022d041608687470aaa012c37440ef82ae010a02ed60d00ba04342ee80c307ce010a02ec10d00ba04143c285dd018603ba082c10d0aaa0dcc025812e80bb04340b3810501ce097c02e9530820b0434374810504c1045e374821104c1044e3c2801c821b059c086801d299a1b2c37486e1240a54c2086d3690e8e039c374408391b6020a085c59501b904163a3819682030da495d40ff8be6411c2ff90de81eb177400381dd018501ce18980c280d7027416580788087010c008960d008604d2005c07300d6002a021ca3901fe287407a8a4b0086023207fc08d01ea292c3c6921714a903d607a808c80b7065c3a383790aaa016c37440f581fe012452180f5148103fe07f80f30092045402a8a41149a1c6489c8a551472027450b8285145e040452292af0502288a07fc0ed0c1103d608a8a3901e62934307871901761aa43b488e1226e2954361886d142d03ce02480550712211c32f8e4908da1d2c0949293058103be3c280108007519400140ab8156030a075d1370039004e1fc82b7057202fc0fc8761093a004a001c003048103a600181c481bb000c0ce40db80060cfa013c003004d0046001801081b3000c72d40cd800606da006c0030019032e00190328187000c0b640bd800615ea05dc0031c8102d60018f068167000c42240a980061c9a053c0030569027600183d28137000c5f0409980062dba047c00315fd02360018a52810f000c2dc4085800630d2041c003175d02060018c1c80f3000c1ea406f800616fa034c0030b75018e225827e80af000c2de404d8df6021c89a4041800604ca01bc0030295007600187e68033000c28d400b8aa6117a002c1931eb5000e89b804100f2001c00e800b000a000c00c80370eba2b2c0bb8c1f06260d5409e858b1762301427684fd04d60ef40ba95fb0e2a100c1eb812512a20854acd886b099e0fac5f1401d809a4ecc00e404d800a002c001807900321d745658177183e2ec410d8c13028a068c27b87290a82225443c920d0a46205c09183d70806074408282f6801700dc6144005800600dc02092b1009a010403c8037000a0c2c00187390d6200643ae8acb02ee307c0e6817517c6002c2688bf52bfe3014afd8715200a03d40dd8cc31112103c79384b90726111a026c041000a2ec2020c003006e487a002c1c900f1000e0028003226e30ea002d137011a451c026803b2c6e160c4ae800300320014b0380570a72307c61b8bf50082304a02bc037003202348a3804d00760014b0380fb012e0f2c35892ed0dce1b3c6eb83f9196100ee00b8486800b0234026803b003200dc3ae800501f6015caad86cf014202341bd807100f200dc04b804d228e0f2c4ae80030d6200648d9806300ca017c0af81591a5e0ca41068d3912d206cc5b8406380f2006401b875d062e347c1a0892880af1ac42178a1b089e1d2a01dcdbf0f2e0202002c03b2ab6) (q (ReplayFast.packedGroup 6 0x4d8c9b4898b0cbe1d3a013d1370012001c96480270d9e00640059499000e0024001801301aa0174b769369002a037c1a382be803303ac005c0a5001e44dc00480072592000c00581a70ac6182402b8cb3273e152c359811103e1002e0048007259202ec09c91370bba000c00981e72d761c1c00c8cb32642028424983f91bae00b4300800a8033001c09c801300065aec17781e503ce002496480bb014a44dc013802f0d9e180499881c1037e48641628e1d0469002602680190012000c3d082590037021c03780051c69006600481390032000c00480070272006c37d40278006004c1fc80bb0c45006eb7693bb065a25243a74019813a09dc08786fa8013002400c809d0192079c001801900f202741ce8277023209ec00481e500361fcc20b401b80264ab400d841706521984b6140198012009c00c8003005200bc02080e70df500a601480d88083002400c80030026001cb5d870d0d261a2c3c4801d0dce029430081e51c3a08744e4852e804f038c94e40098032000c00485631966074a004c0190012000c009809d00f20e7413b802706524e0c026800300262b6c2928331239a055a013c09d04ee006400486930d361a2c00180132a8e554412a834f0a4a019c149808e803303ac00180130032009c1d180072556090c47e9547018e1822013d1370d261a2c00983f905521b9a00cc399013900260898003001211f489b869d0d261a6c345800f03ce0d3c4c6833b0215002634e86930d361a2c00186e7001e000410e8a7b03ca079c05181a500ad000e00c8009000604e400791370b06042400980490c1207640218dd70026020c0ab804105c605d499e80272839012e04e80bb2642446c06e40438006001c052939f0085012600180a5273e04bc00382cb00060024300943f03a2006489b804780260fe200cc009000602949cf800f0032182402b854b0d66044200cc0090006001cae08139001e44dc2c181090026076404e80bb0106055c02082e302ea50740d08ff48007001c0018319008e006412640478e0a047a001c00900061d340754037802602643c68b708067004c11b83fb0471002e84e90a11e1a426c7f6846102423502004c009019e00ca004c0090c1200242ee9137018600cc2a7811b287e007c24c40098026002c18781cf00664c6c004800b012e168c2ce83212b620334a17400b81d6001c02a800b055900ce89b8047000e00dc2ae831f0066557c02494f921ad012608380ea808f181c01bc033029600cc3599365051100ce01980371f5d010e09782ca806700cc0af812f00d6001c0af812f059602ec0af8e0f055900ce01981530102165404d40378012029c0078140805b055408b819b035a3d02014d2c3017500960b081ab035a06bc73e401380260094b0685dd00e60272012c02507ce333418980070ec600b40148373054e0e241458f4a805b58340038025003a0f9c3b18170804b0274009c00700264abc0128029ac1a0072012c00705d6004c195832706e24abc2ee800f2c1a030c039813d004a152c02e80530052069c727888906b252dc343868f0d321b8c9ac80d1014e09ca014c00706560c9c12d800f0bba030c02e854b00ae1acc088802914da158c0208083006e222421493590dd2475c3fd80e901760f5c2e8812504d62b2a014c6b31c32039404f81f10dce1a3c1804025ac1a1774061813d0a6a01ec039800f000e0bac009832b064e096c1b8860903ce035c6ee9649004a1a0c35980bb041a02bc02b8d39005d0096b0685dd0186001c175801306560c9c01286cf02460182012c13d0a6a096c30484570872079c88a84fb2aa200b2009c0130bba58340618025027611ea012c0132c1a1774061813d00520c5c0b194650d0e1a3c08d8061004a010c05682330dc1010e009960d0bba030c18b868f0d0e51942a5813d000e017402981cf01c21b9a014c535066e14da009c01300330154075401381d605cc00340058052004489b8007003a001466292ed00be2fec27c80a9007e14c49d7841d077e04d41db874d009650fc21b9105089e013c05d80d2800b44dc014801d0022001c241876100060014009857302f60d549ed804b0802012400c800b00861d2c03e86b327961ba2021c747045a01b406a40198302025c05d8c7c802711a4001801d0022001c0658203017a44c4117946f0e96010c07c80c1008d001600180290022001c0098019095204a402580cb01562a7c63e85e70bfe0012025c7610ae6093a00cc011000e000c89b8029003a004c957845b0ac629b42b985e7015614dc0e390631069004e0019137003a00440038395002611b42278043003201260c0809c80871c3427f8e930651004e89b8029003a004400383bf012e04041ca80030252010c38685730092004c3a58471003605740e78cb30bce24a2024c4830ec226fc3d387af05ae01d48ab8dcb28da0692023c48322960692009c76106e6056c18e81d10026073a021c011000e1d841278018805300a41858d8b0022001c04b876101d6011c66680490ae6010c05d85e70bf242ba024cd8b0022001c9768761087609d406f81d6808f0c2c24181bd040610ec0718e49084e0692014c483005213e407e88b4805300a41ca8d1e8053017427c8011090622d40bf80070372000c2209363005214dc30e81a4808701941264011811a01fc0c48a17008e) (ReplayFast.packedGroup 5 0x5141bd81630e99003e09c8009a26e03ac0048019000206ec00981b9028a18040078095111206f4052810d29e2519406287070e1a099c1ac85371e3a3bc409b82251bae012a00cc0010012537c0098001001206e40a280eb0bba030c998809d2d75002689b80088017021c058400981d6000e0008007000600241cd80348013000c303800f014a015c359939f0c12152c08880468007181c00780a500ae00246f586b3273e18242a58111000e004c12c8c8303aa14ac1658dd700050026303800f014a015c359939f0c12152c003800128ca09640458009030e040c0628d370dce1a3c16440098002519400982ed006a32cc06294891a6e02cc374811d291e060a001c05101d10006001800b003204e4000801b0f4100060038001013a0bb4a838009016a002c09c830b0382043c00f8017007600544428e08803f002c09c830b1b16001c000809d05da541c0058139021e002405a81c3239a00640018013002a007c9b48245110a0bf40498045010e03ec696401f8e9a002a00cccb30016000400480030026001c09c8019005a00a489b932101c651fc4c286b30046008400f8089013a02d4a4c81e903820bb4a83802b294e084c1e780f101f6262436a4029805a000401491cd013900b600380010006039404e82ed2a0e0462014c00b000200a40838019005a002c0038001013a00a416584ed003258e409c8989001202d41eb8013099e13ca016c0130bde04c43744029801604e404b80b10033000c000800b003204e40038cb30012027417691cd2a0e0034043806f007e001417480970d9200cc0148d5b01ca0462014c0031ed600dc10c8c370f1a021200cc139000e4c84a3f8985095200841c4809d2932083451b400b80020024001800b00f2027405a876305da473400c932101c651fc05780a105ca070408c802301121b240168029003900b63598003007200740528535018a043200cc0190002027403c82ed001202d40058003001e0294a8381c10386079c0f282fb001a0464014802d014e12b419d8ebb0dca11bc2408448805b000c255812b052a00b44b88148805b000c00992ad042600f42c9402983ca079c00182bd018a272437440198002032404e400b80020024001801300f2027405a82ed239a00643d0801d001e182402b800b018a1acc995948910ce1ba431381828033000404e91cd003a32cc0008079013a002e6e58609014a14ac1654001801603ac00180190ac6069c6598009000e4b24009802906f20dec02a80010dd2084432a8347226e1de402783f90259000600094c52a1100a60018007065a1d2c013c65f04b9006600580070006526400c802701c6))) (q (ReplayFast.packedGroup 4 0x6417692ab02320ca406283a10d9e05f40bc81bb014a043407f82c480330034000807901b200c2006c00d0dd2003c00480010372001400381e503ce04e405282ed029a115419480c527e251ac29a400d85fa003c00480050002004c0dd94990f0a53c482980070302003410992ab02a2007408380fa801f0024009800103720014003816500ba0bb40dd8181239a0314956805b002a0c2c8ba821f061200344dd8e0901f60542004d4df00010016000800501ee006408d4005801201540008005003653fc007401b8d9e006400480010d66007c17a835d06c21b9c6c68062801f003c037801b001e001404e814500020b2436780191c9e036c0de917503d202dc0c3401ba26e003c002809d0032000400d80251c9e06f40dd917503d24424099841f01f5006e007806e800b44dc00983f91bae003c00481450042006c18283bf05de107c03780050176426a00dd137001e006c004801307f2375c0a283790032025c0a7805d0262270c99486e8804300041648359030e024404594f100461acc01040238012051489b800f00360de400980011a7208c41e783f91bae3d6403490c51a5603ec0dc830b00ba3822010c00f00020b241ac8d39010e110a00fc3410001006e04e8145065a0024013874b00110066004814500e20dec04e80d50012) (q (ReplayFast.packedGroup 2 0xc0648005000205f41768009002600d41d0839b00160eec01d8107002e01b400a82450d9e0b5405c400b800a473406180090006001400081810016002600081bd000a00040098009001e00340738019037652640038a9505ae0bb419486cf058a4524a7190e080330034073800f001200140008013226e) (ReplayFast.packedGroup 0 0x22001c0048005239a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36850 : (runProg 6 (evenMask 217) (s36850,get4 s36850 0) p36850).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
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
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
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
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h86 h96 h104 h106 h111 h120 h122 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36850 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3536,(R (R Z7385 u104 104) u111 111),(R u1 Z4 1)⟩,⟨Z882,Z4656,Z882,Z882⟩,⟨(R u65 Z1689 65),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2493,Z6544,Z2493,Z2493⟩⟩,⟨⟨(R u1 Z192 1),Z3725,Z7656,(R u1 Z192 1)⟩,⟨Z1082,(R (R Z4866 u78 78) u106 106),Z1082,Z1082⟩,⟨(R u117 Z1903 117),Z5723,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2736 53),Z6754,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z3988 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1296,(R (R Z5246 u32 32) u96 96),Z1296,Z1296⟩,⟨(R u121 Z2128 121),Z6030,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2929 57),(R Z6940 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z4444 u32 32) u96 96),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R Z1443 u96 96),(R Z5472 u106 106),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R Z2347 u111 111),Z6300,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R (R (R Z3258 u111 111) u123 123) u128 128),Z7129,(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3577,(R Z7438 u104 104),(R u65 Z29 65)⟩,⟨Z944,(R Z4785 u78 78),Z944,Z944⟩,⟨Z1750,(R (R Z5632 u32 32) u96 96),Z1750,Z1750⟩,⟨Z2581,(R Z6589 u111 111),Z2581,Z2581⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3775,(R Z7738 u111 111),(R (R Z275 u78 78) u86 86)⟩,⟨Z1153,(R Z4903 u78 78),Z1153,Z1153⟩,⟨Z1949,(R Z5767 u106 106),Z1949,Z1949⟩,⟨Z2753,Z6784,Z2753,Z2753⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R (R Z4138 u32 32) u86 86) u96 96),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1328,(R (R Z5340 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2210,(R Z6078 u104 104),Z2210,Z2210⟩,⟨(R u57 Z2955 57),(R Z7013 u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z665,(R (R Z4465 u32 32) u96 96),Z665,Z665⟩,⟨Z1481,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1481,Z1481⟩,⟨Z2363,Z6336,Z2363,Z2363⟩,⟨Z3323,Z7178,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3620,(R (R Z7476 u104 104) u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z978 4),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1803,Z5656,Z1803,Z1803⟩,⟨(R Z2661 u123 123),(R Z6644 u111 111),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u79 Z322 79),Z3833,(R (R Z7784 u104 104) u111 111),(R u79 Z322 79)⟩,⟨Z1179,(R (R (R Z5120 u32 32) u86 86) u96 96),Z1179,Z1179⟩,⟨Z1983,Z5814,Z1983,Z1983⟩,⟨(R u53 Z2819 53),Z6835,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z546,(R (R Z4318 u32 32) u96 96),Z546,Z546⟩,⟨Z1363,(R Z5376 u106 106),Z1363,Z1363⟩,⟨Z2248,Z6134,Z2248,Z2248⟩,⟨(R u64 Z3071 64),Z7059,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u79 Z737 79),Z4530,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1510,(R Z5550 u106 106),Z1510,Z1510⟩,⟨Z2402,Z6410,Z2402,Z2402⟩,⟨Z3386,Z7294,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3690,(R Z7575 u111 111),(R u68 Z163 68)⟩,⟨(R u68 Z1015 68),(R Z4843 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1836 4),Z5684,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 Z2704 120),Z6716,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u68 Z366 68),Z3877,(R Z7849 u111 111),(R u68 Z366 68)⟩,⟨(R u57 Z1245 57),Z5219,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2032,Z5970,Z2032,Z2032⟩,⟨(R (R u120 (R Z2906 u104 104) 120) u128 128),Z6865,(R (R u120 (R Z2906 u104 104) 120) u128 128),(R (R u120 (R Z2906 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4424 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1404,(R (R (R Z5433 u32 32) u96 96) u106 106),Z1404,Z1404⟩,⟨Z2293,Z6206,Z2293,Z2293⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7086,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4594,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z5596 u32 32) u96 96),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u64 Z2457 64),Z6494,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3470,Z7343,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3545,Z7393,(R u1 Z13 1)⟩,⟨Z905,Z4704,Z905,Z905⟩,⟨(R u65 Z1700 65),(R (R Z5618 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),Z6552,(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z208 65),Z3732,Z7689,(R u65 Z208 65)⟩,⟨Z1098,(R Z4873 u78 78),Z1098,Z1098⟩,⟨(R u117 Z1911 117),Z5731,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2740 117),Z6766,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z440,(R (R (R Z4000 u32 32) u78 78) u96 96),Z440,Z440⟩,⟨Z1305,Z5266,Z1305,Z1305⟩,⟨Z2154,Z6042,Z2154,Z2154⟩,⟨(R u121 Z2942 121),(R Z6979 u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z653,(R (R Z4448 u32 32) u96 96),Z653,Z653⟩,⟨Z1455,Z5479,Z1455,Z1455⟩,⟨Z2351,Z6312,Z2351,Z2351⟩,⟨(R (R Z3263 u111 111) u123 123),(R Z7134 u111 111),(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3585,Z7444,(R u65 Z33 65)⟩,⟨Z954,(R Z4793 u78 78),Z954,Z954⟩,⟨(R Z1763 u106 106),(R (R Z5637 u32 32) u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2607 u122 122),(R Z6608 u104 104),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z281,Z3784,(R Z7755 u104 104),Z281⟩,⟨Z1157,(R (R (R Z5089 u32 32) u86 86) u96 96),Z1157,Z1157⟩,⟨Z1968,(R Z5778 u106 106),Z1968,Z1968⟩,⟨(R u53 Z2761 53),Z6789,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z517,(R Z4154 u86 86),Z517,Z517⟩,⟨(R Z1338 u122 122),(R (R Z5344 u32 32) u96 96),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2217,Z6086,Z2217,Z2217⟩,⟨(R u57 Z3002 57),(R Z7031 u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z669,Z4470,Z669,Z669⟩,⟨Z1490,(R (R Z5515 u32 32) u96 96),Z1490,Z1490⟩,⟨Z2367,Z6350,Z2367,Z2367⟩,⟨Z3337,Z7198,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3647,Z7491,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z986 4),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1814,(R Z5664 u106 106),Z1814,Z1814⟩,⟨Z2668,(R Z6660 u104 104),Z2668,Z2668⟩⟩,⟨⟨(R u4 Z335 4),Z3840,(R Z7794 u111 111),(R u4 Z335 4)⟩,⟨Z1183,(R (R (R Z5125 u32 32) u86 86) u96 96),Z1183,Z1183⟩,⟨Z1995,Z5837,Z1995,Z1995⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6842 u104 104),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u4 Z555 4),Z4340,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1375,Z5397,Z1375,Z1375⟩,⟨Z2268,Z6149,Z2268,Z2268⟩,⟨(R (R (R Z3099 u122 122) u123 123) u128 128),Z7068,(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u79 Z745 79),Z4550,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1520,Z5574,Z1520,Z1520⟩,⟨Z2407,Z6418,Z2407,Z2407⟩,⟨Z3418,Z7298,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3696,(R Z7591 u104 104),(R u68 Z167 68)⟩,⟨(R u53 Z1030 53),(R Z4848 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1853 68),Z5695,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2709 120),Z6732,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R Z384 u104 104),Z3881,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R u57 Z1254 57),Z5232,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2055 u56 56),Z5992,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R u120 (R Z2910 u104 104) 120) u128 128),Z6874,(R (R u120 (R Z2910 u104 104) 120) u128 128),(R (R u120 (R Z2910 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1418,(R (R Z5437 u32 32) u96 96),Z1418,Z1418⟩,⟨Z2316,Z6218,Z2316,Z2316⟩,⟨Z3183,Z7098,Z3183,Z3183⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4602,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1592,(R (R Z5600 u32 32) u96 96),Z1592,Z1592⟩,⟨Z2463,Z6508,Z2463,Z2463⟩,⟨Z3475,Z7349,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,Z7407,(R u65 Z20 65)⟩,⟨(R Z915 u86 86),(R (R Z4752 u78 78) u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1717,(R (R Z5623 u32 32) u96 96),Z1717,Z1717⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6557 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),Z3738,Z7701,(R u65 Z219 65)⟩,⟨Z1129,(R Z4881 u78 78),Z1129,Z1129⟩,⟨Z1919,Z5742,Z1919,Z1919⟩,⟨(R u117 Z2744 117),Z6770,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z459,(R Z4016 u78 78),Z459,Z459⟩,⟨Z1313,Z5305,Z1313,Z1313⟩,⟨Z2162,Z6060,Z2162,Z2162⟩,⟨(R u57 Z2947 57),(R Z6995 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z657,(R (R Z4457 u32 32) u96 96),Z657,Z657⟩,⟨Z1471,Z5498,Z1471,Z1471⟩,⟨Z2355,Z6320,Z2355,Z2355⟩,⟨(R u64 Z3276 64),Z7148,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3593,(R Z7450 u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨Z964,(R (R Z4803 u78 78) u106 106),Z964,Z964⟩,⟨Z1776,(R (R Z5642 u32 32) u96 96),Z1776,Z1776⟩,⟨Z2623,(R Z6618 u111 111),Z2623,Z2623⟩⟩,⟨⟨Z304,Z3799,(R Z7763 u111 111),Z304⟩,⟨Z1163,(R (R (R Z5102 u32 32) u86 86) u96 96),Z1163,Z1163⟩,⟨(R Z1972 u104 104),(R Z5788 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6797,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u79 Z525 79),(R (R Z4261 u32 32) u96 96),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1346,(R (R Z5349 u32 32) u96 96),Z1346,Z1346⟩,⟨(R (R Z2238 u111 111) u123 123),Z6110,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u57 Z3012 57),Z7043,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z675,Z4488,Z675,Z675⟩,⟨Z1498,(R (R Z5520 u32 32) u96 96),Z1498,Z1498⟩,⟨Z2382,Z6364,Z2382,Z2382⟩,⟨Z3353,Z7244,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3677,Z7514,(R u4 Z154 4)⟩,⟨(R u68 Z999 68),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1818,(R Z5669 u106 106),Z1818,Z1818⟩,⟨Z2694,Z6674,Z2694,Z2694⟩⟩,⟨⟨(R u4 Z345 4),Z3863,Z7810,(R u4 Z345 4)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5147 u86 86),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2016,Z5856,Z2016,Z2016⟩,⟨(R u117 Z2843 117),Z6846,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4368,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1391 u123 123),Z5407,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2276,Z6162,Z2276,Z2276⟩,⟨(R (R Z3103 u123 123) u128 128),Z7072,(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R Z4561 u106 106),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5587 u32 32) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2415,Z6430,Z2415,Z2415⟩,⟨Z3427,(R Z7304 u111 111),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3712,Z7601,(R u68 Z171 68)⟩,⟨(R u53 Z1038 53),(R Z4853 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1864 68),(R Z5709 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2722 53),Z6737,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3885,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2089 57),Z6004,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2917 57),Z6894,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z607,(R (R Z4434 u32 32) u96 96),Z607,Z607⟩,⟨Z1423,(R (R Z5442 u32 32) u96 96),Z1423,Z1423⟩,⟨Z2321,Z6254,Z2321,Z2321⟩,⟨(R (R Z3207 u122 122) u128 128),Z7114,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4616,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u79 Z1596 79),(R (R Z5605 u32 32) u96 96),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2467,Z6518,Z2467,Z2467⟩,⟨Z3500,Z7357,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3570,Z7424,(R u65 Z24 65)⟩,⟨Z935,(R (R Z4756 u78 78) u86 86),Z935,Z935⟩,⟨Z1729,(R (R Z5627 u32 32) u96 96),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6570,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z248,Z3754,Z7733,Z248⟩,⟨Z1141,(R Z4889 u78 78),Z1141,Z1141⟩,⟨Z1939,(R Z5759 u106 106),Z1939,Z1939⟩,⟨(R u117 Z2749 117),Z6780,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4044 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1317,Z5312,Z1317,Z1317⟩,⟨Z2196,Z6070,Z2196,Z2196⟩,⟨(R u57 Z2951 57),(R Z7003 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z661,(R (R Z4461 u32 32) u96 96),Z661,Z661⟩,⟨Z1475,Z5507,Z1475,Z1475⟩,⟨Z2359,(R Z6328 u104 104),Z2359,Z2359⟩,⟨(R u64 (R (R Z3290 u32 32) u56 56) 64),(R Z7159 u104 104),(R u64 (R (R Z3290 u32 32) u56 56) 64),(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3606,(R Z7465 u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨Z969,(R (R (R Z4813 u32 32) u78 78) u96 96),Z969,Z969⟩,⟨Z1796,(R (R Z5650 u32 32) u96 96),Z1796,Z1796⟩,⟨Z2645,Z6634,Z2645,Z2645⟩⟩,⟨⟨(R u79 Z315 79),Z3808,(R Z7776 u104 104),(R u79 Z315 79)⟩,⟨Z1172,(R (R (R Z5116 u32 32) u86 86) u96 96),Z1172,Z1172⟩,⟨(R Z1976 u104 104),Z5797,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2787 117),Z6819,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u79 Z532 79),Z4270,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1353,Z5356,Z1353,Z1353⟩,⟨Z2242,Z6125,Z2242,Z2242⟩,⟨Z3052,Z7055,Z3052,Z3052⟩⟩,⟨⟨(R u79 Z732 79),Z4520,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1506,Z5536,Z1506,Z1506⟩,⟨(R (R Z2397 u78 78) u106 106),Z6386,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3373,(R Z7254 u111 111),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3683,Z7531,(R u68 Z159 68)⟩,⟨(R u68 Z1008 68),(R (R Z4839 u78 78) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1828 4),Z5678,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2699 120),Z6682,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u4 Z352 4),Z3873,(R Z7827 u111 111),(R u4 Z352 4)⟩,⟨Z1235,(R Z5169 u86 86),Z1235,Z1235⟩,⟨(R (R Z2027 u104 104) u111 111),Z5954,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u117 Z2847 117),Z6856,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4386,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1396,(R (R Z5418 u32 32) u96 96),Z1396,Z1396⟩,⟨(R Z2289 u106 106),Z6190,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7078,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z758,(R Z4584 u106 106),Z758,Z758⟩,⟨Z1564,(R (R Z5591 u32 32) u96 96),Z1564,Z1564⟩,⟨(R Z2425 u15 15),Z6450,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3451,(R Z7326 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z175,Z3718,Z7643,Z175⟩,⟨(R u117 Z1065 117),(R (R Z4860 u78 78) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1885 53),(R Z5716 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2729 53),(R Z6742 u104 104),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3891,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R (R Z5241 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2121 121),Z6016,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2922 57),Z6922,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4438 u32 32) u96 96),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1435,(R Z5454 u106 106),Z1435,Z1435⟩,⟨(R Z2342 u111 111),Z6280,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u64 Z3219 64),Z7123,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z859,Z4626,Z859,Z859⟩,⟨(R Z1601 u96 96),(R (R (R Z5609 u32 32) u96 96) u106 106),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u64 Z2471 64),Z6534,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3527,(R Z7367 u111 111),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3538,Z7388,(R u1 Z6 1)⟩,⟨Z885,Z4670,Z885,Z885⟩,⟨(R u65 Z1692 65),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),(R Z6546 u104 104),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z202 65),Z3726,(R Z7657 u111 111),(R u65 Z202 65)⟩,⟨Z1088,(R (R Z4867 u78 78) u106 106),Z1088,Z1088⟩,⟨(R u117 Z1905 117),Z5724,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2737 117),Z6760,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1299,Z5257,Z1299,Z1299⟩,⟨(R Z2131 u106 106),Z6034,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2939 121),Z6950,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z644,(R (R Z4445 u32 32) u96 96),Z644,Z644⟩,⟨(R Z1445 u96 96),Z5474,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2348,Z6306,Z2348,Z2348⟩,⟨(R (R Z3259 u123 123) u128 128),(R Z7131 u104 104),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3578,Z7439,(R u65 Z30 65)⟩,⟨Z948,(R (R (R Z4786 u32 32) u78 78) u96 96),Z948,Z948⟩,⟨(R Z1760 u106 106),(R (R Z5633 u32 32) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2582,Z6602,Z2582,Z2582⟩⟩,⟨⟨(R Z276 u78 78),Z3778,Z7744,(R Z276 u78 78)⟩,⟨Z1154,(R (R (R Z5060 u32 32) u86 86) u96 96),Z1154,Z1154⟩,⟨Z1950,(R Z5768 u106 106),Z1950,Z1950⟩,⟨(R u53 Z2758 53),Z6785,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z493,(R (R (R Z4139 u32 32) u86 86) u96 96),Z493,Z493⟩,⟨Z1331,(R (R Z5341 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2212,(R Z6080 u104 104),Z2212,Z2212⟩,⟨(R u57 Z2956 57),Z7018,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z666,(R (R Z4466 u32 32) u96 96),Z666,Z666⟩,⟨Z1484,(R (R Z5512 u32 32) u96 96),Z1484,Z1484⟩,⟨Z2364,(R Z6338 u111 111),Z2364,Z2364⟩,⟨Z3331,Z7184,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3625,Z7479,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z980 4),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1805,Z5661,Z1805,Z1805⟩,⟨(R Z2663 u123 123),(R Z6654 u104 104),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u79 Z327 79),Z3835,(R Z7788 u111 111),(R u79 Z327 79)⟩,⟨Z1180,(R (R (R Z5121 u32 32) u86 86) u96 96),Z1180,Z1180⟩,⟨Z1984,Z5821,Z1984,Z1984⟩,⟨(R u53 Z2820 53),(R Z6836 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4319 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1367,(R Z5381 u106 106),Z1367,Z1367⟩,⟨Z2254,Z6136,Z2254,Z2254⟩,⟨Z3072,(R Z7062 u104 104),Z3072,Z3072⟩⟩,⟨⟨(R u79 Z739 79),Z4534,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1517,Z5558,Z1517,Z1517⟩,⟨Z2403,Z6412,Z2403,Z2403⟩,⟨Z3412,Z7295,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3691,Z7578,(R u68 Z164 68)⟩,⟨(R u68 Z1016 68),(R Z4844 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1837 4),Z5685,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2705 120),Z6721,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u68 Z371 68),Z3878,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1248 57),Z5220,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2034,Z5972,Z2034,Z2034⟩,⟨(R (R u120 Z2907 120) u128 128),(R Z6866 u111 111),(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4425 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1410,(R (R Z5434 u32 32) u96 96),Z1410,Z1410⟩,⟨(R Z2294 u106 106),Z6208,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7092 u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z784 u32 32),Z4596,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R Z5597 u32 32) u96 96),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2459,Z6496,Z2459,Z2459⟩,⟨Z3471,Z7344,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3546,Z7400,(R u1 Z14 1)⟩,⟨(R Z911 u86 86),Z4706,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u65 Z1703 65),(R (R Z5619 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6553,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z212 65),Z3733,(R Z7691 u104 104),(R u65 Z212 65)⟩,⟨Z1100,(R Z4874 u78 78),Z1100,Z1100⟩,⟨(R u117 Z1913 117),Z5736,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2741 117),Z6767,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z446,(R Z4006 u78 78),Z446,Z446⟩,⟨Z1308,Z5290,Z1308,Z1308⟩,⟨Z2157,Z6044,Z2157,Z2157⟩,⟨(R u121 Z2943 121),Z6982,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z654,(R (R Z4449 u32 32) u96 96),Z654,Z654⟩,⟨Z1458,Z5486,Z1458,Z1458⟩,⟨Z2352,Z6314,Z2352,Z2352⟩,⟨(R u64 Z3265 64),Z7135,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3586,Z7445,(R u65 Z34 65)⟩,⟨Z956,(R Z4794 u78 78),Z956,Z956⟩,⟨(R Z1764 u106 106),(R (R Z5638 u32 32) u96 96),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2608 u122 122),Z6610,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z291,Z3786,(R (R Z7756 u104 104) u111 111),Z291⟩,⟨Z1158,(R Z5091 u86 86),Z1158,Z1158⟩,⟨Z1969,(R Z5782 u106 106),Z1969,Z1969⟩,⟨(R u53 Z2762 53),(R Z6790 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4166 u86 86),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1339 u122 122),(R (R Z5345 u32 32) u96 96),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2219,(R Z6092 u111 111),Z2219,Z2219⟩,⟨(R u57 Z3003 57),Z7038,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z670,(R Z4476 u106 106),Z670,Z670⟩,⟨Z1495,(R (R Z5516 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2368,Z6354,Z2368,Z2368⟩,⟨Z3341,Z7217,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3671,Z7492,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z987 4),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1815,(R Z5665 u106 106),Z1815,Z1815⟩,⟨Z2669,(R (R Z6662 u104 104) u111 111),Z2669,Z2669⟩⟩,⟨⟨(R u4 Z339 4),Z3854,(R Z7797 u104 104),(R u4 Z339 4)⟩,⟨Z1185,(R (R (R Z5126 u32 32) u86 86) u96 96),Z1185,Z1185⟩,⟨Z1998,Z5841,Z1998,Z1998⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6843,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u4 Z557 4),Z4344,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1379,Z5401,Z1379,Z1379⟩,⟨Z2273,Z6154,Z2273,Z2273⟩,⟨(R (R (R Z3100 u122 122) u123 123) u128 128),Z7069,(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u79 Z748 79),Z4552,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1533,Z5576,Z1533,Z1533⟩,⟨Z2409,Z6422,Z2409,Z2409⟩,⟨Z3422,(R Z7301 u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3707,Z7593,(R u68 Z168 68)⟩,⟨(R u53 Z1032 53),(R (R Z4849 u78 78) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1854 68),Z5697,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2710 120),Z6733,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨Z387,Z3882,Z387,Z387⟩,⟨(R u121 Z1265 121),Z5234,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2056 u56 56),Z5994,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R u120 (R Z2911 u104 104) 120) u128 128),(R Z6875 u111 111),(R (R u120 (R Z2911 u104 104) 120) u128 128),(R (R u120 (R Z2911 u104 104) 120) u128 128)⟩⟩,⟨⟨Z599,(R (R (R Z4430 u32 32) u96 96) u106 106),Z599,Z599⟩,⟨(R Z1419 u32 32),(R (R Z5438 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2318,(R Z6222 u111 111),Z2318,Z2318⟩,⟨Z3204,(R Z7101 u104 104),Z3204,Z3204⟩⟩,⟨⟨(R u1 Z814 1),Z4604,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u79 Z1593 79),(R (R Z5601 u32 32) u96 96),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u64 Z2464 64),(R Z6512 u104 104),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3489,(R Z7350 u111 111),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,Z7413,(R u65 Z21 65)⟩,⟨(R Z916 u86 86),(R (R Z4753 u78 78) u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1718,(R (R Z5624 u32 32) u96 96),Z1718,Z1718⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6558 u111 111),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z225,Z3739,(R Z7709 u111 111),Z225⟩,⟨Z1134,(R Z4882 u78 78),Z1134,Z1134⟩,⟨Z1924,Z5745,Z1924,Z1924⟩,⟨(R u117 Z2745 117),(R Z6773 u104 104),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z461,(R Z4018 u78 78),Z461,Z461⟩,⟨Z1314,Z5306,Z1314,Z1314⟩,⟨Z2189,Z6062,Z2189,Z2189⟩,⟨(R u57 Z2948 57),Z6997,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z658,(R (R Z4458 u32 32) u96 96),Z658,Z658⟩,⟨Z1472,Z5500,Z1472,Z1472⟩,⟨Z2356,Z6322,Z2356,Z2356⟩,⟨(R u64 (R Z3285 u56 56) 64),(R Z7149 u111 111),(R u64 (R Z3285 u56 56) 64),(R u64 (R Z3285 u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3594,Z7451,(R u4 (R u1 Z39 1) 4)⟩,⟨Z966,(R Z4807 u78 78),Z966,Z966⟩,⟨Z1782,(R (R Z5644 u32 32) u96 96),Z1782,Z1782⟩,⟨Z2634,Z6622,Z2634,Z2634⟩⟩,⟨⟨(R Z306 u15 15),Z3801,Z7769,(R Z306 u15 15)⟩,⟨Z1164,(R Z5112 u86 86),Z1164,Z1164⟩,⟨(R Z1973 u104 104),Z5789,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6802,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4262 u32 32) u96 96),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1347,(R (R Z5350 u32 32) u96 96),Z1347,Z1347⟩,⟨(R Z2239 u123 123),Z6112,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z3013 57),Z7044,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z676,Z4510,Z676,Z676⟩,⟨Z1499,Z5521,Z1499,Z1499⟩,⟨Z2388,Z6366,Z2388,Z2388⟩,⟨Z3355,Z7248,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3679,Z7522,(R u4 Z156 4)⟩,⟨(R u68 Z1002 68),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1822 4),(R Z5670 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2696,(R Z6677 u111 111),Z2696,Z2696⟩⟩,⟨⟨(R u4 Z346 4),Z3864,(R Z7812 u111 111),(R u4 Z346 4)⟩,⟨(R u120 Z1215 120),(R (R Z5154 u86 86) u106 106),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2022,Z5872,Z2022,Z2022⟩,⟨(R u117 Z2844 117),Z6851,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4369 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1392 u123 123),Z5410,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2278,Z6174,Z2278,Z2278⟩,⟨Z3105,Z7073,Z3105,Z3105⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R Z4562 u106 106),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z5588 u32 32) u96 96) u106 106),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2418,Z6434,Z2418,Z2418⟩,⟨Z3428,Z7316,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3713,(R Z7602 u111 111),(R u68 Z172 68)⟩,⟨(R u53 Z1039 53),(R Z4857 u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1871,(R Z5711 u106 106),Z1871,Z1871⟩,⟨(R u53 Z2724 53),Z6738,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z402 1),Z3886,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1274 121),(R (R Z5238 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2091 57),(R Z6006 u104 104),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2918 57),Z6897,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z608,(R (R Z4435 u32 32) u96 96),Z608,Z608⟩,⟨Z1424,Z5443,Z1424,Z1424⟩,⟨Z2328,Z6262,Z2328,Z2328⟩,⟨(R Z3208 u128 128),Z7118,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4618,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1597,(R (R Z5606 u32 32) u96 96),Z1597,Z1597⟩,⟨(R u64 Z2468 64),Z6519,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3501,Z7358,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R Z7428 u104 104),(R u65 Z25 65)⟩,⟨Z938,(R (R Z4767 u78 78) u86 86),Z938,Z938⟩,⟨Z1734,(R (R Z5629 u32 32) u96 96),Z1734,Z1734⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6578 u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z249,Z3756,(R Z7735 u104 104),Z249⟩,⟨Z1143,(R Z4893 u78 78),Z1143,Z1143⟩,⟨Z1945,(R Z5760 u106 106),Z1945,Z1945⟩,⟨(R u117 Z2750 117),Z6781,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4046 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1319,(R (R Z5314 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2198,Z6072,Z2198,Z2198⟩,⟨(R u57 Z2952 57),(R Z7006 u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z662,(R (R Z4462 u32 32) u96 96),Z662,Z662⟩,⟨Z1476,Z5508,Z1476,Z1476⟩,⟨Z2360,Z6330,Z2360,Z2360⟩,⟨Z3317,(R (R Z7160 u104 104) u111 111),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3609,(R Z7471 u111 111),(R u68 (R u65 Z65 65) 68)⟩,⟨Z970,(R Z4815 u78 78),Z970,Z970⟩,⟨Z1797,(R (R Z5651 u32 32) u96 96),Z1797,Z1797⟩,⟨Z2646,Z6636,Z2646,Z2646⟩⟩,⟨⟨(R u79 Z316 79),Z3809,(R Z7779 u111 111),(R u79 Z316 79)⟩,⟨Z1176,(R (R (R (R Z5117 u32 32) u86 86) u96 96) u106 106),Z1176,Z1176⟩,⟨Z1977,Z5801,Z1977,Z1977⟩,⟨Z2806,Z6825,Z2806,Z2806⟩⟩,⟨⟨Z535,Z4278,Z535,Z535⟩,⟨Z1355,Z5362,Z1355,Z1355⟩,⟨Z2243,Z6126,Z2243,Z2243⟩,⟨Z3062,Z7056,Z3062,Z3062⟩⟩,⟨⟨(R u79 Z733 79),Z4522,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1507,Z5539,Z1507,Z1507⟩,⟨(R Z2398 u78 78),Z6394,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3382,Z7261,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3684,Z7535,(R u68 Z160 68)⟩,⟨(R u68 Z1010 68),(R Z4840 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1831 4),Z5679,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2700,(R Z6689 u111 111),Z2700,Z2700⟩⟩,⟨⟨(R u4 Z353 4),Z3874,(R Z7833 u104 104),(R u4 Z353 4)⟩,⟨(R u57 Z1239 57),(R Z5176 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2028 u104 104) u111 111),Z5956,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u117 Z2848 117),Z6859,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4416,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1397,Z5428,Z1397,Z1397⟩,⟨(R Z2290 u106 106),Z6194,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7079 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4586 u106 106),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1566,(R (R Z5592 u32 32) u96 96),Z1566,Z1566⟩,⟨(R Z2426 u15 15),Z6454,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3456,Z7328,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3719,(R Z7646 u104 104),(R u1 Z176 1)⟩,⟨(R u117 Z1067 117),(R (R Z4861 u78 78) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1888 53),Z5717,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2731 53),Z6744,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3892,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R (R Z5242 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2123 121),(R Z6017 u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2926 57),Z6928,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4441 u32 32) u96 96),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1436,Z5458,Z1436,Z1436⟩,⟨(R Z2344 u111 111),(R Z6282 u111 111),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u64 Z3220 64),Z7124,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z864,Z4644,Z864,Z864⟩,⟨Z1659,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1659,Z1659⟩,⟨Z2472,Z6536,Z2472,Z2472⟩,⟨Z3530,Z7373,Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3540,(R Z7389 u111 111),(R u1 Z9 1)⟩,⟨Z888,Z4690,Z888,Z888⟩,⟨(R u65 Z1694 65),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2502 u104 104) u111 111),(R Z6548 u104 104),(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩⟩,⟨⟨(R u65 Z206 65),Z3727,(R Z7682 u111 111),(R u65 Z206 65)⟩,⟨Z1093,(R Z4868 u78 78),Z1093,Z1093⟩,⟨(R u117 Z1907 117),Z5725,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2738 117),(R Z6761 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1300,Z5261,Z1300,Z1300⟩,⟨Z2147,Z6036,Z2147,Z2147⟩,⟨(R u121 Z2940 121),(R Z6968 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z645,(R (R Z4446 u32 32) u96 96),Z645,Z645⟩,⟨(R Z1446 u96 96),Z5476,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2349,Z6308,Z2349,Z2349⟩,⟨(R (R (R Z3260 u111 111) u123 123) u128 128),Z7132,(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3581,Z7440,(R u65 Z31 65)⟩,⟨Z950,(R Z4787 u78 78),Z950,Z950⟩,⟨Z1761,(R (R Z5635 u32 32) u96 96),Z1761,Z1761⟩,⟨Z2585,Z6604,Z2585,Z2585⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3780,(R Z7745 u111 111),(R (R Z279 u78 78) u86 86)⟩,⟨Z1155,(R (R (R Z5075 u32 32) u86 86) u96 96),Z1155,Z1155⟩,⟨Z1957,(R Z5772 u106 106),Z1957,Z1957⟩,⟨(R u53 Z2759 53),(R Z6787 u104 104),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z514 u15 15),(R (R (R Z4140 u32 32) u86 86) u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1336 u122 122),(R (R (R Z5342 u32 32) u96 96) u106 106),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2213,Z6082,Z2213,Z2213⟩,⟨(R u57 Z3000 57),(R Z7023 u104 104),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z667,(R (R Z4467 u32 32) u96 96),Z667,Z667⟩,⟨Z1485,(R (R Z5513 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2365,(R Z6340 u111 111),Z2365,Z2365⟩,⟨Z3333,Z7191,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3635,(R Z7480 u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z982 4),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1808,Z5662,Z1808,Z1808⟩,⟨(R Z2665 u123 123),(R Z6656 u104 104),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z330,Z3837,(R Z7791 u111 111),Z330⟩,⟨Z1181,(R (R (R Z5122 u32 32) u86 86) u96 96),Z1181,Z1181⟩,⟨Z1986,Z5822,Z1986,Z1986⟩,⟨(R u53 Z2821 53),Z6839,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4328,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1368,Z5382,Z1368,Z1368⟩,⟨Z2264,Z6138,Z2264,Z2264⟩,⟨Z3076,Z7064,Z3076,Z3076⟩⟩,⟨⟨(R u79 Z742 79),Z4542,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1518,Z5564,Z1518,Z1518⟩,⟨Z2404,Z6414,Z2404,Z2404⟩,⟨Z3413,Z7296,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3692,Z7584,(R u68 Z165 68)⟩,⟨Z1023,(R Z4846 u78 78),Z1023,Z1023⟩,⟨(R u4 Z1838 4),Z5686,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2706,(R Z6725 u104 104),Z2706,Z2706⟩⟩,⟨⟨(R u68 Z372 68),Z3879,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1251 57),(R (R Z5222 u32 32) u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2052,Z5978,Z2052,Z2052⟩,⟨(R u120 (R Z2908 u104 104) 120),(R Z6870 u104 104),(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4426 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1415 u32 32),(R (R Z5435 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2295,(R Z6212 u104 104),Z2295,Z2295⟩,⟨Z3158,Z7096,Z3158,Z3158⟩⟩,⟨⟨(R u79 Z791 79),Z4598,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1590,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1590,Z1590⟩,⟨(R u64 Z2460 64),Z6497,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3472,(R Z7347 u104 104),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3547,Z7401,(R u1 Z15 1)⟩,⟨(R Z913 u86 86),Z4708,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1706,(R (R Z5620 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2507,Z6554,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z213 65),Z3735,Z7693,(R u65 Z213 65)⟩,⟨Z1101,(R Z4875 u78 78),Z1101,Z1101⟩,⟨(R u117 Z1914 117),Z5737,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2742 117),Z6768,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z452,(R Z4008 u78 78),Z452,Z452⟩,⟨Z1310,Z5291,Z1310,Z1310⟩,⟨Z2159,Z6052,Z2159,Z2159⟩,⟨(R u121 Z2944 121),Z6992,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z655,(R (R Z4450 u32 32) u96 96),Z655,Z655⟩,⟨Z1469,Z5487,Z1469,Z1469⟩,⟨Z2353,Z6316,Z2353,Z2353⟩,⟨(R u64 Z3267 64),Z7141,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3589,(R Z7447 u104 104),(R u4 (R u1 Z36 1) 4)⟩,⟨Z958,(R Z4798 u78 78),Z958,Z958⟩,⟨Z1765,(R (R Z5640 u32 32) u96 96),Z1765,Z1765⟩,⟨(R Z2610 u122 122),Z6612,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R Z302 u15 15),Z3787,Z7759,(R Z302 u15 15)⟩,⟨Z1160,(R Z5094 u86 86),Z1160,Z1160⟩,⟨Z1970,(R Z5786 u106 106),Z1970,Z1970⟩,⟨(R u53 Z2763 53),Z6791,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4186 u86 86),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R Z1340 u122 122),(R (R Z5346 u32 32) u96 96),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2224,Z6102,Z2224,Z2224⟩,⟨(R u57 Z3010 57),Z7040,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z671,Z4478,Z671,Z671⟩,⟨Z1496,(R (R Z5518 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2376,Z6358,Z2376,Z2376⟩,⟨Z3351,Z7223,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3674,Z7503,(R u4 Z152 4)⟩,⟨(R u4 Z989 4),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1816,(R Z5666 u106 106),Z1816,Z1816⟩,⟨(R Z2692 u56 56),(R (R Z6664 u104 104) u111 111),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u4 Z340 4),Z3860,(R Z7800 u111 111),(R u4 Z340 4)⟩,⟨(R Z1203 u32 32),(R Z5132 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2001,Z5846,Z2001,Z2001⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6844,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u4 Z560 4),Z4352,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1389 u123 123),Z5402,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2274,Z6156,Z2274,Z2274⟩,⟨(R (R (R Z3101 u122 122) u123 123) u128 128),Z7070,(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4554 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),Z5585,(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨Z2412,Z6424,Z2412,Z2412⟩,⟨Z3424,Z7302,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3708,(R Z7594 u111 111),(R u68 Z169 68)⟩,⟨(R u53 Z1033 53),(R Z4850 u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u68 Z1859 68),Z5701,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2716,Z6735,Z2716,Z2716⟩⟩,⟨⟨(R u1 Z389 1),Z3883,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),(R (R Z5235 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,Z5998,Z2083,Z2083⟩,⟨(R u57 Z2914 57),(R Z6878 u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z605,(R (R (R Z4432 u32 32) u96 96) u106 106),Z605,Z605⟩,⟨(R Z1420 u32 32),(R (R Z5440 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2319,Z6234,Z2319,Z2319⟩,⟨(R (R Z3205 u122 122) u128 128),Z7103,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4610,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1594,(R (R Z5602 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2465,Z6513,Z2465,Z2465⟩,⟨Z3491,Z7353,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3568,(R Z7417 u104 104),(R u65 Z22 65)⟩,⟨Z917,(R (R Z4754 u78 78) u86 86),Z917,Z917⟩,⟨Z1720,(R (R Z5625 u32 32) u96 96),Z1720,Z1720⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6560 u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z228,Z3741,(R Z7724 u111 111),Z228⟩,⟨Z1135,(R Z4883 u78 78),Z1135,Z1135⟩,⟨Z1935,Z5746,Z1935,Z1935⟩,⟨(R u117 Z2747 117),Z6775,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z462,(R Z4028 u78 78),Z462,Z462⟩,⟨Z1315,Z5310,Z1315,Z1315⟩,⟨Z2193,Z6064,Z2193,Z2193⟩,⟨(R u57 Z2949 57),(R Z6998 u111 111),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z659,(R (R Z4459 u32 32) u96 96),Z659,Z659⟩,⟨Z1473,Z5501,Z1473,Z1473⟩,⟨Z2357,Z6324,Z2357,Z2357⟩,⟨(R u64 (R (R Z3286 u32 32) u56 56) 64),Z7154,(R u64 (R (R Z3286 u32 32) u56 56) 64),(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3595,Z7457,(R u68 (R u65 Z62 65) 68)⟩,⟨Z967,(R Z4811 u78 78),Z967,Z967⟩,⟨Z1787,(R (R Z5645 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2635,(R Z6630 u104 104),Z2635,Z2635⟩⟩,⟨⟨(R u79 Z309 79),Z3803,Z7772,(R u79 Z309 79)⟩,⟨Z1165,(R Z5114 u86 86),Z1165,Z1165⟩,⟨(R Z1974 u104 104),Z5794,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2784 117),Z6808,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z529,(R (R Z4263 u32 32) u96 96),Z529,Z529⟩,⟨Z1349,(R (R Z5351 u32 32) u96 96),Z1349,Z1349⟩,⟨(R (R Z2240 u111 111) u123 123),Z6114,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u57 Z3014 57),Z7049,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z677,(R Z4514 u106 106),Z677,Z677⟩,⟨Z1500,Z5529,Z1500,Z1500⟩,⟨(R Z2395 u106 106),Z6368,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3357,(R Z7251 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3680,Z7524,(R u4 Z157 4)⟩,⟨(R u68 Z1004 68),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1825 4),(R Z5671 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 Z2697 120),(R Z6678 u111 111),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u4 Z347 4),Z3866,(R Z7819 u104 104),(R u4 Z347 4)⟩,⟨(R u120 Z1218 120),(R (R Z5156 u86 86) u106 106),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R (R Z2024 u104 104) u111 111),Z5915,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u117 Z2845 117),Z6852,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4370 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1393 u123 123),Z5411,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2285,Z6176,Z2285,Z2285⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7076 u104 104),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R Z4563 u106 106),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R Z5589 u32 32) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨(R Z2423 u15 15),(R Z6440 u111 111),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3430,(R Z7317 u111 111),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3715,(R Z7624 u111 111),(R u68 Z173 68)⟩,⟨(R u117 Z1062 117),(R Z4858 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1874 53),(R Z5712 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2725 53),Z6739,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3887,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),(R (R Z5239 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2093 57),(R Z6008 u104 104),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2920 57),(R Z6898 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z609,(R (R Z4436 u32 32) u96 96),Z609,Z609⟩,⟨Z1429,Z5446,Z1429,Z1429⟩,⟨Z2330,(R Z6270 u104 104),Z2330,Z2330⟩,⟨Z3211,Z7119,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z851 65),Z4620,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u79 Z1598 79),(R (R Z5607 u32 32) u96 96),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2469,(R Z6521 u111 111),Z2469,Z2469⟩,⟨Z3503,(R Z7359 u111 111),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,Z7434,(R u65 Z27 65)⟩,⟨Z940,(R (R (R Z4771 u32 32) u78 78) u96 96),Z940,Z940⟩,⟨Z1735,(R (R Z5630 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2560,Z6581,Z2560,Z2560⟩⟩,⟨⟨Z250,Z3757,Z7736,Z250⟩,⟨Z1146,(R Z4896 u78 78),Z1146,Z1146⟩,⟨Z1946,(R Z5761 u106 106),Z1946,Z1946⟩,⟨(R u117 Z2751 117),Z6782,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4048 u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1325,(R (R Z5327 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2204,Z6074,Z2204,Z2204⟩,⟨(R u57 Z2953 57),Z7009,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z663,(R (R Z4463 u32 32) u96 96),Z663,Z663⟩,⟨Z1478,(R (R Z5509 u32 32) u96 96),Z1478,Z1478⟩,⟨Z2361,Z6332,Z2361,Z2361⟩,⟨Z3319,Z7163,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3611,(R Z7474 u104 104),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z4816 u78 78) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1799,(R (R Z5652 u32 32) u96 96),Z1799,Z1799⟩,⟨Z2649,Z6638,Z2649,Z2649⟩⟩,⟨⟨Z317,Z3823,(R Z7782 u104 104),Z317⟩,⟨Z1177,(R (R (R Z5118 u32 32) u86 86) u96 96),Z1177,Z1177⟩,⟨Z1978,Z5805,Z1978,Z1978⟩,⟨(R u53 Z2817 53),Z6829,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u79 Z538 79),Z4312,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1358,Z5372,Z1358,Z1358⟩,⟨Z2245,Z6130,Z2245,Z2245⟩,⟨(R u64 Z3069 64),Z7057,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u79 Z734 79),Z4526,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1508,Z5541,Z1508,Z1508⟩,⟨(R (R Z2399 u78 78) u106 106),Z6402,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3384,(R Z7284 u111 111),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3686,(R Z7536 u111 111),(R u68 Z161 68)⟩,⟨(R u68 Z1012 68),(R Z4841 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1833 4),Z5680,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2701,(R Z6690 u111 111),Z2701,Z2701⟩⟩,⟨⟨(R u68 Z361 68),Z3875,(R (R Z7834 u104 104) u111 111),(R u68 Z361 68)⟩,⟨(R u57 Z1242 57),(R (R Z5195 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2029 u111 111),Z5958,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u120 Z2892 120),(R Z6860 u111 111),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4421 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1398,(R (R Z5431 u32 32) u96 96),Z1398,Z1398⟩,⟨(R Z2291 u106 106),Z6196,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7080,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z780 u15 15),Z4590,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1568,(R (R Z5593 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2454,Z6462,Z2454,Z2454⟩,⟨Z3458,Z7333,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3721,Z7648,(R u1 Z180 1)⟩,⟨(R u117 Z1069 117),(R (R Z4863 u78 78) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1891 53),Z5718,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2732 53),(R Z6745 u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3970,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1282,(R (R Z5244 u32 32) u96 96),Z1282,Z1282⟩,⟨(R u121 Z2125 121),(R Z6018 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2927 57),Z6934,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4442 u32 32) u96 96),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R Z1441 u96 96),Z5463,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2345 u111 111),Z6286,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u64 Z3221 64),(R Z7125 u111 111),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z869,Z4646,Z869,Z869⟩,⟨(R u1 Z1663 1),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2473 64),Z6538,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3531,Z7379,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3542,(R Z7392 u111 111),(R u1 Z12 1)⟩,⟨Z899,Z4692,Z899,Z899⟩,⟨(R u65 Z1698 65),(R (R Z5617 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z6550,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z207 65),Z3729,Z7688,(R u65 Z207 65)⟩,⟨Z1097,(R Z4869 u78 78),Z1097,Z1097⟩,⟨(R u117 Z1909 117),Z5730,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2739 117),Z6764,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z436,(R (R (R Z3999 u32 32) u78 78) u96 96),Z436,Z436⟩,⟨Z1302,Z5265,Z1302,Z1302⟩,⟨Z2151,Z6038,Z2151,Z2151⟩,⟨(R u121 Z2941 121),(R Z6976 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4447 u32 32) u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1447,Z5478,Z1447,Z1447⟩,⟨Z2350,Z6310,Z2350,Z2350⟩,⟨(R (R Z3261 u111 111) u128 128),Z7133,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3583,(R Z7441 u111 111),(R u65 Z32 65)⟩,⟨Z952,(R Z4790 u78 78),Z952,Z952⟩,⟨(R Z1762 u106 106),(R (R Z5636 u32 32) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2602,(R Z6606 u104 104),Z2602,Z2602⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3782,(R Z7751 u111 111),(R (R Z280 u78 78) u86 86)⟩,⟨Z1156,(R Z5087 u86 86),Z1156,Z1156⟩,⟨Z1959,(R Z5773 u106 106),Z1959,Z1959⟩,⟨(R u53 Z2760 53),Z6788,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4146 u86 86),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1337 u122 122),(R (R Z5343 u32 32) u96 96),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2215,Z6084,Z2215,Z2215⟩,⟨(R u57 Z3001 57),(R Z7028 u111 111),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z668,(R (R Z4468 u32 32) u96 96),Z668,Z668⟩,⟨Z1487,(R (R Z5514 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2366,Z6342,Z2366,Z2366⟩,⟨Z3335,Z7192,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3637,(R Z7483 u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z984 4),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1813,(R Z5663 u106 106),Z1813,Z1813⟩,⟨Z2666,(R Z6658 u104 104),Z2666,Z2666⟩⟩,⟨⟨Z334,Z3839,Z7792,Z334⟩,⟨Z1182,(R (R (R Z5124 u32 32) u86 86) u96 96),Z1182,Z1182⟩,⟨Z1990,Z5835,Z1990,Z1990⟩,⟨(R u53 Z2822 53),Z6840,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4336,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1373,Z5388,Z1373,Z1373⟩,⟨Z2267,(R Z6148 u104 104),Z2267,Z2267⟩,⟨Z3098,(R Z7065 u111 111),Z3098,Z3098⟩⟩,⟨⟨(R u79 Z743 79),Z4548,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1519,Z5565,Z1519,Z1519⟩,⟨Z2406,Z6416,Z2406,Z2406⟩,⟨Z3417,Z7297,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3694,Z7588,(R u68 Z166 68)⟩,⟨(R u53 Z1027 53),(R Z4847 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1848 68),Z5691,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2707,Z6727,Z2707,Z2707⟩⟩,⟨⟨(R u68 Z377 68),Z3880,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1253 57),Z5224,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2054 u56 56),Z5990,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R u120 (R Z2909 u104 104) 120) u128 128),(R (R Z6871 u104 104) u111 111),(R (R u120 (R Z2909 u104 104) 120) u128 128),(R (R u120 (R Z2909 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4428 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1417 u32 32),(R (R Z5436 u32 32) u96 96),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2299,Z6214,Z2299,Z2299⟩,⟨(R u64 Z3173 64),Z7097,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u79 Z793 79),Z4600,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u79 Z1591 79),(R (R Z5599 u32 32) u96 96),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u64 Z2462 64),Z6502,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3473,Z7348,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3550,Z7402,(R u1 Z18 1)⟩,⟨Z914,Z4726,Z914,Z914⟩,⟨Z1712,(R (R Z5622 u32 32) u96 96),Z1712,Z1712⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6556,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z218 65),Z3737,(R Z7694 u111 111),(R u65 Z218 65)⟩,⟨Z1102,(R Z4876 u78 78),Z1102,Z1102⟩,⟨(R u117 Z1917 117),Z5741,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2743 117),Z6769,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z453,(R (R Z4012 u78 78) u106 106),Z453,Z453⟩,⟨Z1311,Z5296,Z1311,Z1311⟩,⟨Z2161,Z6054,Z2161,Z2161⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z6994,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨Z656,(R (R Z4452 u32 32) u96 96),Z656,Z656⟩,⟨Z1470,Z5496,Z1470,Z1470⟩,⟨Z2354,Z6318,Z2354,Z2354⟩,⟨(R u64 Z3270 64),(R Z7142 u111 111),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3591,Z7449,(R u4 (R u1 Z37 1) 4)⟩,⟨Z961,(R (R (R Z4800 u32 32) u78 78) u96 96),Z961,Z961⟩,⟨Z1771,(R (R Z5641 u32 32) u96 96),Z1771,Z1771⟩,⟨(R Z2611 u122 122),Z6614,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R Z303 u15 15),Z3789,(R Z7760 u111 111),(R Z303 u15 15)⟩,⟨Z1161,(R Z5101 u86 86),Z1161,Z1161⟩,⟨(R Z1971 u104 104),(R Z5787 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6796,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z523,(R (R Z4202 u32 32) u96 96),Z523,Z523⟩,⟨Z1341,(R (R Z5347 u32 32) u96 96),Z1341,Z1341⟩,⟨(R (R Z2236 u111 111) u123 123),Z6106,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u57 Z3011 57),Z7042,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z672,Z4482,Z672,Z672⟩,⟨Z1497,(R (R Z5519 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2377,Z6362,Z2377,Z2377⟩,⟨Z3352,Z7238,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3675,Z7513,(R u4 Z153 4)⟩,⟨(R u4 Z990 4),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1817,(R Z5667 u106 106),Z1817,Z1817⟩,⟨(R u120 Z2693 120),(R Z6666 u104 104),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u4 Z341 4),Z3861,(R (R Z7805 u104 104) u111 111),(R u4 Z341 4)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5138 u86 86) u106 106),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2003,Z5855,Z2003,Z2003⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6845 u111 111),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u4 Z561 4),Z4364,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1390 u123 123),Z5406,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2275,(R Z6158 u111 111),Z2275,Z2275⟩,⟨(R (R Z3102 u122 122) u123 123),Z7071,(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R Z4558 u106 106),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5586,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2413,(R Z6428 u104 104),Z2413,Z2413⟩,⟨Z3425,Z7303,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3710,Z7597,(R u68 Z170 68)⟩,⟨(R u53 Z1036 53),(R Z4851 u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1860 68),(R Z5708 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2721 53),Z6736,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3884,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),(R (R Z5236 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2086 57),Z6002,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2916 57),Z6891,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z606,(R (R Z4433 u32 32) u96 96),Z606,Z606⟩,⟨Z1422,(R (R Z5441 u32 32) u96 96),Z1422,Z1422⟩,⟨Z2320,Z6242,Z2320,Z2320⟩,⟨(R (R Z3206 u122 122) u128 128),Z7108,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4612,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u79 Z1595 79),(R (R Z5603 u32 32) u96 96),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u64 Z2466 64),Z6517,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3498,(R Z7356 u104 104),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,Z7419,(R u65 Z23 65)⟩,⟨Z926,(R (R (R (R Z4755 u32 32) u78 78) u86 86) u96 96),Z926,Z926⟩,⟨Z1723,(R (R Z5626 u32 32) u96 96),Z1723,Z1723⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6562,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z242,Z3750,(R Z7727 u111 111),Z242⟩,⟨Z1137,(R Z4887 u78 78),Z1137,Z1137⟩,⟨Z1937,(R Z5753 u106 106),Z1937,Z1937⟩,⟨(R u117 Z2748 117),(R Z6776 u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z464,(R Z4032 u78 78),Z464,Z464⟩,⟨Z1316,Z5311,Z1316,Z1316⟩,⟨Z2194,Z6068,Z2194,Z2194⟩,⟨(R u57 Z2950 57),Z7002,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z660,(R (R Z4460 u32 32) u96 96),Z660,Z660⟩,⟨Z1474,Z5502,Z1474,Z1474⟩,⟨Z2358,(R Z6326 u104 104),Z2358,Z2358⟩,⟨(R u64 (R (R Z3289 u32 32) u56 56) 64),(R Z7155 u111 111),(R u64 (R (R Z3289 u32 32) u56 56) 64),(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3596,(R Z7458 u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨Z968,(R Z4812 u78 78),Z968,Z968⟩,⟨Z1793,(R (R Z5646 u32 32) u96 96),Z1793,Z1793⟩,⟨Z2639,(R Z6632 u104 104),Z2639,Z2639⟩⟩,⟨⟨Z310,Z3806,(R Z7773 u111 111),Z310⟩,⟨Z1169,(R (R (R Z5115 u32 32) u86 86) u96 96),Z1169,Z1169⟩,⟨Z1975,Z5795,Z1975,Z1975⟩,⟨(R u117 Z2785 117),Z6814,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u79 Z531 79),(R (R Z4264 u32 32) u96 96),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1352,Z5355,Z1352,Z1352⟩,⟨(R (R Z2241 u111 111) u123 123),Z6118,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u57 Z3015 57),Z7053,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z678,Z4518,Z678,Z678⟩,⟨Z1505,Z5531,Z1505,Z1505⟩,⟨(R (R Z2396 u78 78) u106 106),Z6370,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3359,Z7253,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3682,(R Z7528 u111 111),(R u4 Z158 4)⟩,⟨(R u68 Z1006 68),(R Z4838 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1827 4),Z5677,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2698 120),(R Z6680 u111 111),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u4 Z351 4),Z3868,(R Z7824 u111 111),(R u4 Z351 4)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5163 u86 86),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R Z2026 u104 104),Z5927,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u117 Z2846 117),(R Z6853 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4372 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1394,Z5416,Z1394,Z1394⟩,⟨Z2287,Z6178,Z2287,Z2287⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7077,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4564 u106 106),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1553,(R (R Z5590 u32 32) u96 96),Z1553,Z1553⟩,⟨(R Z2424 u15 15),Z6442,(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨Z3446,Z7322,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3716,(R Z7627 u111 111),(R u68 Z174 68)⟩,⟨(R u117 Z1064 117),(R (R Z4859 u78 78) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1879 53),(R Z5715 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2728 53),Z6741,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3889,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R (R Z5240 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2095 57),Z6014,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2921 57),Z6907,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4437 u32 32) u96 96),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1430,Z5453,Z1430,Z1430⟩,⟨Z2339,Z6278,Z2339,Z2339⟩,⟨(R u64 Z3216 64),(R Z7122 u104 104),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u65 Z854 65),Z4622,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u79 Z1599 79),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u64 Z2470 64),(R Z6524 u111 111),(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3505,Z7366,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,Z7435,(R u65 Z28 65)⟩,⟨Z941,(R Z4784 u78 78),Z941,Z941⟩,⟨Z1744,(R (R Z5631 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2576,Z6582,Z2576,Z2576⟩⟩,⟨⟨Z258,Z3763,Z7737,Z258⟩,⟨Z1151,(R Z4902 u78 78),Z1151,Z1151⟩,⟨Z1948,(R Z5766 u106 106),Z1948,Z1948⟩,⟨(R u117 Z2752 117),Z6783,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R Z4137 u32 32) u86 86) u96 96),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1326,Z5331,Z1326,Z1326⟩,⟨Z2207,Z6076,Z2207,Z2207⟩,⟨(R u57 Z2954 57),(R Z7010 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z664,(R (R Z4464 u32 32) u96 96),Z664,Z664⟩,⟨Z1479,(R (R Z5510 u32 32) u96 96),Z1479,Z1479⟩,⟨Z2362,Z6334,Z2362,Z2362⟩,⟨Z3321,(R Z7167 u111 111),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3613,(R Z7475 u104 104),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z976 4),(R Z4818 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1802,(R Z5653 u106 106),Z1802,Z1802⟩,⟨(R Z2660 u123 123),(R Z6642 u111 111),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u79 Z321 79),Z3830,(R Z7783 u104 104),(R u79 Z321 79)⟩,⟨Z1178,(R (R (R Z5119 u32 32) u86 86) u96 96),Z1178,Z1178⟩,⟨Z1982,Z5809,Z1982,Z1982⟩,⟨(R u53 Z2818 53),Z6830,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z543,(R (R Z4317 u32 32) u96 96),Z543,Z543⟩,⟨Z1360,(R Z5375 u106 106),Z1360,Z1360⟩,⟨Z2246,Z6132,Z2246,Z2246⟩,⟨(R u64 Z3070 64),Z7058,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u79 Z736 79),Z4528,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1509,(R Z5545 u106 106),Z1509,Z1509⟩,⟨(R (R Z2400 u78 78) u106 106),Z6406,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3385,(R Z7287 u111 111),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3689,(R Z7561 u111 111),(R u68 Z162 68)⟩,⟨(R u68 Z1013 68),(R Z4842 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1834 4),Z5682,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2703 120),Z6694,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u68 Z365 68),Z3876,(R (R Z7837 u104 104) u111 111),(R u68 Z365 68)⟩,⟨(R u57 Z1244 57),(R (R Z5209 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2031,Z5966,Z2031,Z2031⟩,⟨(R u120 Z2898 120),Z6861,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4422 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1403,(R (R Z5432 u32 32) u96 96),Z1403,Z1403⟩,⟨(R Z2292 u106 106),Z6202,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7085,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4592,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1571,(R (R Z5595 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2456,(R Z6470 u104 104),Z2456,Z2456⟩,⟨Z3469,Z7339,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3722,(R Z7649 u111 111),(R u1 Z186 1)⟩,⟨(R Z1070 u86 86),(R (R Z4865 u78 78) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u117 Z1900 117),Z5722,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2735 53),Z6746,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3987 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,(R (R Z5245 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u121 Z2126 121),Z6022,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2928 57),Z6935,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z640 79),(R (R Z4443 u32 32) u96 96),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R Z1442 u96 96),(R Z5471 u106 106),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2346,Z6298,Z2346,Z2346⟩,⟨Z3237,Z7128,Z3237,Z3237⟩⟩,⟨⟨Z875,Z4652,Z875,Z875⟩,⟨Z1680,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1680,Z1680⟩,⟨(R u64 Z2474 64),Z6542,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3534,(R Z7384 u104 104),Z3534,Z3534⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36850 ok36850)
