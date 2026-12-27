import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s16645 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 102263037886522) (lf 155653) (lf 155653)) (node (lf 103915460010125) (lf 118759604551736) (lf 103915460010125) (lf 103915460010125)) (lf 52232775721031) (lf 3359083)) (node (node (lf 918828891648401540) (lf 113255738163278) (lf 918828891648401540) (lf 918828891648401540)) (lf 66524816023605) (lf 57731139018789) (lf 8053587973)) (node (node (lf 6107127827) (lf 8117261023746805940236) (lf 6107127827) (lf 6107127827)) (lf 4362592317) (lf 16040714415) (lf 783720897457799212)) (node (node (lf 88255274414891845003001860) (lf 6936669408524805292054) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 100344237589254090412032012) (lf 3178785) (lf 1026916379263762478))) (node (node (node (lf 106501) (lf 113256543404096) (lf 106501) (lf 106501)) (node (lf 97318524510351) (lf 8560226106682844512324) (lf 97318524510351) (lf 97318524510351)) (lf 104576584825608357357895706) (lf 3424633)) (node (node (lf 401425) (lf 8456454230) (lf 401425) (lf 401425)) (lf 104466222637210) (lf 66528037642341) (lf 9060728928)) (node (node (lf 761877) (lf 122055186694156) (lf 761877) (lf 761877)) (lf 97926681079912863791333380) (lf 8389566517) (lf 94563771875372)) (node (node (lf 3825541159) (lf 91269800181786) (lf 3825541159) (lf 3825541159)) (lf 8117504253868195217548) (lf 3522869) (lf 98961818386484))) (node (node (node (lf 598057) (lf 138546787336256) (lf 598057) (lf 598057)) (node (lf 91880723694654925561987088) (lf 127557845188696) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 53332690034775) (lf 3506559)) (node (node (lf 3556974613) (lf 8456634458) (lf 3556974613) (lf 3556974613)) (lf 4362575917) (lf 1941707) (lf 837756398552432670)) (node (node (lf 6375858207) (lf 96766553096206) (lf 6375858207) (lf 6375858207)) (lf 5436416071) (lf 16980476124) (lf 94566456442924)) (node (node (lf 15637881001) (lf 127553684439066) (lf 15637881001) (lf 15637881001)) (lf 122609573945487) (lf 3195205) (lf 98964502954036))) (node (node (node (lf 1812062219) (lf 8456552512) (lf 1812062219) (lf 1812062219)) (lf 103916265447573) (lf 69825364418639) (lf 95666571837486)) (node (node (lf 5972893719) (lf 11811971120) (lf 5972893719) (lf 5972893719)) (lf 35738356244511) (lf 16980484325) (lf 86867459096606)) (node (node (lf 999903581552459926) (lf 6493947549655459119124) (lf 999903581552459926) (lf 999903581552459926)) (lf 14564335817) (lf 3293449) (lf 95663283503150)) (node (node (lf 26941055082509) (lf 8117396151526836600880) (lf 26941055082509) (lf 26941055082509)) (lf 101553901283135817486237712) (lf 3277145) (lf 102263037624378)))) (node (node (node (node (lf 286739) (lf 1135009369135480890) (lf 286739) (lf 286739)) (node (lf 8707709976289488486564) (lf 104466221613116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12617996333166656897094) (lf 3539307)) (node (node (lf 81605370723245044590043142) (lf 113256140849230) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (lf 12416622761) (lf 129757943210180) (lf 8456241157)) (node (node (lf 102815008776331) (lf 90169349013516) (lf 102815008776331) (lf 102815008776331)) (lf 35738222010417) (lf 13577312605488510795824) (lf 783720899605282860)) (node (node (lf 125906229502117) (lf 96767089967126) (lf 125906229502117) (lf 125906229502117)) (lf 121510062301387) (lf 3227941) (lf 95665968119854))) (node (node (node (lf 1155205) (lf 113258154016832) (lf 1155205) (lf 1155205)) (node (lf 131403519221903) (lf 8191327255104513048646) (lf 131403519221903) (lf 131403519221903)) (lf 53332555817037) (lf 3375485)) (node (node (lf 11879456911) (lf 8053850198) (lf 11879456911) (lf 11879456911)) (lf 1548349) (lf 15638003880) (lf 7527046288075924013086)) (node (node (lf 4093812749) (lf 81373390077966) (lf 4093812749) (lf 4093812749)) (lf 13758963909) (lf 1693419988130267192) (lf 94566053576748)) (node (node (lf 7046766629) (lf 96767358402586) (lf 7046766629) (lf 7046766629)) (lf 8707854109071898083468) (lf 3277113) (lf 98964100087860))) (node (node (node (lf 1384583) (lf 7516979264) (lf 1384583) (lf 1384583)) (lf 797232803100295312) (lf 53332690001999) (lf 810734803405406238)) (node (node (lf 810731505810817156) (lf 125352782102624) (lf 810731505810817156) (lf 810731505810817156)) (lf 8389107765) (lf 1663147) (lf 918821190502973470)) (node (node (lf 52228882882575) (lf 8191210130727875624974) (lf 52228882882575) (lf 52228882882575)) (lf 5973286981) (lf 1720444884832075870) (lf 94566456492076)) (node (node (lf 3959808043) (lf 96768029491236) (lf 3959808043) (lf 3959808043)) (lf 131406606491791) (lf 3342661) (lf 1135006070466150452))) (node (node (node (lf 13624254603) (lf 138546787582016) (lf 13624254603) (lf 13624254603)) (lf 103366442524820) (lf 1826974) (lf 113254932676613)) (node (node (lf 466969) (lf 7674485122781442850828) (lf 466969) (lf 466969)) (lf 69823350956063) (lf 16980484269) (lf 86867861782558)) (node (node (lf 794655) (lf 84672327663636) (lf 794655) (lf 794655)) (lf 5302231115) (lf 3293455) (lf 95665028333614)) (node (node (lf 90673421238059478307651596) (lf 103365904662576) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 114912791199888) (lf 3440987) (lf 102261024538682)))) (node (node (node (node (lf 1138823) (lf 112156629106752) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488437388) (lf 118759872987196) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 66526963769431) (lf 3441009)) (node (node (lf 7600842263877932630150) (lf 113257214640206) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 94905178124558541550665770) (lf 57731273252903) (lf 6443155461)) (node (node (lf 102265185853578) (lf 96766418878476) (lf 102265185853578) (lf 102265185853578)) (lf 11806208975238779568176) (lf 958515) (lf 810742495222071340)) (node (node (lf 1368103) (lf 7674737329858134196246) (lf 1368103) (lf 1368103)) (lf 114912724033677) (lf 3309863) (lf 95665028644910))) (node (node (node (lf 122887) (lf 8053768256) (lf 122887) (lf 122887)) (node (lf 8781505959783715618958) (lf 8191327260602071187536) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 6241869901) (lf 3473789)) (node (node (lf 14027202705) (lf 8456699990) (lf 14027202705) (lf 14027202705)) (lf 68723839311931) (lf 892971) (lf 6862972508620426952734)) (node (node (lf 2080595983) (lf 6936669404126758780942) (lf 2080595983) (lf 2080595983)) (lf 56630687899719) (lf 1007707) (lf 918828889500385324)) (node (node (lf 11342766245) (lf 8191201130125690634266) (lf 11342766245) (lf 11342766245)) (lf 52232238784527) (lf 3440955) (lf 927840486801653812))) (node (node (node (lf 1253521) (lf 125351171489856) (lf 1253521) (lf 1253521)) (lf 97318457376912) (lf 53332689936415) (lf 86870479077406)) (node (node (lf 10256777031044749778950) (lf 8456552544) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 139100906021037) (lf 8389533805) (lf 86868935311390)) (node (node (lf 105014032031887) (lf 114358739402766) (lf 105014032031887) (lf 105014032031887)) (lf 7047159881) (lf 14093884496544365527102) (lf 810743596478529582)) (node (node (lf 11611234443) (lf 7969876235535350530084) (lf 11611234443) (lf 11611234443)) (lf 8781650092566125265038) (lf 3408207) (lf 918836583665762362))) (node (node (node (lf 7453250302387237781643) (lf 112156629221452) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1564857) (lf 6510338137) (lf 6040322053)) (node (node (lf 12416393367) (lf 6936642381429482881036) (lf 12416393367) (lf 12416393367)) (lf 69823216607263) (lf 8523751535) (lf 86868264484894)) (node (node (lf 10625756967207314849808) (lf 103364025614356) (lf 10625756967207314849808) (lf 10625756967207314849808)) (lf 13893214411) (lf 3227925) (lf 918829987535618094)) (node (node (lf 103915460059301) (lf 114361021104176) (lf 103915460059301) (lf 103915460059301)) (lf 14832836805) (lf 3318163) (lf 102261024571450)))) (node (node (node (node (lf 1335435) (lf 112158642372672) (lf 1335435) (lf 1335435)) (node (lf 34637904994319) (lf 120959030493246) (lf 34637904994319) (lf 34637904994319)) (lf 12691792317210438467608) (lf 3424627)) (node (node (lf 5435957263) (lf 6443188310) (lf 5435957263) (lf 5435957263)) (lf 94905178124557991190806554) (lf 1908841) (lf 9060614234)) (node (node (lf 499739) (lf 107761535320076) (lf 499739) (lf 499739)) (lf 111063963566275) (lf 8389599349) (lf 837764095133827116)) (node (node (lf 783718705347707014) (lf 120956346138646) (lf 783718705347707014) (lf 783718705347707014)) (lf 130306960629957) (lf 3457327) (lf 837768493180338228))) (node (node (node (lf 1171591) (lf 125351037190208) (lf 1171591) (lf 1171591)) (node (lf 62125695688749) (lf 122059750096976) (lf 62125695688749) (lf 62125695688749)) (lf 8389369933) (lf 3383707)) (node (node (lf 10134659219) (lf 7516979290) (lf 10134659219) (lf 10134659219)) (lf 8389107771) (lf 811051) (lf 810734798640676894)) (node (node (lf 4228112407) (lf 90169483231246) (lf 4228112407) (lf 4228112407)) (lf 927851487757353094) (lf 14020088513050675216444) (lf 94566456410156)) (node (node (lf 12416524453) (lf 114359544709146) (lf 12416524453) (lf 12416524453)) (lf 122609573945543) (lf 3350935) (lf 98964502921268))) (node (node (node (lf 1646745) (lf 125352782102592) (lf 1646745) (lf 1646745)) (lf 33538930286613) (lf 52232909938719) (lf 86870479323166)) (node (node (lf 1253401) (lf 138546787582048) (lf 1253401) (lf 1253401)) (lf 138551150198956) (lf 7315693613) (lf 918821191845249054)) (node (node (lf 122608365592727) (lf 122055320911886) (lf 122608365592727) (lf 122608365592727)) (lf 15638012103) (lf 3178761) (lf 837765194645454894)) (node (node (lf 12550758563) (lf 103365233573926) (lf 12550758563) (lf 12550758563)) (lf 62127843434573) (lf 3342673) (lf 102261427011642))) (node (node (node (lf 112711552868493) (lf 112158239883340) (lf 112711552868493) (lf 112711552868493)) (lf 1564823) (lf 6510288977) (lf 9060483136)) (node (node (lf 14564139161) (lf 81373255860236) (lf 14564139161) (lf 14564139161)) (lf 12819226783) (lf 7449927759) (lf 86869875097630)) (node (node (lf 1351717) (lf 118757188632596) (lf 1351717) (lf 1351717)) (lf 13893197963) (lf 3277079) (lf 95665028513838)) (node (node (lf 97318390243469) (lf 127555160834096) (lf 97318390243469) (lf 97318390243469)) (lf 14765719748) (lf 3391845) (lf 102261427273786))))) (node (node (node (node (node (lf 286727) (lf 1135009369001164858) (lf 286727) (lf 286727)) (node (lf 130304812884133) (lf 120958627840056) (lf 130304812884133) (lf 130304812884133)) (lf 52232775720983) (lf 3391851)) (node (node (lf 1171471) (lf 113256140816462) (lf 1171471) (lf 1171471)) (lf 11511056563710483300376) (lf 107598678076773038304280612) (lf 8053587975)) (node (node (lf 6107389979) (lf 8191048000041778364428) (lf 6107389979) (lf 6107389979)) (lf 35738356228145) (lf 62129454063665) (lf 7527055302971760164908)) (node (node (lf 99517413499043) (lf 8191048005539336503318) (lf 99517413499043) (lf 99517413499043)) (lf 100344827939109294114947084) (lf 3244321) (lf 95665028595758))) (node (node (node (lf 172037) (lf 113257214492736) (lf 172037) (lf 172037)) (node (lf 131403519221927) (lf 8560262135479863541828) (lf 131403519221927) (lf 131403519221927)) (lf 104576584816600607743361050) (lf 3449251)) (node (node (lf 663569) (lf 125351037239382) (lf 663569) (lf 663569)) (lf 855787295844155546) (lf 62129454227529) (lf 9060728944)) (node (node (lf 499725) (lf 127552744914956) (lf 499725) (lf 499725)) (lf 13758931139) (lf 7852564533) (lf 94564040310828)) (node (node (lf 7046766631) (lf 6789194537325686030362) (lf 7046766631) (lf 7046766631)) (lf 8707800064226900869260) (lf 3178809) (lf 98962086821940))) (node (node (node (lf 79791760605869320014184452) (lf 8456454208) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91882494582086001678942224) (lf 122060555403356) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 53332690034767) (lf 3539327)) (node (node (lf 10182836929063844724740) (lf 138546921832538) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 68723839311917) (lf 1941675) (lf 837756399626174494)) (node (node (lf 17044242358287) (lf 101164599672846) (lf 17044242358287) (lf 17044242358287)) (lf 5973286983) (lf 16980476092) (lf 94565516967980)) (node (node (lf 1400875) (lf 91270471270436) (lf 1400875) (lf 1400875)) (lf 122609439694991) (lf 3227973) (lf 98962892390452))) (node (node (node (lf 9597722763) (lf 8053981248) (lf 9597722763) (lf 9597722763)) (lf 101716973625493) (lf 69825364418591) (lf 95666572230702)) (node (node (lf 204821) (lf 12617277500) (lf 204821) (lf 204821)) (lf 69823350956091) (lf 15906676941) (lf 86867861749790)) (node (node (lf 999903581552459918) (lf 6936669407425293664276) (lf 999903581552459918) (lf 999903581552459918)) (lf 15638077641) (lf 3326217) (lf 95663551938606)) (node (node (lf 33538124849165) (lf 101166881374256) (lf 33538124849165) (lf 33538124849165)) (lf 114912791199944) (lf 3342681) (lf 918836585008037946)))) (node (node (node (node (lf 548883) (lf 927853678659469376) (lf 548883) (lf 548883)) (node (lf 8707655931444491223180) (lf 107764756545596) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 12617996333166656897046) (lf 3285391)) (node (node (lf 113811198828687) (lf 113257214591054) (lf 113811198828687) (lf 113811198828687)) (lf 12416622745) (lf 129757943210148) (lf 8456241159)) (node (node (lf 837756402512576650) (lf 91268860657676) (lf 837756402512576650) (lf 837756402512576650)) (lf 4362575929) (lf 13577312605488242360368) (lf 783720901215895596)) (node (node (lf 6641602578041397330052) (lf 8117396137233185439766) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 114912724082829) (lf 3309861) (lf 1026916379398012974))) (node (node (node (lf 1220741) (lf 6040502336) (lf 1220741) (lf 1220741)) (node (lf 105015105904807) (lf 120959567364166) (lf 105015105904807) (lf 105015105904807)) (lf 68725987057755) (lf 3391869)) (node (node (lf 14026940559) (lf 138546787385430) (lf 14026940559) (lf 14026940559)) (lf 35738222026805) (lf 128108407095464) (lf 774706003366477854)) (node (node (lf 10478164998019837231116) (lf 5682272792713718054926) (lf 10478164998019837231116) (lf 10478164998019837231116)) (lf 15369609413) (lf 1693419988130136120) (lf 1135001672419377196)) (node (node (lf 3825606697) (lf 6936804518712649908250) (lf 3825606697) (lf 3825606697)) (lf 1695823) (lf 3309881) (lf 1135006070465888308))) (node (node (node (lf 1646727) (lf 8053850176) (lf 1646727) (lf 1646727)) (lf 97318457409704) (lf 69825498701911) (lf 837756401169678366)) (node (node (lf 10256524826167014998022) (lf 7517028448) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 8389107757) (lf 130857723052202) (lf 86867190480926)) (node (node (lf 87421577519247) (lf 104463134605326) (lf 87421577519247) (lf 87421577519247)) (lf 7047028805) (lf 1720444884832075838) (lf 1135001672419770412)) (node (node (lf 11745468587) (lf 8117396144929766834212) (lf 11745468587) (lf 11745468587)) (lf 8191291231262545068174) (lf 3162439) (lf 98964503003188))) (node (node (node (lf 10403045515) (lf 8456699968) (lf 10403045515) (lf 10403045515)) (lf 101167217803412) (lf 14966964382) (lf 113254932676615)) (node (node (lf 729113) (lf 78074720927756) (lf 729113) (lf 729113)) (lf 34638576082975) (lf 15906480301) (lf 86868935524382)) (node (node (lf 794649) (lf 8117360107336654782484) (lf 794649) (lf 794649)) (lf 6107537483) (lf 3326223) (lf 95665565204526)) (node (node (lf 90673421238057828838834188) (lf 104465416306736) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 114912791167120) (lf 3473755) (lf 102262098280506)))) (node (node (node (node (lf 1204359) (lf 1026932871938015296) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 120958896275516) (lf 1433647) (lf 1433647)) (lf 53332287348761) (lf 3457393)) (node (node (lf 1140973581) (lf 113257751511118) (lf 1140973581) (lf 1140973581)) (lf 94905178124558541550665754) (lf 13208364209916567371846) (lf 6443155463)) (node (node (lf 102264984453258) (lf 101164465455116) (lf 102264984453258) (lf 102264984453258)) (lf 1597507) (lf 811059) (lf 810742497369554988)) (node (node (lf 10846892702916925472774) (lf 7969885235038023893014) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 130306960662733) (lf 3375405) (lf 95665565515822))) (node (node (node (lf 188423) (lf 138546787303488) (lf 188423) (lf 188423)) (node (lf 8781505959233624260750) (lf 8560262142076933308496) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 8389369947) (lf 3506557)) (node (node (lf 1204243) (lf 138546921832534) (lf 1204243) (lf 1204243)) (lf 4094124085) (lf 909387) (lf 783713200876404766)) (node (node (lf 4228112411) (lf 7010456380421731205134) (lf 4228112411) (lf 4228112411)) (lf 56630687948871) (lf 1007675) (lf 94564040491052)) (node (node (lf 11879653543) (lf 103364428267546) (lf 11879653543) (lf 11879653543)) (lf 52232104501263) (lf 3473723) (lf 98962087002164))) (node (node (node (lf 1384593) (lf 125351842578496) (lf 1384593) (lf 1384593)) (lf 97318323159184) (lf 69825498701855) (lf 86870479208478)) (node (node (lf 10256777031044682629126) (lf 8053981280) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 139100905971885) (lf 7584194637) (lf 86869472182302)) (node (node (lf 122606218076303) (lf 8191327224318187470862) (lf 122606218076303) (lf 122606218076303)) (lf 13490512069) (lf 3416479) (lf 810743596881182766)) (node (node (lf 11745452195) (lf 120957285662756) (lf 11745452195) (lf 11745452195)) (lf 8781650092016033906830) (lf 3457359) (lf 102260353269818))) (node (node (node (lf 1155085) (lf 1135019264605634636) (lf 1155085) (lf 1155085)) (lf 1515687) (lf 6510338129) (lf 6040322055)) (node (node (lf 14563877015) (lf 7231790286609372577804) (lf 14563877015) (lf 14563877015)) (lf 12819325103) (lf 7584211023) (lf 86868935573534)) (node (node (lf 2617548835) (lf 104463537258516) (lf 2617548835) (lf 2617548835)) (lf 13758980291) (lf 3162391) (lf 918829987938271278)) (node (node (lf 95119232770189) (lf 118759067680816) (lf 95119232770189) (lf 95119232770189)) (lf 14832836757) (lf 3375457) (lf 102262098313274)))) (node (node (node (node (lf 1597579) (lf 113255469662272) (lf 1597579) (lf 1597579)) (node (lf 34637770711055) (lf 122058542137406) (lf 34637770711055) (lf 34637770711055)) (lf 14564262040) (lf 3252619)) (node (node (lf 139277) (lf 7516930134) (lf 139277) (lf 139277)) (lf 105016045559963) (lf 62129454243941) (lf 138547525812314)) (node (node (lf 761883) (lf 114358605185036) (lf 761883) (lf 761883)) (lf 1613893) (lf 8121131109) (lf 837764096207568940)) (node (node (lf 1384489) (lf 122055857782806) (lf 1384489) (lf 1384489)) (lf 121509793800333) (lf 3244337) (lf 837768494254080052))) (node (node (node (lf 1237127) (lf 6845841472) (lf 1237127) (lf 1237127)) (node (lf 62126769446959) (lf 127557308317776) (lf 62126769446959) (lf 62126769446959)) (lf 16980353229) (lf 3408255)) (node (node (lf 10403094675) (lf 8053850202) (lf 10403094675) (lf 10403094675)) (lf 35738221977645) (lf 614443) (lf 810734800788160542)) (node (node (lf 6375596055) (lf 91268994875406) (lf 6375596055) (lf 6375596055)) (lf 113263121064070) (lf 14020088513050138345532) (lf 94564443177004)) (node (node (lf 15637749925) (lf 118757591285786) (lf 15637749925) (lf 15637749925)) (lf 131405666967751) (lf 3375425) (lf 98962489688116))) (node (node (node (lf 1646761) (lf 7517028416) (lf 1646761) (lf 1646761)) (lf 31339638464533) (lf 69825364451407) (lf 783720902222528556)) (node (node (lf 1677910037) (lf 8456700000) (lf 1677910037) (lf 1677910037)) (lf 138551150149804) (lf 8389501005) (lf 927828390697353246)) (node (node (lf 122608365592719) (lf 127552879132686) (lf 122608365592719) (lf 122608365592719)) (lf 14027399365) (lf 3211529) (lf 837765195719196718)) (node (node (lf 12550758539) (lf 104464745218086) (lf 12550758539) (lf 12550758539)) (lf 62128917192783) (lf 3424599) (lf 102262098100282))) (node (node (node (lf 774698310208405636) (lf 1135019264605683788) (lf 774698310208405636) (lf 774698310208405636)) (lf 1368215) (lf 12986944728738600517712) (lf 7516717061)) (node (node (lf 1269787) (lf 82472767504396) (lf 1269787) (lf 1269787)) (lf 105015844126878) (lf 7449927727) (lf 1026907583976079390)) (node (node (lf 55528894341157) (lf 120956211920916) (lf 55528894341157) (lf 55528894341157)) (lf 1679437) (lf 3293463) (lf 95663954804782)) (node (node (lf 103915728511117) (lf 103366441533496) (lf 103915728511117) (lf 103915728511117)) (lf 14765719700) (lf 3457381) (lf 102262098362426))))) (node (node (node (node (node (lf 155659) (lf 102263038017594) (lf 155659) (lf 155659)) (node (lf 130304812884109) (lf 122058139484216) (lf 130304812884109) (lf 130304812884109)) (lf 48934106488855) (lf 3441003)) (node (node (lf 81604190059559036492267526) (lf 113257214558286) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 11511308769138242289688) (lf 107598678076771388835266596) (lf 138546787123205)) (node (node (lf 50031738740763) (lf 84671790792716) (lf 50031738740763) (lf 50031738740763)) (lf 4362592313) (lf 13577312605488510992464) (lf 783720898934194220)) (node (node (lf 125906229436579) (lf 84672461881366) (lf 125906229436579) (lf 125906229436579)) (lf 100344827939107644646129676) (lf 3277089) (lf 95665565466670))) (node (node (node (lf 303109) (lf 113257751363648) (lf 303109) (lf 303109)) (node (lf 105015240155279) (lf 127556503011396) (lf 105015240155279) (lf 105015240155279)) (lf 104576584825607806998102042) (lf 3187075)) (node (node (lf 5436219409) (lf 6845890646) (lf 5436219409) (lf 5436219409)) (lf 103366643761306) (lf 15638233288) (lf 138547525828732)) (node (node (lf 761869) (lf 6789068429939049660430) (lf 761869) (lf 761869)) (lf 125907840311491) (lf 66527500640313) (lf 94564442964012)) (node (node (lf 3288670245) (lf 6936768489915630878746) (lf 3288670245) (lf 3288670245)) (lf 8707854109071898132620) (lf 3211577) (lf 98962489475124))) (node (node (node (lf 1187975) (lf 125351037239360) (lf 1187975) (lf 1187975)) (node (lf 91882494649641645491159056) (lf 127558247841886) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 69825498701915) (lf 774706006386376734)) (node (node (lf 12147925139) (lf 125351171489888) (lf 12147925139) (lf 12147925139)) (lf 8389140541) (lf 1958091) (lf 9297996769550045495326)) (node (node (lf 34636696870935) (lf 7674692289463813898254) (lf 34636696870935) (lf 34636696870935)) (lf 7047028807) (lf 16980345020) (lf 94566053838892)) (node (node (lf 3154485291) (lf 8117360116132747804708) (lf 3154485291) (lf 3154485291)) (lf 131406606491847) (lf 3260741) (lf 98963563479092))) (node (node (node (lf 10403029131) (lf 138546787516480) (lf 10403029131) (lf 10403029131)) (lf 103915996881045) (lf 69825364353055) (lf 102263641866298)) (node (node (lf 3825410069) (lf 6493893502061884063756) (lf 3825410069) (lf 3825410069)) (lf 35738356146207) (lf 15906676909) (lf 86868935491614)) (node (node (lf 999903581552427150) (lf 8117261028144852451348) (lf 999903581552427150) (lf 999903581552427150)) (lf 15638143177) (lf 3162383) (lf 95663954591790)) (node (node (lf 90671650296583557193433100) (lf 7010609521500759752752) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 941365585509941392) (lf 3359067) (lf 927843785336537146)))) (node (node (node (node (lf 1138821) (lf 112155958018112) (lf 1138821) (lf 1138821)) (node (lf 8707709976289488486540) (lf 108864268189756) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1777753) (lf 3375473)) (node (node (lf 6420178585566483398790) (lf 1135020364117262414) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 101716906541208) (lf 127558718357668) (lf 113258758062158)) (node (node (lf 86871821664394) (lf 6936768482219049484300) (lf 86871821664394) (lf 86871821664394)) (lf 4362575921) (lf 13577312604388730732592) (lf 9297942734051098345516)) (node (node (lf 8412490009117514285188) (lf 103364159832086) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 121509793849485) (lf 3227943) (lf 1026916380069101614))) (node (node (node (lf 1351813) (lf 6443155520) (lf 1351813) (lf 1351813)) (node (lf 7010555477762724118670) (lf 122059079008326) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 6510321755) (lf 3416479)) (node (node (lf 11879456909) (lf 8456503382) (lf 11879456909) (lf 11879456909)) (lf 35738222026797) (lf 909421) (lf 774706003769131038)) (node (node (lf 1302559) (lf 8191029986742780477454) (lf 1302559) (lf 1302559)) (lf 8412634141899923931268) (lf 1024123) (lf 94566456229932)) (node (node (lf 7046832169) (lf 101165404979226) (lf 7046832169) (lf 7046832169)) (lf 52232238784583) (lf 3359035) (lf 98964502741044))) (node (node (node (lf 1253509) (lf 138546787385408) (lf 1253509) (lf 1253509)) (lf 797232803100295312) (lf 53332690001951) (lf 86870478815262)) (node (node (lf 84023517438318590189256710) (lf 8053899360) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103916399665325) (lf 1941613) (lf 86867458916382)) (node (node (lf 105014032031895) (lf 107761669537806) (lf 105014032031895) (lf 105014032031895)) (lf 5973352521) (lf 1720444884831944766) (lf 94566456623148)) (node (node (lf 11611234467) (lf 103365099356196) (lf 11611234467) (lf 11611234467)) (lf 8781587041621250719886) (lf 3342663) (lf 98963563528244))) (node (node (node (lf 11476885643) (lf 138546921832512) (lf 11476885643) (lf 11476885643)) (lf 103366241058964) (lf 6510338141) (lf 113258757996608)) (node (node (lf 5973155865) (lf 5682263784414951669772) (lf 5973155865) (lf 5973155865)) (lf 69823216705583) (lf 1957999) (lf 1134993975838195742)) (node (node (lf 794641) (lf 96766955749396) (lf 794641) (lf 794641)) (lf 6107553867) (lf 3178773) (lf 1135002771931004974)) (node (node (lf 90673421238059478307602444) (lf 107763951239216) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 114912656949392) (lf 3490139) (lf 102262635151418)))) (node (node (node (node (lf 1335431) (lf 112157702848576) (lf 1335431) (lf 1335431)) (node (lf 34637904994343) (lf 122058407919676) (lf 34637904994343) (lf 34637904994343)) (lf 66526426882121) (lf 3482023)) (node (node (lf 139279) (lf 1135020364117311566) (lf 139279) (lf 139279)) (lf 94905178124558541550600218) (lf 13208364209916567371814) (lf 9060728918)) (node (node (lf 221205) (lf 103363488743436) (lf 221205) (lf 221205)) (lf 4765294659) (lf 679987) (lf 837764092986343468)) (node (node (lf 88859811084653856798556166) (lf 8191246163922941165590) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 121510062301325) (lf 3457325) (lf 1135002771931398190))) (node (node (node (lf 319495) (lf 8456421440) (lf 319495) (lf 319495)) (node (lf 1450033) (lf 118761215164496) (lf 1450033) (lf 1450033)) (lf 6510321741) (lf 3539325)) (node (node (lf 1543675923) (lf 125351037239386) (lf 1543675923) (lf 1543675923)) (lf 68723570860085) (lf 909355) (lf 783713204097630238)) (node (node (lf 6375596059) (lf 8191048001141289992206) (lf 6375596059) (lf 6375596059)) (lf 98530627489893313900199942) (lf 14020088513050675347548) (lf 94564443144236)) (node (node (lf 12416524455) (lf 8191210137324945391642) (lf 12416524455) (lf 12416524455)) (lf 100949364644900102929465414) (lf 3506491) (lf 98962489655348))) (node (node (node (lf 1646737) (lf 125352379449408) (lf 1646737) (lf 1646737)) (lf 3959857203) (lf 52232909938767) (lf 1134993976576671774)) (node (node (lf 10671546515) (lf 138546787516512) (lf 10671546515) (lf 10671546515)) (lf 103916332548268) (lf 7584194605) (lf 1134993975837982750)) (node (node (lf 122608365592731) (lf 118756785979406) (lf 122608365592731) (lf 122608365592731)) (lf 14027399367) (lf 3514795) (lf 837765192497971246)) (node (node (lf 12550791339) (lf 127554355527716) (lf 12550791339) (lf 12550791339)) (lf 1712209) (lf 3178833) (lf 102260621705274))) (node (node (node (lf 5167751181) (lf 1026932871938179148) (lf 5167751181) (lf 5167751181)) (lf 1515671) (lf 6510321753) (lf 6442975237)) (node (node (lf 12416393365) (lf 8117234002149041668108) (lf 12416393365) (lf 12416393365)) (lf 12819325087) (lf 7584210991) (lf 86869472444446)) (node (node (lf 11208532131) (lf 107762072190996) (lf 11208532131) (lf 11208532131)) (lf 13758980235) (lf 3211543) (lf 918829989012013102)) (node (node (lf 103915460059277) (lf 120958090969136) (lf 103915460059277) (lf 103915460059277)) (lf 14564237461) (lf 3490145) (lf 1135009369000984634)))) (node (node (node (node (lf 1335443) (lf 113255738097728) (lf 1335443) (lf 1335443)) (node (lf 91277957880799342247591950) (lf 127556100358206) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 104576584825608357357961290) (lf 3375481)) (node (node (lf 3288473613) (lf 8053801046) (lf 3288473613) (lf 3288473613)) (lf 103916399583387) (lf 66527500755045) (lf 8456503301)) (node (node (lf 172045) (lf 118756651761676) (lf 172045) (lf 172045)) (lf 55530505183301) (lf 8121131061) (lf 9297996777246626889772)) (node (node (lf 2751782949) (lf 127553416003606) (lf 2751782949) (lf 2751782949)) (lf 130306960629901) (lf 3260721) (lf 918833285130879028))) (node (node (node (lf 1368199) (lf 7516930112) (lf 1368199) (lf 1368199)) (node (lf 62126769446957) (lf 120960775323736) (lf 62126769446957) (lf 62126769446957)) (lf 16913244364) (lf 3441023)) (node (node (lf 10403111059) (lf 138546787385434) (lf 10403111059) (lf 10403111059)) (lf 4362575925) (lf 109412288176133264657432618) (lf 810734801861902366)) (node (node (lf 4228112399) (lf 7674638246268285353998) (lf 4228112399) (lf 4228112399)) (lf 1646665) (lf 114852565098911132447113276) (lf 94565516918828)) (node (node (lf 12416589993) (lf 120956614574106) (lf 12416589993) (lf 12416589993)) (lf 114912858267791) (lf 3547567) (lf 98963563429940))) (node (node (node (lf 7379454317793767374980) (lf 8053899328) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 93091568025196665124454420) (lf 52232909873183) (lf 94567060209708)) (node (node (lf 204823) (lf 138546921832544) (lf 204823) (lf 204823)) (lf 1564735) (lf 8389500973) (lf 927828391100006430)) (node (node (lf 855771350710796430) (lf 6789077440436839301140) (lf 855771350710796430) (lf 855771350710796430)) (lf 14564270277) (lf 3227913) (lf 837765196658720814)) (node (node (lf 6862972516324592599178) (lf 120957419880486) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 62128917192781) (lf 3178841) (lf 102262634971194))) (node (node (node (lf 918813498284261508) (lf 112158642536524) (lf 918813498284261508) (lf 918813498284261508)) (lf 104465954029718) (lf 827491) (lf 7516717063)) (node (node (lf 3959676955) (lf 6493947545257412608012) (lf 3959676955) (lf 3959676955)) (lf 35738356260921) (lf 8523735119) (lf 1134993975838375966)) (node (node (lf 88253503491431971867082756) (lf 122055723565076) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 44535388921869) (lf 3326231) (lf 1026916379263713326)) (node (node (lf 130304812916909) (lf 104465953177656) (lf 130304812916909) (lf 130304812916909)) (lf 14497120404) (lf 3424615) (lf 102262635233338))))) (node (node (node (node (node (lf 286731) (lf 1135009369001230394) (lf 286731) (lf 286731)) (node (lf 6936768500368374268044) (lf 127555697705016) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 52232641372183) (lf 3457387)) (node (node (lf 81605370651179753903570950) (lf 113258154082382) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 94300641436780481642561560) (lf 128108474179749) (lf 138546787123207)) (node (node (lf 102815008776339) (lf 7231862344203410636812) (lf 102815008776339) (lf 102815008776339)) (lf 4362592305) (lf 13577312605488510992432) (lf 783720899202629676)) (node (node (lf 99517413531813) (lf 91269531746326) (lf 99517413531813) (lf 99517413531813)) (lf 100344827939109294114897932) (lf 3195173) (lf 1135002771931267118))) (node (node (node (lf 565253) (lf 1135020364117164096) (lf 565253) (lf 565253)) (node (lf 131404458762415) (lf 8191291226307494019142) (lf 131404458762415) (lf 131404458762415)) (lf 1810525) (lf 3219847)) (node (node (lf 9731956877) (lf 7516979286) (lf 9731956877) (lf 9731956877)) (lf 104466155389082) (lf 15638233256) (lf 6862963501421172195358)) (node (node (lf 761917) (lf 6936642382528994508814) (lf 761917) (lf 761917)) (lf 15369543875) (lf 1693419988130267224) (lf 94565516705836)) (node (node (lf 3825541157) (lf 8117360110635189665818) (lf 3825541157) (lf 3825541157)) (lf 8707854107422429315212) (lf 3227961) (lf 98963563216948))) (node (node (node (lf 1253511) (lf 6845890624) (lf 1253511) (lf 1253511)) (lf 91882494649641645356941328) (lf 53332690034719) (lf 783713205641134110)) (node (node (lf 12147957909) (lf 125352379449440) (lf 12147957909) (lf 12147957909)) (lf 4094074925) (lf 1958059) (lf 837756400565698590)) (node (node (lf 34636696870927) (lf 103363622961166) (lf 34636696870927) (lf 34636696870927)) (lf 5436416069) (lf 139104060407996) (lf 1135001672419639340)) (node (node (lf 3959791659) (lf 8560081973902582349860) (lf 3959791659) (lf 3959791659)) (lf 122609439662223) (lf 3293509) (lf 98964100350004))) (node (node (node (lf 11476770955) (lf 8456634432) (lf 11476770955) (lf 11476770955)) (lf 103366442524836) (lf 1827022) (lf 1135009369739460666)) (node (node (lf 5972893717) (lf 6789041407241773760524) (lf 5972893717) (lf 5972893717)) (lf 69823350956079) (lf 16980484301) (lf 86869875015710)) (node (node (lf 532511) (lf 8191048004439824875540) (lf 532511) (lf 532511)) (lf 1663051) (lf 3244303) (lf 1026916379263500334)) (node (node (lf 90673421238059478307651620) (lf 8191201142220318539824) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 941365585509941392) (lf 3391835) (lf 102260621885498)))) (node (node (node (node (lf 1204357) (lf 112156226453568) (lf 1204357) (lf 1204357)) (node (lf 8707709974640019669132) (lf 114361826410556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 53332287348809) (lf 3408241)) (node (node (lf 7600770206283894702214) (lf 113258154115150) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1531963) (lf 129757741613220) (lf 113258758389838)) (node (node (lf 102265185853586) (lf 8117360102938608271372) (lf 102265185853586) (lf 102265185853586)) (lf 4362543153) (lf 958547) (lf 783720901618548780)) (node (node (lf 8412526037914533249156) (lf 104463671476246) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 121510062301381) (lf 3260711) (lf 1026916380605972526))) (node (node (node (lf 1613957) (lf 7516897344) (lf 1613957) (lf 1613957)) (node (lf 8781505959783715651726) (lf 127556637229126) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 68725718605901) (lf 3441021)) (node (node (lf 14026940557) (lf 8456634454) (lf 14026940557) (lf 14026940557)) (lf 4362575931) (lf 893003) (lf 774706004842872862)) (node (node (lf 2080595991) (lf 82472901722126) (lf 2080595991) (lf 2080595991)) (lf 1630279) (lf 1040507) (lf 918828888426643500)) (node (node (lf 7046897705) (lf 8117414153830718210074) (lf 7046897705) (lf 7046897705)) (lf 44535523106831) (lf 3391803) (lf 918833286473154612))) (node (node (node (lf 1646725) (lf 8456503360) (lf 1646725) (lf 1646725)) (lf 97318457409680) (lf 69825498701903) (lf 86870479028254)) (node (node (lf 10256777027746147745798) (lf 138546787434592) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 139100906021045) (lf 7584194661) (lf 86867861569566)) (node (node (lf 122606218076311) (lf 108861181181966) (lf 122606218076311) (lf 122606218076311)) (lf 7047094345) (lf 14093884496544365527102) (lf 810743594733699118)) (node (node (lf 12550774955) (lf 7674728330355460833316) (lf 12550774955) (lf 12550774955)) (lf 8781650092566125297806) (lf 3457357) (lf 1135006070466281524))) (node (node (node (lf 13624369291) (lf 112156629188684) (lf 13624369291) (lf 13624369291)) (lf 12819308695) (lf 53332690018385) (lf 9060401216)) (node (node (lf 10268893333) (lf 6051198665889813790732) (lf 10268893333) (lf 10268893333)) (lf 69823216705567) (lf 7584211047) (lf 86869875048478)) (node (node (lf 794689) (lf 8117414150532183326740) (lf 794689) (lf 794689)) (lf 6107521091) (lf 3195157) (lf 95665967857710)) (node (node (lf 103915728511147) (lf 108863462883376) (lf 103915728511147) (lf 103915728511147)) (lf 6107619411) (lf 3539291) (lf 1135009369000951866)))) (node (node (node (node (lf 1204363) (lf 1135019264605519936) (lf 1204363) (lf 1204363)) (node (lf 26941189316623) (lf 127555966140476) (lf 26941189316623) (lf 26941189316623)) (lf 66526963769417) (lf 3391859)) (node (node (lf 3288473615) (lf 113258154164302) (lf 3288473615) (lf 3288473615)) (lf 94905178115550791936065562) (lf 13208364209366475784230) (lf 9060483162)) (node (node (lf 221197) (lf 104463000387596) (lf 221197) (lf 221197)) (lf 13356277955) (lf 13651140117477859147826) (lf 837764094731173932)) (node (node (lf 11745419427) (lf 8191291199919214952470) (lf 11745419427) (lf 11745419427)) (lf 130306155323533) (lf 3522861) (lf 95665968250926))) (node (node (node (lf 581639) (lf 6443188288) (lf 581639) (lf 581639)) (node (lf 35737416622125) (lf 120960238452816) (lf 35737416622125) (lf 35737416622125)) (lf 8389402717) (lf 3359103)) (node (node (lf 1812127763) (lf 6845890650) (lf 1812127763) (lf 1812127763)) (lf 4094124077) (lf 811083) (lf 783713205037154334)) (node (node (lf 2080563215) (lf 84671925010446) (lf 2080563215) (lf 2080563215)) (lf 98531217785703672605851654) (lf 14020088513050675347516) (lf 94565516886060)) (node (node (lf 11879653541) (lf 104463939911706) (lf 11879653541) (lf 11879653541)) (lf 122609573945547) (lf 3522875) (lf 98963563397172))) (node (node (node (lf 1384601) (lf 1135032458745249856) (lf 1384601) (lf 1384601)) (lf 1482805) (lf 69825364451415) (lf 86870345105438)) (node (node (lf 711652314142883974) (lf 8456634464) (lf 711652314142883974) (lf 711652314142883974)) (lf 138551150198964) (lf 8389501029) (lf 86869874835486)) (node (node (lf 122606218043535) (lf 120955809267726) (lf 122606218043535) (lf 122606218043535)) (lf 14564270279) (lf 3383707) (lf 837765194242801710)) (node (node (lf 11745452171) (lf 96768163708966) (lf 11745452171) (lf 11745452171)) (lf 53331750412365) (lf 3244369) (lf 102261024358458))) (node (node (node (lf 112711552835723) (lf 112157703012428) (lf 112711552835723) (lf 112711552835723)) (lf 1564839) (lf 6510321745) (lf 6442975239)) (node (node (lf 14563877013) (lf 8191020978444014092300) (lf 14563877013) (lf 14563877013)) (lf 105015911243935) (lf 8523735143) (lf 1134993975838244894)) (node (node (lf 93469629776035) (lf 114359142055956) (lf 93469629776035) (lf 93469629776035)) (lf 13893198019) (lf 3227927) (lf 95663954772014)) (node (node (lf 103915728511141) (lf 122057602613296) (lf 103915728511141) (lf 103915728511141)) (lf 14832672917) (lf 3514795) (lf 1026922976333529146)))) (node (node (node (node (lf 7158066364012550996100) (lf 113256140750912) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015240155307) (lf 7969930296323065118788) (lf 105015240155307) (lf 105015240155307)) (lf 104576584825608357357961242) (lf 3408249)) (node (node (lf 5435957261) (lf 138546787336278) (lf 5435957261) (lf 5435957261)) (lf 104466222637226) (lf 66528037642343) (lf 8456503303)) (node (node (lf 499733) (lf 120955675049996) (lf 499733) (lf 499733)) (lf 11953832472922519257092) (lf 8389566565) (lf 918828887084367916)) (node (node (lf 3288670247) (lf 90170288537626) (lf 3288670247) (lf 3288670247)) (lf 8707854109071898132676) (lf 3309873) (lf 927840484519837748))) (node (node (node (lf 1630343) (lf 8053801024) (lf 1630343) (lf 1630343)) (node (lf 62125695672337) (lf 122060286967896) (lf 62125695672337) (lf 62125695672337)) (lf 1826911) (lf 3473791)) (node (node (lf 1220629) (lf 8456503386) (lf 1220629) (lf 1220629)) (lf 68723839311925) (lf 1958125) (lf 837756396404949022)) (node (node (lf 6375596047) (lf 8117360104038119899150) (lf 6375596047) (lf 6375596047)) (lf 4899528773) (lf 139104127525053) (lf 1135001672419590188)) (node (node (lf 15637815465) (lf 122056126218266) (lf 15637815465) (lf 15637815465)) (lf 131406606508239) (lf 3178821) (lf 1135006070466101300))) (node (node (node (lf 1006739467) (lf 138546787434560) (lf 1006739467) (lf 1006739467)) (lf 103916265447589) (lf 69825364451359) (lf 94567060602924)) (node (node (lf 3825410071) (lf 125352782200932) (lf 3825410071) (lf 3825410071)) (lf 35738356244527) (lf 7315497005) (lf 927828393113272350)) (node (node (lf 999886538786652302) (lf 7969669061156398088212) (lf 999886538786652302) (lf 999886538786652302)) (lf 15638012101) (lf 3260681) (lf 918829986595995694)) (node (node (lf 1417261) (lf 127554489745446) (lf 1417261) (lf 1417261)) (lf 101553310987325458780586000) (lf 3227993) (lf 1135009369000771642))) (node (node (node (lf 918828891447050372) (lf 112158642667596) (lf 918828891447050372) (lf 918828891447050372)) (lf 1515577) (lf 843875) (lf 9060614208)) (node (node (lf 6107160603) (lf 6936669403027247153164) (lf 6107160603) (lf 6107160603)) (lf 35738356260913) (lf 8523735087) (lf 86869875228702)) (node (node (lf 88255274378863047984037892) (lf 127553281785876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 51132727140421) (lf 3522845) (lf 95665028546606)) (node (node (lf 130304007577741) (lf 114361557975096) (lf 130304007577741) (lf 130304007577741)) (lf 48934106587207) (lf 3457383) (lf 1135009369001033786))))))
set_option maxRecDepth 524288 in
private def p16645 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14bc188462583562a12311c4d1153d188622d8a588c3713e4523461582422402309c11f11fd182e2998a508c1300cc56e460788fe1892302c52f150d17e62988acc8be314b4569410b80ca042a14ac5330529124e23f849282ff00940bf4181804a06020bec02502f90c860138320863f009c18f40cf8066033a066c0330199034e01980d281a300cc06840cb8066032a061c023018502160188084810f00c40434089806202220cac0350329064e01a8192866f00dc19b4335806e0cd22a6c52f0a99125623f84948b8b18b42fc45c38c1617122c7c60b0b1d1676305859c8b7b186c2e1458d8c3616322bbc61b0aed15c630d85708b4316f42d045978b7a165a2bfc5bd0afd179e30a86068bc7185430945c98c4618822dcc5b90b9117662dc85e28b9b16e42ec45c18b7217322cfc5f10b3d16462f885908b1717c42c545b78c4e170225ec6090979158e30284bc8087158c02145618ac2010a2adc55b008515662ac80428a7b16dc2de86430a9d041622f82ef020a0a4c28a852f052a12ec25a854f0c7618b42f38424852314cc14842998a660a62149c53305250a5e29982968a6b14b429a453b8a5a14f2241c52d0a7510862988420884b14c4212441d8a62107220fc531083d108e298842288fb11f4241448588fa12120d9c1b3150101ee056807a94ef14045494a7589fa2a8a3cac1b114f51db60158a748e9700ac53b4199807a066219cc03f06710cee01f833a831b00b40c6407f805201fa03ec02900f9032601580c8812300e404840d78076035a046c0390119023e01c808e810300a4040418b805a062a0c7c02d031d0cb6017832c8e1b1d2c386876d04721caa386c23b047a1c323a5c8650f2a08dc3a54af1941e11e45084aef93f60c3c4f44aed89b205ec0f349db9296085c4ed4aeb93522ba608b89109203045408e890095cf0044009810c95cb2b9436a816910992b960b3816f0ded16b629685ac8c6f14b431b4ae38a3e135c29bc52d0a6d165630a85948a7314b429c4a5183922942570c1ef09952a1e1f78457083d18de29b8a870c6d174e30a85d29577115c2a448ff822a047447f45ad957616b22fdc6150bf5093e2158445049d189627b84928abb186c2ae80428b13162402146178d660bb435f45f7808617dc0be45dd8bba15ce31285728a2f18b430b85168adf189c2b74adf8b3e17c42b44add816a0332443cadd0882110c222888695bb2b7444b845511592b7622b845b11052b6e444846111312b664508449111d2206225844f11012b5e427883708ae20b256ac8dd117a115c45546198c46186428b45658c4a15922fbc5870ab5157e021855f0bc117b613082d68b1316242ae45df8bbe162630d85d68aa3186c2c4411181560172087c45707de107c2f685f70b6a190414a84b50aa1005e0888017021d2b4e26e82c30a752b462db85bd0bdd176e31185da8ba313cc1ec84bd0ba20ed2533c533020610c45334acf8b7a16da2ffc6150bfd18de31b8a9a959b0fbc220841c959702c41f6805b04a52b2627b8548958f0ccc2494ab58bea2ad252fc43509be01d452f4ac5837a0a32561c371073d2b062af8042957f160c2d3c61b0b4d180e0dd84a88ba3180c31685d08b5717c42d5440b87de102a55ec4f1156d2a2e2ab85488c5713c42a446078c0e12f22a9c5530c55155e21985310c6e18ec2ab85530c52179c54584af0a752aee2ab86290a6d2ae604583ce956f17d42a44639839e2a322f2c6390bc92ad62988421156712cc2a4454f8a5e153a2fac52d0c6e18ec2ab85530c52179c55945558aaa17d2541c04315060a1a559c421083e12bc28785349563076c0848aaf85ea0a9a556c7c702de1ea21bcc2f50541093e26e8aad0a91092e127805304950dde1bc8377003d152e29784f70a95125e23f849694f30dc453c4aad951e14ea300c5570c0212f2555c5550bd92aa622d836d09fa14bc287854907d21072553c62d0bcd0dce1ba8373003d0fa61f485e6954b17f431e4aa388c215222e7c6150b9d2a86315862d0c1d29e62758a78953f0dac297863b0aa6179c31b85570c5210bc29a850f08392a762788a9b8a5e152a54cc23d0a112a5e270848a952b25cc08e89169527022c0ea82f7045d2a460ea822e951f2a1c31b45fd8c4617f2546c2f5053d29760818a5c951714c4219841d0a1e14e22a4c52f0a912a262f28a878c7218a22ccc6150b312a161818282950716a42afc60b0abd2a0601e8223033129fe01681b102ea063a03dc02903f601ea53ec02b01ea017253dc175031929e60e784ca836b00f40da805c94ef02ec0644a75817603d40644a7386aa29c61dc83ea94df00fc1ac805c94db08045344a6b94d201f4275820882170a6c0854a69805201ea2c3c6270b0d172e31285ca94cf0a5c28a842294cb13842a14a638a020f4a530c6390b590fa62a9863a87c70f8c02a83e894bf0f5c1b4838283d7137c0f54a5d8a5e0bb427f81c90a9e294c14a4a5b82de216a52cc52f09fa1522192c325003d295e0c48a558656123a526c2930a222932529c63b0b5f18b42d741eb80ea07aa528c2550521293e0ea829e949b0a54258853694970d7c25445bb8a5e17942f385570aa618a431d8535095a1522188c23709fe0b9c188854b0b76292631c8636948f11241b483330769129e028805704a51296252805b094d) (ReplayFast.packedGroup 6 0x130c2a343a187420e7a242c6310bf612125f5c405141928c60328a689453146457f495392a628c41d78a28874313ac53483a097d3292453a4a5589c629525f3c17303252f96013834715812f8e18a833f063d2f3e1ab805c80c301845e74bbb86aa0ef419c4391872201f2108c0af1775081e10384c304212f8600e81988b87170c20c4bdf86ca106a5eec39b00f90a160e0805c8127037c0d780cb050a021e2d5857a80bf017c049808697b7054c5b54bd980c6029c03e4659837629ba32bc6590cae01725ebc361083500a60328028801f003c009805c801b0034008805c97ab0d841dc833895eb00dc18a8af481a704ec0694bd384c22a4a3b6c2610ed92f46033806909952e760d88b9c979f0ebc0434bcd82862d42248c31509220cda551c15115452f2e0798b2c9793029c5344bc786c20fb25e2c5190a6d2d761718b5c84530b4c5b24221844208a42654b61829e2cb2066c405019907b60d0828283cb079425881ec86bf0d7c5b04bc3834e0c141414181833a05cc0c04afd86a60f1c57e4bc1804e0d245604bbf80c20212309c61311da046447842098412083c056807c96af02545ab4bbd81b602d40654851893e2142004c00902f90236053806301192eee1ca807c8bef05cc2fb4bb98022011403e409180c602425dbc0cd0bba106242ec49b10b92e7e0778b9e976b10ec1f64bb388822ec61f7841e975f0d6c057839107d92dc60578b70953f2a7c12043e5815e0f9256dc88715b52eb60b386c0975703fc3f84ba988ae11143f447e78fce112c3f845e180661784497455f8abe10625d3c5610b561892117c4bf098608ba5d2c25b174703244944ba189ca12225cfc0b90191178601a827b1275170e2e185e0973b05d40c54b9b815a29a25ccc48f037612225cbc0f70e950fee1fe839b07f52e56167854297270fbc5c94aff95fe15225c9c42b16052b1e23f8ac6972313941064b8f8942149a5c6cacf0c862a6a30fc61f08f92e2e24d84ef15a509260db8248970314a42e4861095c708f40f34ad389aa08f428346018c02164a52bcaab0c66120a3beca89083d1dc627884d307ba14123abc499046a141a3a8c4eb14ad183e268860f15c6147c162853508661d8a3a7c63f0c7a17ec2e4847d0a5205e4569460f8c1e1d3c16282b90ea91d3e30784d1090614dc21984390a421d4426884f10ee21d5c3be876314f60b8c3a78499153608f4380cb1b0c7d183e30784d10e020aa458b84828e03183c3808b1788661dea3a7c32b09c62c5c383470189a2120c40182c505961d3c38084d109e2073c14f82dd153618fc2f18b810932141c11a876717130624272820897032e040c4876697032e043b3460f89a210dc2418535058a14643b545c58b8a183a5aacb550c792e1e250847d0a52187e2e2861e9637178c2834a5b89ca2c6a465ca5b11952dae03180a714d201f4047808d0b830dc42808b6a8ad717042b54b85816a030a1d4c4bf098a0e8a1d0c3a909820e825c1c39d071a132a0cac49103292e06272848a96ff008404f855896fb0d8c1f6459f86ca12a21e8c5c10af90f2e1e583d0848715842cf824296f711e451f4b7989522dde02b841a96eb11c44f94b7380a2106a5b8c39507d92cd602b8b3496df032c004819296db12fc26283a496d713ac5904b698a0629125b3c0b107d6016c12842bf89a2148415f853696cb13a42a34b6387160e5c2654b61890e12aa5afc06500f92d3e5a78566811f018c053808e96bb292454d45138a66144c2f3863f1535144e2898b5b95362d6652982908beb10ac22285f496af04dc06e8b51016e159c2bb80cc96ab17242944b0b88ae2c2a5a9c0b701952d460308086969f15dc0654b4d8b9218f25a5c17302f92d260fc818c968f0acc16382bd0e292d16547848296872a3c29c4b4180ca043259fc06b02192cf6167854309860a9259dc5190a712ce612a82ab05252cde15782c10e352cd6028825096670bcc0ea82a6966313fc3c14b2f89d20b442a14b2d817a035a595c4e90a852ca60bc831b091d2c9e1b284aa8a4705ec291847c964b13fc2a74b23839608ba590c1cb09950a1e2cd85a7050d12de25b841c963f13fc3c8410f8206043a57bc52115ed2c7626e82cb03cd2c6e0c4848a96330d3c1f045f58bea153258bc189091d200e16485210a711f3e264820c8f371e6c3e782b310051e6e16482b90f352c5602883ec96270a6c00b42038406132a588c18909ca123a587c2ad038e0a52586c501099516261a781af07c316241f04b0b8a322c0a584c4d70a3e14d2583c1cf053d2c160338a68960716ec20e84af096614d4547854895672924559841c96032aac20f4aff951e14da57ec31706712bee097898e95f32a9c20e4af7859214ea57ac31f0b72010a579c4e10a81145e28b863a95bb07541194ad384fe099a566c4e109112a8e035808c953f167c2b04a9381ea0322122c5610b3e0912296c52d14892a1e544853a950b139c2a045f988520dac2fc4a8189b614d253dc4e30656122230dc3d70c35293626d842f149a2a2429a4a6b8ba617aa533c4e70a852946273843b0a8129361f7842f06d61072523c139125d24061b6841c848f15842cf82468ba3104429343cb898a0f2a296ca050a4a28fa1b4c3690ba1093e296824e8c5b0dac533410f8a66043a014c02914d5189e2968a4c8623)) (q (ReplayFast.packedGroup 6 0x22ec21988d8885f10bc45d45478c5229244698c1d05ba2a7446d442f983e03ec1b5854709d2139446c88c7085e2c2431485e508460fbc454454786f6234c60f82cd039e151c60288d9041205e40c488c7161218c42fd847d093623322a3c427085e151c46c459b85e61e12205c5150a1e0ac4148c2e3180631c4148853688130abc162880887a3221c56c43378812102c19b83d1019505f6250849d10b5000e0d282410b3615442ae800302f917de01a85f6911f27b424089c888a311444474c9d85620b8c31b452989e218c431786290bc6172452485070a520c0c54e409f814a027c0f44ab38bca2aca55fcabf05052d363158b4d171d326e27f85489933073c1668a8c992f1ff4171884a992b13c42a74c93893613e2616cc2d0bd5324656085a9050513f61b684fc991f18c42f18b4e850b0d8c1424c8d92b204dc4cd44fd89fa2be2645c4f115f12db6225862a8ff310ac58447d98ff205bc3ec43a996da0fc41d44c898032007408945f7833a17da5b7c5770b1a2dba643c1fb17f12d961688b6493fb0c1c4fe43e1835a0f82642c07f01e2076c1524c8383aa2c32640c3ef08aa240263fc17909322a5a5c9ca5b0002157a082c2ef02091c0617387008a4711145c944d989b2148a3a7c51b0e9d31f602984aa8c330dac21483828bd30acc15782b70f5a21b4602872c897317a42f78619159e12e414b4a638116298a63dc4f307b61412196c81d088a207a18bc31706592ede1ee84d30a112e26278850494b703845db475794b61d5c5c44b29965207aa375c0fd0dd52e3e28d8b8e980b13a46024c7982062102591c50116452f0e208847a820b04145298bc298ef2b3c32185b515560fbc22b854f18eb12cc2124c73893e13e260ac43118292e460e78b9098e3300c31b4b218a022c82637c1030dd10e9e25f83a6967f054c59f4c6d89a214d21d3cb6d074e0d6c1f54a7d837a29f2635c4f109fa224229ec03b0072057214cc53d05312e56167829f09862e521f4c60507d22aea634c06d022512de29885490c7a12dc31d4c6785660adc3894b5b84aa2d6a632c11512f12d6e17684ff03922d6a631c4d509a61cba630c08b02c9317e263820c892f13dc24b4c5d88ae1b8a319c6331005231625088c4974f06ac5d34c5b9422285c29289fa98b32d742c9431185020c42604c0ef1811315e03f80f103b62aba62ac2c1058a1d1a629c08b045931462318898989f30f43c1c743046e1e0a626c2c5055e1ffa54cc2c5057a1f2225bc619154e12da36ec4d515310c4615d831088cb0b04188445d8dba1174232845f1111117645f845d112d312e2788a2898930b9c3c34c47827e251a5a1c4ff05ce0b145a18a9a8dbb1be4374845b0db931164bd811d123d310e12589f4986b30d41534c41853a132a61fc371074530f611e823b0e11165e61085970bdd2e1e1408b86964313a459044e189c2123a35bc2df0d6d30ee23f86188b43168431a49ab861e26aa61ccbd100fd30de5578379186b073c16d4c3389c60e8a151c1d505ee0a8a60cc4c90415064e0c9858f0af11dfe2778c188e7b1cf411b877e986305d40cc449589de127c24a4c2f893e14a2616c5ff09f130ae15781c718420c1c5874c298846309e25d8294984b01940894c2380b2015c2554b8782f62e1a0c1c1cd03050df61be8508984301d426f81e8983f073c16682a4983b0b345834c1b86da109260cc49f0a0d305e0398c0e970f133c5c34c1586d6108a107c1cf054908261048065041d258616886388e9b02b4040439f897e13141cf448b8e9a04844b0448989ea141a192c4e309120c9424542f385e6293a4b5c2f7149d173602185cd07bd258608d89608e9b25ac08a89a68e1f3054387874c971702bc51845c5899e126c5c585c50a45305611e82370f2d1c3e11d870e9827065c1164c11973212a42444c0f89aa07a2525c48b1496123a606c49f17010c960c283249573123c5cc818a8c5b140455c45e783aa0bdc15344bd86d612f42f38acf0bd618b257ccabb07de115c57c863a98172aac21040f180ca01fa06bc0f101ad1c0611d8700981302e406b41d383a6065c0bb447d89ae147c23e4b4f89ea2d3a0c1c18302ed2fbe22f843301fe2ad25aacb5515392fb60e084aa8e0313c42678a9d09421c02148c629096a0a425e1c45f0a9913ee27d849b169d2ea600c801d0219180611c81c50c0207a25c0cb810a0d2e361578b8c8b870d242e14b73827a2dca57ac33f15e90da62698368969f13445f7414382862d3a5bcc0dd17851f9e5d487e68b3f07042cf409986ca2de2030c09900c112461a58490819b03840664195834606520c7c1bb031d2f261678bec969703141fe435f83760d7a563c19d169513e627c8ac6969306dc5a4460981b61822031c0631791178601885e08123029c0484795805a1e52530c501011608ca148ca610521301e0818420980b0b4c2a14b8d85c6040c5c68294980712b42588b5a980306fc2554bff815e02025fec05b00aa094a0bfc1a3090205cc0bf44878a020f320c7c487031d2fee076855c97f302b45184bf7898e13241e94bf5815e0e545af4bf382622efa2cec59d0b0901b6037806d09950e4605783908b87170c18f4bf1954214225f7c23b0a0d2dce04a85830ace05c41738088969f2f3405b8b4e846301545b9422d8462131c1164bed853e) (ReplayFast.packedGroup 6 0x172461d849307fe149a1bec4f1038e08f417182ad16ba2ca4289860d06f92c5602c8b1489b7136c52b85f88ebb1d745b6489f8896111444f45d18822174424f852a96df112c22b88bc969b0ee42334b3985c62a6c5298b38963f13dc2788b1e9603097c0c54995837a06e4103487b80420274560411190f621c41bd84390221186608b86188eeb10b4603436988fe0ccc1b445898b121d943b784450ec516263b2876f169a10443b0452b814614ac29389950b1115362a6823d04721d7a2a6c815046e1dd2122c54f088a2c020c9c483095a2a2a042c4450a99001e0d68244800b067c5b78567010a00140038192964b04e406845b585da2c9220ec36b086210722a7c4450c82153214ac1030c8216d414a42938a2a0a4a14ac54f05292ca60e384f1047a316460741b1836230c21c0c0750b9e16545948380891308e42444327864e031400f401d819200740c54c7789a22d145b64bfb86d62be2552c2c50866120a27cc4f9154a29d25e1c515052d1396219848315123202104c4e5039e0b3460f81890ea2082212ec52104aa09720a2c14501be2f0c0438624822321ec43988bc805700ac08848a9805622a2192c02b06490dde015837686e700ac1b941b5805606d2537c02b14dd007e015801e80bb00ac02e4bf381c22fea5e3c231178d291e09e8a469787037c065460189ea1802073c34d01cd2b6e01b8ada8bef00942fb45e9857217a2214c42917850ba617882e890e710b443945a18a42168219ac33f06692f9e0ce8be6970f02545f9460189aa18021d3c4c5074d2bd628e8b8695c713545714a7186c629c2237c02715e9039e23780e692b331dc50d813d12b131de0a0813f12952a0618289fa8e230b2c16282c90e2129ae16782f2932f10e4540499581d603a42954953880a254a30dc995075e265a1e4c5f914d6186a1e1c3c90786132a63ac26b05b50f1e1d58bcf08ba110c377428580560a12047c3c7011d31c629f8af0821702f40a6810a98db015402984a895bb022c28082f715b9157e052855e97870f742fc84410bca17cc5e149fd92e2047448a4635861e27f21ddc36107760cea304c349063d177627581d100ee082a211c9f50e9a247a0a4c5b5159e2aac31a8423095e120a073c0e70806052420c85dd0c1130d664782be943b256c50e821b13bd309e26483a298370fbc2114bbf8a8213a416a4a8f882226ea478c1c502f60b1c0f544bd8a6212f231bc2b316b5072617681c90c6d1d765478c6c809f13c4283404d89e22b4a017c23514ed00ae026804f083600ac01783fc8b3b113c52c43e789a2120a1dec8f1022e258a055c0ab07790d4e2ce8170862f0d4c18b43bd86aa0ef41f342458a060d3c1224147828e2efa170c2e90ede0b843ae42e985de0ba43aa43458026032219ac3150669064e0c980ca844b0d1456040a9815208922efc34d07be177c20c4061826201822cec59d0481300e0978a5a97f710142af4a5b816e296a5e7c3ab089e117256dc34317f52236446888908662252446c437085a2232440c88115b52f1607b8bd690f710cc216843110f5163e2c785a897370e545ff4873886a10dc4394abf8e6a01d44374aa3957e05c2072c0e5034e096c1414225844a2a8a5a1c20100c5078e0f18ac6893b20e40bd87228937127424d88629543141c55087448e1f1c3c5a1886696fb232424d88d6890b135c28f84851611102620487e1057221b25acc00d14d12d0e3b782390e592c6e2208842961b06dc0c64b0b90ce05bc46b4b03823604944824ad98242049447c411186c2044224bcac9154a125a526c51916852526173823b13d5236e3b182390e45236651b84731485234e51e8479146d19664fa830714310a8661a82a08a5311dc23a8a3485ff0fbc58542fd8a32134427885290cb20bf417f8b808cb314a428c84d109e22a745aa863f06122c6a294c4d10a3214a45e245a185921d1212ec2c91006168412e402d805a1962466c8cd0896115c45c48cd914e111444d48c7858a1f6a45dc401080a266a454c03f179d218e0ea816f10c518de27f8636912714845264879826225222a7c4b50a9d212e1f78c1a8ffb294c14b46f5846a08b20eac8bb1152236c37a8aab03aa1ff4425880985c6115c1f782af0206109463b8c268f0b18a424145ad8b5a0a5a1c3c0af16f90e061c384af070118de31b8a9b0a222d6237ac8db0dea075464b46f58dea236a3a2c4d10a6d1bd646986411539166e555864105c61532217c1d9054d07560ea859b1665075637a82f50f0a10bc3a2884b046e07544f581d50b3626dc21782a7022e076c5cd89168b37166c45d45f1931a04dc4a3459b91b6166c22b88a88b3717c421984310b3623622f8c1d50a9a18ec55380fb156a108446c836b0b37294443c41d58b3610bc2f882db10121e1446d88bb166603ec0ea88a907de115c4498aab0c822b244664893884a30541b3836d10f2224c2738b0c90b729242f283ef08ae31d455d45f19096236c45d859b085e1d1416788a911b20fbc22b8433156618a42f8459b8b36202642582e711b51f1e1f78457160510be21788d905a2073c4258a8d101110be21786f58dea059c425442f885e1f1c1648521039e2abc07d88bb086614e431485e511b61814454480982ce1bd22a3ca49153910be166842f10f21d444638a67101223642a38b089013))) (q (q (ReplayFast.packedGroup 6 0x87c11384ca84b713445f883e68433096c4e4421593b6085410c893a810f278c4c4808712d915a62d585688c332dec30c813b1255246648c811d12e91b7e60c896c88bb316464643c7817a2d02007c3c708ba003c36f406f80de044a47fc0dd1649122626a848886fb134c1be481f81b62e1222dc0db1389111e0d589c6866f038c47f42eb83722c02174c515066d03860708b92800700940014007814a001a0f0c90503c2267a09bc987026e24ea172c45d001e111a170c2e105d20bac17287e08483213c40f845b106d025e10c809701122b7c12043058c6a0c144f5432d865a110c227884298bb1ecc38784450e0d0cb6196882896d3227c46149af94722da44fb496f919e10cc45b493f8e9208e43c44739812a028449f47338e721ccc3a4496585f208ba437c87d10e2115c4374705847608f4382496392de26bc4b1811912c926be08f896f935e258c4b749af92c604544d7498b81d203744c54c4b89a2312a4e5c71f0e421c942fc87229017202c4e54c5198a204bc09a899a98772c0c48f8117137915b6032856c933b30ec4ce4c59827e04ec49742d785b20b5c622c20104d530c60908c3095b32b646224bbf977e0b5a4e1c1a70342270a286c0a10a1923e6091811f11f131464c2813b137d30f615b82b9055e1caa603c923023a25fa281c503023a301a61dcb5d140d30c60938970984f025404d88ea983304744884977923604744bb4bcf983225ec08d8968975b045408f89b291eb13ac0fa84ca91db0dc4243445388a62f3c5d64305860a278a30ac61511ea046c09288ec9833045409089bc945f13ac28d83f107452896275820c920f241c08a811d1209267650389f9147628bc512899d01be02942374aef89d607341054005812e00124e7c027004a273a4e5c9cb102127864f08aef0616278a607ca13023226f2281c9111246140c48d4afb95f626dc09c898495f704cc57d4c0b8096011c20d4c0792da25fc281897697e707ec3a64131826224dc09b898497a3223c4fc4131826204bc4974bcf822a25b4281897e9297252c4d449b992ee04544dc4bad88a604544bb4ba9822a25b25d0c2a705b12e3e4b68b77822a26a24b1c121024e046c4b1410d97522b9c08683771741136e21584da95c31ecc386842b0e0d001606f800486eb130c613407186ea01c238ec2af058a0b0438e4ad186e62b44566487385360b62088c87302212a0e0fe8ae091eb18544b2811711e91f3e26884e48ecf1d9c0b78bac8ecf1afc0b487d68e53016c5bb470b85660b243ef43a180ee01e41d0465181d22a0a150c74b05420b5a30fc16702de19422b6c0bb0225130626087ce840712fc62f41f183e2080a28dc4eb07491146228856c899f133c28d861f171d16262c487668cc31c2c11e86608e171c2c3944bc389823062566c319003d180e1b2860289c32b341b284e091e7008c013802111e52646214871e90bb00dc019899090a32174428885491df008c012802111dd2e8603583ce973b1d843af84290ed5202e1ed83dd10150d5e1ab841a90bb128442e4a7f973a2e8453f492b827e24aa270c4a9094a06ec27048e5814223924a2c0a31289271e0d381af138d291e4a081371311252e0978988910f291c4a58137131d1b8644386e0918b23140ea493d814624f2474c09b0146025447449518072029c02e493d812a2542472c095014624f2462c49f118906f6194805c836f06dc0de826a8a1b026c04a88e48a171434256850a954311dc4f848db89a21464550470791b608f411d87068e1708ec38547038e0608ec38f466184721daa32ec65b0cc208e432e49e1846a0c3457749cb87b2207a143c2870481271605a80ce8f6730f43d9495f80662fca47fc0dd01d6257a32dc23d0476196a112c03704491ece39282390ec91c5e05783ec828b02dc0a245738f661c5a2b5c35701e6106a228c5731779111e2238450866b15ac19a41a591fe27840d289ca91ff069c0d589c48c271d3453484e317a100260d38b790b4616942b985870012032a043c0db177a021c14143bd877a048c30943bd91fe0ef2002c21700092eae08b811511f12dee098812f026a24b23dcc7b9137d1ae635c816702de1aea35cc6b902d21e921d7c941075e27ba5aec1a703562722568c323003d296e1ad83ec928b02544a24a3587de116420f4a0181762d02015c039005527fe1a68a5a81af02f406b40d3816a034a148c255055614841484193858a2acc31481928b37166c404452b8a5611ea302c103052e2b4430247b988e626e23a0c1030d851ce639987b90e751cce39c844508961cca39cc74108821ce24c1c4791371241e4b4811711f11bbe3778c6f0d811bbe07e8baa889b113437786f9115a116445f48a1940211e44ff47c1822a25f214ac1030566302c14a45138b9e2a9c28947b988ae1cd23d9c7b9088a112c3d947b98f76115c3da47178f961f0422087b88ddf1b9c62886e88dcf117c62e46e196f628e2353c6a701fe1c5a229c9a91372140c4e0444d8dc2114c226844711411b8637086ef08821b9a370c44b088a1b82443c47308e228d2440c027004a008448346db82060fa21e8c88707a109160818244801f2f3c22284530db50036006800f022518664c1813712690f4644083d1117d17f62d78aa702061dd420f84bb1785144e1b584d307ba186421043ff8bfa) (ReplayFast.packedGroup 6 0x2c2415487190fee1d5c5888189039a0744193826c8323029416e819111aa22ac54e863b154e213440488bc8323064418388a683230ae405282dd09a2072417c860f0a8e18a2052c1d505fa22b434e869f1002237446b85330a32134415c85370c6218bc2ff85e30b92234424f84ef18e612543bf8c2f07fe124c2828527112e06440cf823501da095419880a518a632445a7878885fb0bf445388d50ff60c1e46584f7132a22e217ec1d5060e1ffc3ec849f05fa1f5a197c4d10a3213c43a28aff0c6218bc2ff85c908010c1e0ea86911156233c183849f09f222545b7862b0c7e17fc2f184950c0e06441978b310f0e14040458a6118a6132411a83cd07aa142a348c1d50a32134415c85370c6218bc2ff85e30b92211c2afc6910d26229424f8c2f092a1dfc3038b890a4e068407683430abd211e15c851909a214dc31785c90c6217fc2788aff193a211c200c49f0c0e10042934b3194ba22f24cac10313291f3e46e87cf112d2ad62b98a5d0f7505860ae83c102c11df63be8ab51156246c46a4ab58a322cec2dd8629156a292431588b88efb22b446e88bf16760fbc3be4b299002224c6154aa9846a29dc49f473f92e204544d9460b8f661cfa2dac2ed0b6a182a3f8c837105a20443f4c43117f51f8e3f487e315521fc2358c8a711721fec41186b1021d12362788b30850f06ac14344819516216c256862915490e1624c874913b621f44e381e5070a05e4240831b091a232255bc4f1113222ac55b8b1b913210cc455491b89e20fa42a4891b11792c3e48a81251425224622a889094530f4450a497b986225ec50949b593662eb408d897107e6284a4d5c3d111ae235445c8c6b1515269621e89a3822227d24cac43307d124d65be88d0923713445a24893917e040c400487998d628a20a2ca191332280c4fa81451379208e45c843110ed202e58789ba87af202c41183d7102920c620b840f106105f6428885302fa218a242c865090a214a186c82f061a219240bc817108217e4419430d902a1e9c449883c856b20cc3e982b50f410a364ca820704c60a320ebc479123501c60eb8070827b04f40998878827b26d409e893486170c344d2830b13450c3618689aa961f045c48e499b943604e44cd4adf8dee10cc3744ac5919a235a554c3ef08391d3e250874e94f331ac2a4471994f20b2c15c871894f31d1c15b87fe947b1ddc3c382ff0ef5145e28b88dc91db02bc51e8bfe837f06fc53788ed049928f65828b62946f048c093891e92f730c408f897a933f02bc5af473b80aa31f21adc35b06aa0c62148c54505210aee22b82ba8e5f1d0c39d87350e5e13c41b58adf15f10aee1f7885b1576164c31d8aa7084a12ec1b588750f5e0aec57648d386d610c4645489f88962c6a294c5290f4e2aac3208b6c8f7f10d4216880e855b0ab4587811716511e7627883e88a531e8c2fc879c860314a446942c385860c02395ca990e3b213416487a48e231c4439582c70f55177e38e8c3d0e2a0b2c3ef4301947a11c452142c388da0c02148c2910bbe284c4cf889f0586290c23487bf14260c344b58c42913f073c44f8a8d08d1227e0e7889f1485267e51e8a1308e211e45218a3708d2119c1df8c0f0246042448f80af14d229e45af48e398aa1efe42682cb0e490b0e56b873305862b523c1caa90a451cfe3c188488bbf049c39f829102222c043df85df0866046c092873b117226cc48a823d17f227a22efc1cf0bbe285444fca8d0899177e27581cf142203ac1bd846908ce0f0c1d58a79128e0efc1e28095141e28342ef8405131a053c15247bf960222ac45e88dd08ae2854572811b136605545048a4f18911cfe47184371456227c148842d060211a416082bd0e7e1efc459cc1f02aa3072180c475147d0a465628a13133e22cc14887df158a0c02459c291133e2b145b48a12913f227c5ab88b296d32da4157884096d32da4157883296d310241808c7907d213dc42f4ac5933e0a44562842d0fe92b161488ac511c52d5e2208b68958b0a444cf82af145710b4420499f852210dc5098437158a2d5c180ca3d060211e42388a19146e290c5a6846908ce28ac0aa815902b60eac4cc8405133d2d5e3f087d50fa60bfc3ee4ac5886e0ae450948e388ea284228bc433117d0a4614883070a2d1f9e21987f08a2f284c618811b024a03144d98c2512290c1e0ea8c4d055720b441b884f109a10cc17f42918556238c50982910a2e0aac5098291142a11a4183811b13650c1e0aa8a0915020c1c4f48121158a03d44b8451783aa20b441b87d7109e21343d283ef04aa146428b8846852315cc56b8ad50f9210cc14888be8f931f9c40042ab85560b143eb82b50f490aae3ff87c9055621321e7c06300fe2ffc03483ce964b1f6c081883c960320dc219884c80ef01dc56849bf937e046c5214adf8e7610c439749db90fa10c445f49c790fa01d43a448f7938e259c08b88f6938f047408a89028d631fec42482e311ad18865e1820b03a22b32297c2e305ce1ac228bc52f0a2e2b222fecaa90a7218a45248620810b17f417180848eb71d6c17182ed0ed11d6e3ed82e70eb5021631d80848b6b294c2da49c597e630ea4cfc95713322d5c4de498786e228ba4bec3f318751f063e089be92eb1b3c14086ba925710f461d48d992fa0474490422791b211dc2368a38843f)) (q (ReplayFast.packedGroup 6 0xb2416287a0814b10cc0f488290f5a029441a41e983d21e7c150881a860f1f6c3ea88d30fa10bde11c876085cf16243b542bf8f4618dc3b142bb8942133a0e2c2b303890aae48a8293822e26ca0c9c43308ae0fbc0c9421d88160b8c0a48627151204220f4c4330bf9074615c84d1153a072431d85530c1d07161f7810308aa09b418341c3856616d2087c51d170104261498c28814b0fbc22a81d112010136271804c813f14dc31485e5020610cc210841f097614542d6402f805e2944087402f821e0dec01788ad014a070c15588bf0a2e04243a485e70f12071412b88dd0596137409688d7127e13d41f384e504b618c42ca85990bc607a458e809f09120d3c1ef85d70baa15442b2805f043a060425081d4821300bc45680a5021e070c15585170212041c07d88bf11ba1d2416584dd0d42235c1f387cf0c6218a455485e30bca306c259850709320c9449a42ab805e070c08788ad014a1f2c61b8517117e23743a484dd15ee18a42f28c81112e03ec60d84bb11ae23743a484dd0a2e2bdc318859505962aa45768b1d064e23220e1c02f11ba02940e187cb04120b344b588c90f12145c42784d70a3e0b1429d86310bc6235c27d88d08387043c01788ad038622fa0e8caab0c65070e42788dd0592235c26882bf0f9e18c42e085e30f12234411d877f03a9043e01788ad014a22fc1f7810f12c2070c45f853110fa0dac4e3884f0e920b04599884f11ae1d2411e87890496238430041c3909e235c07d8749047a0b0443e88bf06d6134c60a85eb0b9e16542f18c21096a0e14569410f805e02944ed88bf11ae21f4456843d021e1d244e3884f047a108a087c8dd07de235c26981cf109e2a9431485e5021e30520c8c2d11519043e07d8aae809b0cac55c402f814a043c01782cf14ce0644052802f021e0b3c4b5860b0496123464287f10e5e0b04486807510de1dcc4f382e708ca279413f811702aa0c2a017c02f0f6a029408788a712c21cd426a882d047a13c40ea88a505021474606402f814a0134466810f0f8a25843a182c714a200ba0cbc371190500be45c83ef104621dc559836b0b262be425a8c6b091a00bc610404d89e2043c02685730f7615241f7863b154e107452887ae809b065c052810f03222944278872f0fe22ccc11e82c709e22abc0e181d1157618fc2ca85e318422bb4571804d18fe21d20e8c77b062207520cbc10f032213c407d81970ae61e9438987bb0a920b0426a823d07de0fa442d863b084e10c42c9860d154e1ebc284842509ce0f5425d8367182e0e920cbc0a5032e0bcc278810f0322065c53387f10e5e08f4163824b13d1065e0878a5103221cbc27880a5021e1fc411e81d101f6065c1558af305750aae45b85c515e622d20cbc0f1020e03ec27884270a7e0fa434b887100ea24442538acb019225dc1ec888915ba065c64141d1821e2944052810f0322182c125829b01f613c439787f103a207541888af515e61e020e8c42707d227ac173877a8323043c4b080a4821f02940878191114e22ac39a82cb11322c6c1f385fd0c62220c2ca85e303a21ddc17b85e715ba03ec55b843f04f631820e8c8ab0e6a0b2c45384d10472071424481e909322afc53d81d511461c044164191821e064446a88cd0e86137416588b907de10cc55987848323043c052819116660bcc07d82a903aa0aac0e88ad5117a1d1c48d885b047a1354306877f12dd0646052810f05ea238c1978c4f049627ac0ea82e703210cbe42684f1106e2b5c54542a1886614843e3410f814a32640878a990542229c45587b516360f9c26885210c6218bc2ff85e30b92157c0ea42a1814a073c55780fb05ea2c1c0878a99065e07541b4842706ee0a842e083d1111a18ac31f85ff18e625ba150c191054225221bbc8d5119a120445c42a1966a07ec1508ad8832306443c3436983aa2a641b4877d09322b1453d88c486d32a641b485c107a2246c4d54369891a0fa445e88b90f7630d43bd432f814a073c55780fb021e2a6408881d50efa2b145b781d1865e14640e8410f814a073c55780fb0e5620b456b88491602246a052c10f014a20043e487fb09e2152431d8aa714a21f8a193c17914a90bf60818605096a0fa2087c1d5014a294408788ad109e224c45f85e910fa0fbc60a85eb0bde16545678b290e9230143e5826d84aa14741b4410f814a29440878c050e5e0adc0e386b109e21fc41be8b8d10e1043e0528a5103aa0c9c0528a5103aa13a459585410552109c35884f10fe20bf4171826d021e147414088b7093e2d521b4c53309710c9e6338377064e1cbc0e383690f8a1ebc3dd87c309e2318c23f84bc86d3095428e836907fe229c411860511710ffe29984f118c60ffc08182970b6616c456785ff0bc617243218abb0abd0ffe2788899116e11fc24f83ff0c2218f42b18b890c560d9c1ea843f0c590da629983d114f218ec2d782970206226445c8871116e0da4444432798ce12343a98709038e0c9a1bbcb5b15690c9e12a8b5b0ef61ddc08187fd15750c1e081884a85fb229c3da889909e2040c59c4197832e0dda136c7bb0ae6166a0e8c8b712de1f1a0c8cb1714790296052819111ba200415c88d105f2235c27788dd0f12213c0ea823b039b127c46d4191814a0b740c887fb0cca1ffc27884d1153618fc31d85e30aa616843cc87e707ce) (ReplayFast.packedGroup 6 0x66618582cd083e005c0a9850d05a61784644814f02aa10f454a84230486097c0c381991646119a121c9770dbe1d4427581df1786082c47783a3145e072c194833704d62fb46038503035a0d3c3ad8243048e0b7e16f880488470c2c169843d059a0e241c7842303e210961df846688470c2c2ee811316962f5c07c826a883f0c2c1698ad9017609943b682cd03be095c20f812d02aa053c08985dd083b044420e8a02883f104c185441d93a6266450c80dd0011104e1668016882311e4520440b8542150a200ca5101e10e965758005065d0ba643186fd0dfe1b4452686b4800b0ba41d280051342045c48543ff82de05f21fdc3b7077e31021f4c3bf08d50f7651b8b0e87b3075444386f30dee312c37c43d7930626ea1e4c1030d990ed63df86ce873f218c4178849164a2a3a185c04d08d106f639f8bad061504564b98115136d06660cc827c80f30e7c03c81bc874b24dc08b88ea80ef01dc21e43339246045c4e042ab86660aaa1c2c05900390e061fb8c3e86fb0efc476436f95be0db621684370dd90d4e2ee811286a30fec48341af834e06bc4ea43338232048c482432f935a045c489432d81462f92193cbf5064b23e44fe431188f22474186c11d12f1075e0eb811713050c2e08c8968860f0cac1fe406f87ee02ec03783a285ff11e463289ba843325b409089f4810f021c10c896c85fb26644ee8a0313ea00144ab42e9930a045c47d42c781420d4a049c52501250afe330886281c300cc07042a189d2139c078426d854209b4519834b143d0a861a682a08547239c08e892485430d1c1a78a2284db0d241a88a2084830cb4120425588f227fa127c49f09421e2a0f5c927022a24c20f4c1cf09d2080c26084ca838f114440f41c587ee0e8a0e1c46714510136026802e810b227404287ec809b05bc02640a585a2299a045cbbf0a890136017804d0116206c415882f014a110c1ed8467147229441f14101937203c44bb408b805e022c22481010f5a296431d8aa703221e8a080c1010116070c421886b038a1f820e1c101005e022c0528a51038e077c0e1883d102a0f2446541c783d21672080c08b005e029402684670202071c21d8b6514ea18fc31d85ff0bc62a9c0c8883d0e46135463d849914f620e4649883a83d318fc31d85cf154e06444e58a5f101d071e22483d707c628e2080c449108606441b685eb0ba6219c27983db076a0ccc430408b809a19ac334879f005e04b4414832d103a10b41f788250a3a104404581010fd213dc41040a5814a1e8405287ab014a013401784370f5a1e7c3c187a282032acc0804191885a3202052c02f056601340c881c7105620cc0f480a4838f071c41384fd1081071e29088030f8e18a45f4881c8323210c18580a510d9022e208844b07de2acc30e85270be611ec1a7849f011504062f9861d0a55022e22583ef02d613c45b681e715f212dc31e810106de176c174404d83d62944026404f8e0e20f2026c02f057e1efc0e3802f0f7e0afc0f581910a5201345a3830704aa0bf4045883c809b00bc027804d0e4e2054197883d058e17e425a859683d700bc0c881eb0542093a0f5c8350622210a0c8c30d14a209b40c8830d005e0a8c17f870b03d621943ef884118f2079a136c191061a13ac1b8802f0756320c13682a3905620bc22282a284db2c7c1bd844b0a9218f432085c90aaa09b215ac4370a321d72136c44b056609b420882ff056a11ea17fc7a305fe1eaa15ac2b3056a147434386850ba2217a136c86905fe20fa0c8c02f032220d443587ad10861f8421683ef020617a41368bb2861b077c0178325064e0c3427487bf0a860aa41be81c7905e20344158445038e18aa1bec7bf060e14a40e1825505fa20f2186c02f061a0c92193cb2f061b0c341934325805e0afe4358835108620642148866856b112c40185210c52148c5248c9b0ec50ace21b8a2a849f20bc39087a1058e20ac278824f10650a8e3d0837109d60a8c5908c8310661f4c15a84d106490a8e3d08761054620cc4b082b30fa50a8e27881e915150a8638882db03d6210443281e701f60a8408182a30fbd0a86125870d13d107ae21b8c77054220f20f3c42d0f39071e31f85130c75022e2948b470f7e13c45b681c3060e1b6c31f81c7057e203c2ca8c2103d6022c1ee82f9046a127411783808387112c3df84f116da0c1c31f864103861b6c2f185550ce219cc4078771176e0f740d6847b081e104c0b68a9e809f00bc3df84f116da18fc31d85950bc62a9c4e584d5058e01340278bb70932203c57c84bb03ce2bb40bc8a971025013611a8a7700990ace1598a5c864f20ac419880d105e1114311862a861b112c294830d16da18ec55385530b42205a188c72d10ce1354220842d0f5a0b1c16d886d07ce14841888629013e17943f08bb301f60a8a10cc21913c50c96290809e8323073c0c8832486170c2c4364325805e0c940e7886d0f5a20d442188670b4218a42f28aaf01f62eca192c437085a230a026c325064d006600c804c86ef0ddc092811b11f90dde4d38117121d0c9627f832f0e0e08e4192432f905e0cbc41e43698a9a1cc21b3c2370e6d0cbe3f48814864f1dbc3b487610ec6234c3af43258e5a1c843f4871e86230b6c125870f13d10a8641782a10f4d0bfe21981930f8e0bfc29087a886170b2416287ac83d3)))) (q (q (q (ReplayFast.packedGroup 6 0x4d609a813b130104f60a181410279050e09e8135027e24ca09cc1ff0e9904de158821c80130374004407380e6309a004c139001104561a1895e82030cf418f40f3885a091206cc0470689032e32e867e81870e541c340b38896113c346409784be082a044c20105d5021610b813680ff012c02283ec80e307e4124406d82b23022034c6f90d820b8c367406788d200bc001806700c601b44838c3b07e6119c031815b02ae202c0b081d680cf11a4017807102b201b400182a9061610fc04482cf14a2119c04b80b304c20994042807f17e602040cc806900ce0c1402a80530a7e0fdc265839f091e140425482e710a209ec50e408584ae30ec581880b065e0fdc076888104f6270c061840f082e20c404288b0818705b42f080ca81672f3c48381150a7e2fcc0408bff18722e3c02a80530a021c3c25484530eb5025e118808112fa241a044c5e108d200bc0388159007601b4001830b04ae0b645d085e7085e131c26481db0112119c04b835104c209940628a55003e2b4419183b9094a092c0bb88a104da111c472830501d2324204bc0f30ad62f5c1e6408980060b64234806d18ae24aa038c06d08d201c40ae800314a20222038c5e108d2000c154830b04ae00bc04b80b304c209940618bf301022ffc472805500a608c40388c7111420fdc0748b5d02ee123c255826d019705bc64840c38616025c059826108d200bc0368003187614fc1f9880b08ce075c0ae83b7077e132c061824b0485030e10f822b030502ce234802f00da000c483808117fe08c417f8100812f11a4036815d0006022617a82d880f303fc07e87d480ef26dc08b891680db11a4017815302aa0c2c03680c716c202ec13282610006095c04482cf14a203c403b83f307ee14fc233848f110231a41df83c50a0222844748143049603a4182807880ef0c2c017815302aa095c233812d075601dc0b787be811311a40a98155061601b40638b6104ca0984001825705b20a7423383ab01120fcc1fb843d06f629540d78097190e28c45c183050e760f140be899c812f00bc0b78096811300bc09681c500ee05bc037407793a628644ab891f140601dc4cc406d8006036420080d914a206942338469005e055429f830b059e053c0a9812d000601b40b78977005e0c441f8809909c205f4603406d87562a54644830b04ae2b2c5e383b7077e143436f8337099601b463481dd0166084c1168273019618942d185a50aca15bc04480c31251032e15180890ace15c42bb80c30196257206cc469034a000c21e80d914622e2c1cd839d00aa014c01782310952304413b84111475036618581a508d210f400182d908ce06bc06c824b036e094c0cb823107320ff206cc467087a053c0a981550616036419b82d914ee1b7c4bb88e907560dec2f081b104be23bc52a84a5180e140c0d68b18836331d40d8827c81b31b7c4bb88e906e20eac1bd85e107e21ca41d488f3074624641e684e3068e0d5c59380d9180e140c1f041af87260fea0d2c003035e069456c81c594622e2c03841af8a820a8456c41a5834a000c154843f05b22b640318c8714622e2c10c81af060a196413a83d9110e0db20d7c2a9087e08c418081d50e4a182c427884d10921354548850110f106960aa8b12833300bc233837d0601060e09883a482ef009c01289cf08f227420a1c0370066217423c8992812f23a42f088810616095c01788a101d201e6252826d035e324203bc05f0ad22de2038c177005d01be1598b00800701c418582d300de07d4102820103f60b3423480030bda0314017843d08ce0c2c3a88395071a0e6c1bd84cb078a01e401d827b030601da03cc4a507fe2672001c30b05a6000c038843d00de119c0fd83950ea20b342e084a508a6311413881150eb61e5c16f8866800701c418582d300de08040fd82cd00ca005c21e8bf5022605540a9856d07361d4416b83fd01f223940ef830b04ae00bc233872908362f7c5918be1067a05bc0be897f13aa28744fc80e3000501c60ef830b05a601bc0fd8201040a07d4038826100f211a4096802f08ce0eac1e18199134a04445018957034a0c3c04b8a1902b2050a0ccc37111ea0efc18083f50741050e0888957133226f439c898b028501e6185807100de0b342b6407186160b4c166806f179e0b5c6128071005e119c0cc8371002623d41df8289051601e20cccb5f133e05de118830080e30c2c2098bce80df072c0cc81ef03fa07dc18582d303a201bc1748071087a0bb40e24071816229cc21e8389071e132c1df8b6707d6088410f80710446012c0ae8177063202e400f42e985d210f41c0846a85d310f41c483e9099501be0e5830b059a0b4c0e8819903fa10f405d806f084a31a20e8c1cb033207bc0fe830b05a60b344838017087a074417482ed86e2119a174c30b0ea20e8c1948c01180e09de1ff802e83a30e2421284ca839706640fe81f706160b4c16681df04ae30ec56c876d017607440968155029e31a426281cb0a3610720e8c0171875072e05883bf074e0f8a0ccc30b05a6066461d82cd120e17b41328bc30396071621e84eb0389072e4838427061610f42758aef071e082c0e580c503a2090c29e8b4d0c41090e096815902b609dc1d241d198120bec57d830505d21b5c35f86b30daa0bb40e8419986160b34169841f087a066413280bb06a5) (ReplayFast.packedGroup 6 0x3e44b689e301260c145de857b0b56039408f811d139227a45a18910812700944a08151171d020e0a98b8e806300944a0801b02ae27dc018896d01de020c05e802b13e211cc1f989f50126029c4a888a9067a0d744f789ed075a0c541bf83df0bae16f40804093804a09dc4a0408393e600944a081570103020c4fb4031804a25040a58b76804b00944d480311312053c4fb808113e6020e238802e810300944d480311312053c4fb800907e61b7c5fa808313e100c60048025135200c44f1827d17ea27c404089f307e625b408f89e900ce27dc041c473005d020601289a9001200c44f1827d17ea018604089f0806303740268257001200944d48095006201841f989f3010227c45fa8911024627a41328b5d010616a4141808782de00ba041cbc10489020623c802e80c3013412b812d038e25b2012c08301f600940af805b8232015e03389e8804b2ea4012800900b600ba012c02501f6020c4f5815d043609ec4eb4025825a2e1c2b3857700ae00944c4405784f6015a02dc15907e62dd44fb405793ae2e1c2b3858d17ce272407d804d171e046413289e8804b03745a940238626182200dc05b00ae25b439489f3003626a4012827f033604b4182802313ee053c4c48087016a06ec04989f88047006c4d487290012016c012827f060a015c4b6802313e603b40cd8053025a11c433b80610296250404a81710b0616142ae8bc1069a27b44f8838f14b5018639489f308e2016c012827f060a2624201882c80b7015c4b6872913e6006c4d4814d02aa05444c489f700122504073805a80af1ca44f9801b1352066c0968057029a05540a8898913ee00244a0840308e20fdc04a89ed0692038202bc0250e5227cc076801b135209fc0cd8057060a00241fb874b13da095c0138349005e11c423c89f713e2054c5fa85e10415016e4f88bf50dbd006e574801b00b60e54004405b805e27c4550847913ea00de4f983f3175100d61ca839b13e20cb44f6401b81f600d4012805b025a00dc2f0894100361c5c575401b812a03a407d819b00a6016c4f8806115d6006c1d58b510ace15740118027001209144b6401b80fa006c19c4061868e0d344f689f3062e0fc457989a2806f2f645744035806a2bac01b80d313ea014c040811116ca0182069c037087a00dc0298081180a0132030cc05011500d60048061006e27bc0298b5f1222262401a89f702aa038c20289f307e61b7a01ac09b00422624012819b025a101c071815112820ecc02f85670aee2b6c069803481c700944c480df04fe066c4f5830511fe15ec02685ab04ae0a0a030c03713de00940cd8053025a052c0a7894113ee02541d9800916be2444010805f0ace1b7c56d83f313e500de004806112220dec4f78025033603a404d803713e20e3c23789ec806f026c01089ef006e04b41a0811716fe26a42b280e30b9a017c239825f1281038e4f783af075a097a030c37b13de00941ca839b13e227b407480a3033611ba012c05700a6016c4f181b5037207044eb89c913f205cc14c829d054627c40bf89ef004a0dec004839b13da2f4418a83210b8e16fc2c885cb032a124410983ab01220eba012c9f103820a740dc89c900a6016c02b81b513ae00240cd805316be26a401280eb01c600d612789f2804b028c01280350ab21594030812482ff278c15189f10146070414c829d03722724012805300b6015c0da89d7006a066c158855b0b0e00240c08b5f135205fc1fb8ba882ff27e44e489ed02fe077c040418193c606e40e08299001227e40c0839b111d06064f181c105320a740dc89c9004a014c02d8057036a275c01a82a313e2028c0cd82b10ab6161c12481808563037407589890ad627ca151c29900b62dc4004429d93f20d3c1a589f1175e27b214cc9e304fb244436f8aeb02461db44f4427782962baa136c0d116a6100c4d4825f82a627da127c3f312d9092612b804c848b0fdc4f64243805e005a118c26314fd08661d58bcc824b2f644a040bd814602544f8802b128100264fa8219023604944d48911140227d409389e9023626a4092891104321db44f180bd1282025407480b9009a095c1328b5d001226240a781ff13ee0c142368aa2801308644fa811b1352049c4f4876d13c601341328b5d1392095c0928911017a250404a8009053615b2004c9e301d202e418289eb050600242d381df0b062e2c5508170817b2dac5a18063009a052c0a889c903be095c4c4800913d502e609680b91312252c523813b13ee2dac0bb86de817304b405c8c09171e2d0436f40b9817202f45c7422b81ba038c4c48c0912d9088e0e08a6e843f186c496400f85ca003a10ec92108e22472079c10301e6153c28a8aab0eea12ec2598298842f040c2168bb080e302b4038420b984e32420ffc14d181107f611e816f02ce00bc35441f583ea126c3c884a10f2507d63c7824f0f1907ae0f5884308c620aa0f7ca1b0276263a0f5c45f08b220d2027c04f0e0e1cf20ebc54d0e060da20e8c0ff0e81072e19381bc826b04d44d841c581fe040c36241b181f6179a0d7c2090e4d027e15c809e8307065c43180ff030506b607f80fd0fe906966168c8083330ef45ec81ea80f301e41e486be832f117c28c85bb17dd060e22f8abc82ef02ec59f4137820604da0b0c2b9118d056e0de8bf3120d050e38282f70e41)) (q (ReplayFast.packedGroup 6 0x11c022803900760124025800d02b90006001800100fe013421d8bc88003029c02380450092012c00080050ca6003400a400580020014009801102260056001853c800b0114025800100060f540538047007a00e402486550cae192c05584d109e20ae40e4825b0dea191a000c045000600f401c804900023074129822d00090006022804b07d6005403f80a7009a0b6c32985c10046000432340158006011c022803d002600e4024807b01923074527824d000b002410a865d0cc5000e0238045007e00e4024804b05ba000c07d83eb00fe0dc4002804d02aa298c5fb83d3001a0a6c1288015003601ec0148bf50406020c386860b0bea013a014c0a7008a00f401c803b07ba00a413182fd13c201ba03dc1cb12f50056022804900fe012c0018047001a0a6c533400595ce000e00880030422005405a80a7008a00f401c803b0092012c1f5807f120e0aac16c85ed0b820cbc128800515d5000e0238015016a0b7402280390076012402583eb00fe30ec5ac85c105f6057c21f802f000602f421b8c0e802b02d40228011002a00e401d804b00f6032c0af83eb00fe0dc41df84e7099610ec114809c819701140258bb5014e19343298045002201241148a6904a6191411e837680f702d40538047008a004c008804b0192013406586530c9a0b540678615177201ec1c5848b0476191c59083ea819f00441088906817b1a9433380f30d3502d605a80bc81970ef44b18395177102f601c803b02be029c05cc64d02de029205ac2f505ba029c02380450092012c32b864d014e194c278843f07aa325431f863b0bc6154c36e8645183e19242d08b2f0ca9009601280ca816702cc05240ab8866193a053c12d0c3e05a433c40a5805e002a04ec2f903b9021651f88bb1459008e022804900960fb401183ea804b196c32f82370cc5000601e8039007600040128009010a1932049c953144d00960228049042608ec0124089988e2852041c24b0e1e0022040c08105720b143ee408190d20abc403407d905e0d9c3bc40738cc2050c0278073173a19840a182391322013a039c04f085207f2034c2bf006101862718c1080b7110410b4057817631a2020c167006f05bc00540358fae0414427402b9362047c0918967120630245b58618804304d44d88c09027e0662005c6cf00161ab401086f30df213c437186e903261fa437b80a50db1008637c86c10056008437b402b8d820abc00586ad09d201a437c86c10de62a7431d8541154e16bc21386e90dde0422005c02b0de21bcc36086f900d2152c529800a80571bcc11e81df005600c6125800880571bc437986f909e20b0411e802b0dee07340ea402b8df2075437984f109aa08f424f8a6b0de61aec4ba810e80430dbc09b86e880170b8c15640018062095c0108947008e012c024804500162d640ef801100fa00044a1803f129e00f449d803b125e00ac4948263006a24e406e81270bee255c1ca893c8063011c00980c9125200ae010811f128d008601e893b002a002c0008943011224e40ce803b125e004c5e9892901b6011c0258049008a2d640fd8009002201f41bd803f129e0284090895717ba11bc4a6400b91d6011c009800b04ae032408e8928801700840008943007e253c01e893b007624bc00985e1023a24a4549826304c200d449c8947033a078c2c5807301ba1582000c0011252002c08e88ea801700ac0008929007624bc018803d08b6037c49d81a10af616ac141858b008e0114008804900962d640ef8ac7127229b40fc8040800300dc018803d007624ec0d0892f01be00fc4a780450022178403e803506f6015c2bd85c7019e00040058561063e25341c8893c80af03640228011006e01f4023804b00922d643a881df005600f401d893b034224bc06f80150b56162c1418ac712722d24132804180120c244a34037807e253c4758035004200ac018803d007624ec0d0892f01be17840398ac1192215e40b380d0806b0cfc1a1894d07ea2552015c047002600540248257005624e40c580350402251c12c8ba2806b012412b8015005624e40c58031007a00ec49d81a1125e037c01f894f0bc223ac01080351252116c12c8579128e07dc004809d10f6089419f895b031e2532015c257005500d612b80d8806300ec497803f129e101460589548057011c0098ba4804b094400440238b820942004c02b1352008c4f9801b045602e400483f312da1b7c08f802517ea2dac4f489f713e225041d884731796090c37c8989053627ac5b98577177900ae00480370047008c01589110246015a015c023004a016c4d44025803628044b6811f00ad008e05c801b13ee11c40118403131230244b68b8f0dbe047c06b89e902160c14367402393ee11c400d80b90dc5006e00d89f3004a250401189a902a60202011cae9003627cc0308025128200ac00d89f30062262420189f7080a27bc57e89ed010616dc0558bbb06f6008a015c02512822f64015857d0bb2006c4f98031131203740968035135209544f88baf072a27b44fa834908ea106201ac02b0afa17642bc801b13e600c44c480dd006600944a08153001227dc01a847100821062041c5750057006c4f98031131203740128941025a09b200dc02f00362a844fa83f3004a2504017801b13e211cc04189f6803700c44c480251282006c096802b01ee) (ReplayFast.packedGroup 6 0xfc1b5803d052900ae5798427012e002c04980ff14a20104408884f06d600f42108aab0c8218ac4244021812e095c533830b00a2025400580ff0056008415e884e813708e401d409782d200da04ac04d012500ae22f802a812701040198169106d024621980ff150e28d2047c1411335022629c84830a1e14442588149052d012e025800880ff302413540478606011a03ec4c7097e025c106407b94ca2cac0c64071913e20ac2228834802b13240ed81d9002901be5b5813080db30245e74037806e00ca028c04d14ca150c5338b2b0a8a12fc150832507e61d2c05d8a93162a308c253810d00a2278412040338da21b4c019806f00da18a2037c6d50a32134436684330a6901b636b86cd149200f431540338da61b2c3668a510d9210a40054027804e01e411e803280470b8401186c680a314b44d788628087073c0288043041a13341038179144a07a45c8800900060c240d581df014203a403688650cf62054429867d048e0c7421c848480db03a412b81cf053e0b740368a9d10d61a2434588590576324420a883480db18ec2a9806d10ae204c42a8519132d01b631f85fb04ae1d3c34188690d021944251847c8087010c5c884a5140e27840be4051840e2e44028806d03760d7c59383fc80db010c4f08b9100a205f40364051839e07a40018043054a28944f08b970e96016402883ed0dc21c72036c003124604a44bf404380860c92030c0611116110444240618892110c44d405f87de2acc3148483095a12bc57c400f8a8a019c02f822900c201b417c800e80db092c04180090c1610d45218445009d018602f8a850452003c17c824b03ae0022007c541097e15141678a850452005c61d89bf079e003a02fc0610a8a0b3c017801700bd01862a28a8500ce0b0c5e3822680bf2a142a289c5179e0024542854504ae098460481450c6a2bec1da404b828601f2024c433032d010e07a828c802306b4008403383a21bac3f940278d4e040c07e86aa802307143764003800625c4024898d002204b40194011804e28540088a0f0092263409d84730015009e0248043025a009c2f8404388d201244c6800312e200ce0268257038d009e0018b6b13f9004603d800380ba012c0088a1107ea0fcc5058a1300be11dc50780af00060d2c19f8a1714e22832001c011142203dc02e83f31426017c23b8a0f015e0d84001819b07ea282c013804b00c201244c680dd0066157402185670b7201b41bd8be3063e28341898bd480db004450883f31426017c23b8a0f06c2012c030805d009226345ec899f07ca251c10c89b280bf017c0524011881a004450583f70521017e02e804b0092263409785f117b626ca008c40d0096018402e8049131a037418d834900be27a4056806d00de27ec07a8071044600445068af1080a0c5460185c313660dec5af4071942e06a40d189cd04622762030c0a3012a283c4a383c100c101be02e80ad034e06844e689d903f205d40d986130f29017e050806d0356017c4fd406d881a01740258049131a03740198bc10af201b423a8af114262fd44d98b71016e04bc1aa80cd141901b6024898d004e04540528a0d025a023c2f8405f833e09cc4ec405d85560f741f9805d15e20fdc5058a11122a012c0248177128e17c40e18049131a0ee45f583ab0772017c19a8a0c80bb2454149804b009205dc2f880a4809728540258049131a285409d80a480930174024802f1811012602e8049037a01b404480a480db052c6048b6b0649017602e8049142a11cc03d8a0e80bb302402e802e80c3028404d809513d224544a38bd901220e2c1cb822080bb012450a804b88da11c450983f31421012602e8c09029e26cc08d8a1307ee282c0138159173e0aac4da8a11009603ac0ab8947012a1784504825704ea01244fd8ba7001101760de8325029e0f1a024c275181201b45cf814f0092099c03882aa80970cf41a68b71141d00360068c328093095c5048a81042627ec07489b30266099c0de811b0556284c0248b9b00c6251c4a281470aca16040b889b515e101260998a8113f603a40ef81f9001202840d58287058e0fcc57880c318b5011e0f6858f17cd006600c802d94f600741b28306803b0cac030401989c60cac5cc8a7b008e01241f9843b09c60cac5cc8a7b14aa30fc00c801d04ca31b40318371160a28c401681bf054a121c00485df15e2182a00cc051018e0064534404989c60cac5cc8a7b1586011e1b184a8808b06dc129403f909e0bc4177876516661f5a01ec4450dcd00ee3ac816f0ea9008e14782e10d6e008a01cc2e10a5e008a014c1f5047605f2012c82f05021eda011c2e10c2e1b5a00fc8cd11821104457401b809e00c2000c00114f900560008acc80270004568401180020a12006c00106e50016000801e80070174000c001014e02940b7866e8003001405380a5007200fc000800307960042002c0130d46029c05280050019004e0538a750c762a9c00980a503221a62009c461001b029c023804b014a106c006401182de19b2006c003000200fc01c803b07b6024c10f4005807200fc00080030796029c059869508921a3a001c4690006055405380a50002011c025841b00ce0f5c08c8af08007000c0028468800711a402688b300920114001824d004a0022001c469007a2b742334001814e02e40018001000b))) (q (q (ReplayFast.packedGroup 6 0x9c06a8112804f0134020800700f60a24145805d040a080400581df04ae00cc4a88a4b10a20cf425289d50bee277a012c007055200c401f800b004a10dc020805d009a236456c8043005209ac1458047150600d42cf8bd7004d011e276807d046a11cc12d40298016001c02e803f0062010446c8ad900860aa4012843707ce18c42f184d1009a07dc0c3818903e200d4276800b00122364593802707aa0eec1e8850514c600a2021c015007a0f444c386e08083002c01f800700ba0134018802d178a0b0c1fb8b1102de1294428808e807f019c003403b807a315c56c4007801600ec018800300ea020400382b5004900ee1bc863912d603ec00d802f0072079c041403380ce0592018c02f002e11a4007402d8dc20fcc11340278a06002a00fc017001d0076096806d00de30ea007c01d16d6003c604844d11ed0076007803704f204f2007cc51006d00360168037004e01ac006801d0016134404981690592003c00f402d809a009e16681cf005a2a342348026805b0b340e78c1f053e02a45468037005a11a422e402d84de07fc1344027839e0b3414f804305e62a34046803700761172012c16f0096011c0288b6d0c762a9c02d803e803f0244456401d8a3214845564019801601cc268804e802b0e2401e400d809a1ae2005cb0b002a0104005804910c5002e00686e5001600743618041002a10ac0e882b9003100760208015001a002c21586e508821bfc291805f0a42147c16580268033018402d400d805e005400f804108560064457804d10ce0b1426d8003001a135c28f87f9013e18a440285e5059a2ecc0d88082803300bc00a801f008210ac00c852300be147c162804d10a6058416581ae803300bc00a801f008220bc16285571592232a006c87f001a237a00ac83d02de22e2006c02d14f629540dd84a9002a00341958a7b14aa138c02c8363187e00643a58056802b02fc0068a7b09320cac52a8033003a01641b2836306b2014c2138b9f0e96015c1ba84670062218c0bc8015054e021413880250129005600a804104ba022202bc20103e60a9404580028067295453d81bb0952295453d81bb001a0e1200ac0410f6e1ef43e687b108660692006c32b14f62954006826501320ff2006c00d0ea200cc001400d94aa06143a88a7b03760cac254860300320d8c1ac8b4b001a00540098065054a00c423382650f81010602b816f008102561e88467140900d610e803511b1023e5208471148902263ec87e50fe606943f54087811e07ba030ca890111014e19583f8809f1ecc0a1808700e6013c52b8bb28063018445c8891114d00460398030800f001c16282af00a50006000801081030004040408b80021e6a043c00115c101ee00082d680ef0004439407580021022039c0010e1901ae0008ae480bb000416c405780022352029c0010fdd014600087de809700044194047800221b2020c00110c900fe0008840807b000421e403b84de3024134402b8002177a013c6af0d7a082437d402380020b6a007c4330305001e00087d3057220ca000c00700022cf4007800105ea113401380070002008c1678a51190a000c0918920804f003c0aa8468801f001c5ca8001804e005c0078001005d003e0118400800300040338007001e00ac1f988d902de01c2015c001000e003c29f8067004e005c0118a5101e200bc370802b07c61db4132805707ee123c28084a5007a01a400d84450a5900ae46c8a5100461b84565802b001100d6238830c8057008c0388733047a007a000c0270816322400b80070046150c533832500ba031401a811300d600ec000800912ca01cc0174001800e2994011802b161a0004133403b804e001c2058325018a044c035805d006a150c26184bf14ce322400b805300f6099c011827104e600bc119824b00e60022013c0270076150c5338139055500ee013803b0056001c01181d514a2003c3a6815b07e614fc1fb826504c2202c247832f0a4a3004199403b804e00ec01f89068077001c013802300ce003c1f986e108762b2a013c027001100d60118033966e1f6c15b8726804f00cc013803b000e003c3ed8023164a2e6c0118727056e21243dc8067000500ce0198023004e00ec01a807900c60be40b18067045e150a01ac023009e040c04d87148067001c0078023004e2e6c01d8033005e1ee41eb806707e606f2019c767012600cc01181690e4a0adc01a403b810e0102013c027000e241c1558261061e0cba013c03b004e008c0238b2500961c9a023c023008e040c025872d00461c9408181e70e41011e00382ab120e0994130832f16ba095c011801b0e4619cc3388837042608fc025884302d6045c4848c9105f201dc41d80711056011c198849680770aac011803b0e2a012c3ea87d7022e1f842228067124100ee0138051000e008c38d823b0076241c155826105f218d2028c23d02de1fea013c023008200cc0b48725004e012e0038907055609940f0403f804629443a6403d8046020a01cc24b009500ae5fe8023980a001e02680070d71008601c8022800f095c026809714a20084154800b012603fc015803f05a20104408884f0e4a19dc33a884508620dac01e807509be05ec21085eb0bde17ec2e785950afe13641c188f103ca04ac0608006807f025c049825714a2022c00b84270082002c408884f0fae) (ReplayFast.packedGroup 3 0x17040028037007a0072005c00508d6003a004c00d002d001e006800500ce007a002c007055201340058025059a2ac4017800904ca019c01680c5178a0b0c213803d002a0e4c00c81d319060014009835b0675006601c801118ee020a004c0251562013400382cd0552019c013805514d201145d588d90012006453b83d0804f0094005800700ce00bc02682cd0052002401385e718ba1f02014c4a7008a106c05886e0804f009408380fb000e0aa417a804d059a00ec0338ab10012006453b83d1067623640098063182500960188041007e05bc01280710f8100960038031004a010403d827302de05b40b5806504e2)) (q (ReplayFast.packedGroup 2 0x3c03b808712b2018c46c8b2d01ae07ac253830480130004004802304c20014132807f006e019c0078077010d00260028001006e00241558063181204c2004c005002e001e1798001000a00dc03480110106012400d4001800a0024003820f000e000c005800505f600844db800500f20b14000400b8016) (ReplayFast.packedGroup 0 0x280010006001c015400580120014000803700ce)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16645 : (runProg 6 (evenMask 217) (s16645,get4 s16645 0) p16645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h64 h78 h91 h96 h106 h109 h112 h120 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u128 := (R (R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124) u127 127)
  have good : Claims4 f s16645 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5571 u112 112) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1119,(R (R Z7726 u64 64) u128 128),Z1119,Z1119⟩,Z2194,Z3801⟩,⟨⟨(R Z280 u78 78),(R (R Z5717 u107 107) u109 109),(R Z280 u78 78),(R Z280 u78 78)⟩,Z1407,Z2576,(R (R Z4457 u96 96) u124 124)⟩,⟨⟨(R u14 Z606 14),Z6775,(R u14 Z606 14),(R u14 Z606 14)⟩,(R u16 Z1609 16),(R u117 Z2848 117),(R Z5060 u96 96)⟩,⟨⟨Z888,Z7178,Z888,Z888⟩,Z1946,Z3469,(R Z5292 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5603 u96 96) u115 115),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1158,Z7806,Z1158,Z1158⟩,Z2319,Z3860⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R (R (R Z5795 u107 107) u109 109) u127 127),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,(R (R Z1496 u89 89) u125 125),Z2677,(R (R Z4672 u112 112) u127 127)⟩,⟨⟨(R u16 (R u14 Z665 14) 16),(R (R Z6882 u64 64) u128 128),(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,Z1735,(R u57 Z2953 57),(R (R Z5118 u96 96) u107 107)⟩,⟨⟨(R u4 Z978 4),(R (R Z7331 u64 64) u128 128),(R u4 Z978 4),(R u4 Z978 4)⟩,Z1972,Z3570,(R (R Z5343 u96 96) u107 107)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5630 u96 96) u109 109),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1203,(R (R Z7848 u64 64) u128 128),Z1203,Z1203⟩,Z2402,Z3885⟩,⟨⟨(R u14 Z452 14),(R (R (R Z5834 u109 109) u120 120) u127 127),(R u14 Z452 14),(R u14 Z452 14)⟩,(R u14 Z1514 14),(R u117 Z2740 117),(R Z4972 u112 112)⟩,⟨⟨(R u16 Z715 16),(R (R Z6981 u64 64) u128 128),(R u16 Z715 16),(R u16 Z715 16)⟩,(R u4 Z1825 4),(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R Z5171 u109 109) u127 127)⟩,⟨⟨(R u68 Z1016 68),(R (R Z7397 u64 64) u128 128),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2012,Z3633,(R (R Z5396 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z5646 u96 96) u115 115) u127 127),(R u1 Z186 1),(R u1 Z186 1)⟩,Z1326,Z2418,(R Z4204 u96 96)⟩,⟨⟨(R u4 Z555 4),(R (R Z6489 u64 64) u128 128),(R u4 Z555 4),(R u4 Z555 4)⟩,Z1556,(R u117 Z2784 117),(R (R Z5021 u107 107) u109 109)⟩,⟨⟨(R Z754 u80 80),Z7056,(R Z754 u80 80),(R Z754 u80 80)⟩,(R u68 Z1862 68),Z3357,(R (R Z5238 u96 96) u107 107)⟩,⟨⟨Z1088,Z7639,Z1088,Z1088⟩,Z2053,Z3729,(R (R Z5520 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5586 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1124,(R (R Z7740 u64 64) u128 128),Z1124,Z1124⟩,(R Z2210 u59 59),Z3809⟩,⟨⟨Z306,(R (R Z5725 u109 109) u112 112),Z306,Z306⟩,(R u91 Z1422 91),(R (R Z2607 u113 113) u122 122),(R (R Z4465 u96 96) u127 127)⟩,⟨⟨Z639,(R (R Z6805 u64 64) u128 128),Z639,Z639⟩,Z1617,(R Z2883 u64 64),(R Z5066 u112 112)⟩,⟨⟨Z908,(R (R Z7237 u64 64) u128 128),Z908,Z908⟩,Z1952,Z3491,(R (R Z5297 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5607 u96 96) u127 127),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1165,Z7824,Z1165,Z1165⟩,Z2350,Z3873⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5799 u107 107) u112 112) u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,Z1500,(R (R (R Z2717 u115 115) u120 120) u124 124),Z4909⟩,⟨⟨(R u14 Z669 14),(R (R Z6900 u64 64) u128 128),(R u14 Z669 14),(R u14 Z669 14)⟩,(R u106 Z1749 106),(R (R Z3074 u59 59) u64 64),(R (R Z5124 u96 96) u124 124)⟩,⟨⟨(R u4 Z986 4),(R (R Z7342 u64 64) u128 128),(R u4 Z986 4),(R u4 Z986 4)⟩,Z1976,Z3585,(R (R Z5349 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z5634 u96 96) u112 112) u120 120),(R u68 Z162 68),(R u68 Z162 68)⟩,(R Z1229 u96 96),Z2406,Z4060⟩,⟨⟨(R Z487 u78 78),(R (R Z5842 u112 112) u127 127),(R Z487 u78 78),(R Z487 u78 78)⟩,(R u14 Z1519 14),(R u117 Z2751 117),(R Z4979 u96 96)⟩,⟨⟨Z723,Z7006,Z723,Z723⟩,(R u4 Z1833 4),(R (R Z3232 u59 59) u64 64),(R (R Z5177 u112 112) u127 127)⟩,⟨⟨(R u53 Z1038 53),(R (R Z7511 u64 64) u128 128),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2023,Z3641,(R Z5401 u112 112)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5650 u96 96) u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,(R (R Z1337 u89 89) u122 122),(R (R (R (R Z2450 u107 107) u109 109) u112 112) u127 127),(R Z4425 u96 96)⟩,⟨⟨(R u16 (R u4 Z563 4) 16),Z6725,(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,Z1563,(R u117 Z2788 117),(R (R Z5029 u109 109) u112 112)⟩,⟨⟨(R u16 (R u14 Z762 14) 16),(R (R Z7067 u64 64) u128 128),(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,(R u53 Z1874 53),Z3388,(R (R Z5243 u96 96) u120 120)⟩,⟨⟨Z1100,(R (R Z7651 u64 64) u128 128),Z1100,Z1100⟩,(R (R Z2080 u112 112) u120 120),Z3737,(R (R Z5552 u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5591 u96 96) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1128,(R (R Z7762 u64 64) u128 128),Z1128,Z1128⟩,Z2248,Z3828⟩,⟨⟨Z330,(R (R Z5734 u112 112) u120 120),Z330,Z330⟩,Z1469,Z2623,(R (R Z4593 u107 107) u112 112)⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z6828 u64 64) u128 128),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,(R Z1628 u64 64),(R u57 Z2918 57),(R Z5075 u96 96)⟩,⟨⟨Z917,Z7272,Z917,Z917⟩,Z1963,Z3505,(R (R Z5303 u115 115) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z5622 u96 96) u107 107) u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1180,Z7834,Z1180,Z1180⟩,(R u14 Z2357 14),Z3877⟩,⟨⟨(R u68 Z379 68),(R (R (R Z5815 u107 107) u124 124) u127 127),(R u68 Z379 68),(R u68 Z379 68)⟩,Z1504,(R u53 Z2725 53),Z4923⟩,⟨⟨(R u16 Z707 16),Z6922,(R u16 Z707 16),(R u16 Z707 16)⟩,Z1773,(R u57 (R u53 Z3122 53) 57),(R Z5134 u120 120)⟩,⟨⟨(R u68 Z999 68),Z7359,(R u68 Z999 68),(R u68 Z999 68)⟩,Z1986,Z3593,(R Z5369 u120 120)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5638 u96 96) u115 115),(R u68 Z168 68),(R u68 Z168 68)⟩,(R (R Z1233 u96 96) u120 120),Z2410,(R Z4096 u112 112)⟩,⟨⟨(R Z518 u27 27),(R (R (R Z5846 u112 112) u115 115) u127 127),(R Z518 u27 27),(R Z518 u27 27)⟩,Z1535,(R u53 Z2755 53),(R (R Z4987 u96 96) u120 120)⟩,⟨⟨Z745,(R (R Z7026 u64 64) u128 128),Z745,Z745⟩,(R u4 Z1838 4),(R Z3237 u59 59),(R Z5200 u109 109)⟩,⟨⟨(R u117 Z1059 117),Z7541,(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2028,Z3682,(R Z5509 u96 96)⟩⟩,⟨⟨⟨Z225,(R (R Z5680 u109 109) u112 112),Z225,Z225⟩,(R u123 (R u91 Z1374 91) 123),(R u16 Z2461 16),(R (R Z4437 u96 96) u109 109)⟩,⟨⟨(R u68 Z580 68),Z6738,(R u68 Z580 68),(R u68 Z580 68)⟩,Z1573,(R u53 Z2808 53),(R (R Z5037 u112 112) u115 115)⟩,⟨⟨(R u16 Z783 16),(R (R Z7136 u64 64) u128 128),(R u16 Z783 16),(R u16 Z783 16)⟩,(R u117 Z1900 117),Z3415,(R Z5250 u109 109)⟩,⟨⟨Z1107,(R (R Z7677 u64 64) u128 128),Z1107,Z1107⟩,(R u106 Z2173 106),Z3756,(R (R Z5559 u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5597 u96 96) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1137,(R (R Z7793 u64 64) u128 128),Z1137,Z1137⟩,(R Z2264 u42 42),Z3837⟩,⟨⟨(R u4 Z341 4),(R (R (R Z5789 u107 107) u109 109) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,Z1473,Z2666,(R (R Z4636 u109 109) u120 120)⟩,⟨⟨(R u16 (R u14 Z655 14) 16),(R (R Z6862 u64 64) u128 128),(R u16 (R u14 Z655 14) 16),(R u16 (R u14 Z655 14) 16)⟩,(R (R Z1706 u105 105) u113 113),(R u57 Z2947 57),(R Z5108 u112 112)⟩,⟨⟨(R Z966 u115 115),(R (R Z7289 u64 64) u128 128),(R Z966 u115 115),(R Z966 u115 115)⟩,Z1967,Z3540,(R Z5333 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5626 u96 96) u109 109),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1186,(R (R Z7841 u64 64) u128 128),Z1186,Z1186⟩,(R u14 Z2368 14),Z3881⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5819 u109 109) u112 112) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u14 Z1510 14),(R u53 Z2732 53),(R Z4939 u96 96)⟩,⟨⟨(R u16 Z711 16),(R (R Z6958 u64 64) u128 128),(R u16 Z711 16),(R u16 Z711 16)⟩,(R Z1813 u107 107),(R Z3181 u64 64),(R (R Z5164 u107 107) u127 127)⟩,⟨⟨(R u68 Z1010 68),(R (R Z7387 u64 64) u128 128),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2008,Z3613,(R (R Z5389 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5642 u96 96) u127 127),(R u68 Z172 68),(R u68 Z172 68)⟩,Z1300,Z2414,(R Z4120 u127 127)⟩,⟨⟨Z546,(R (R Z5850 u112 112) u124 124),Z546,Z546⟩,(R (R Z1550 u78 78) u96 96),(R u53 Z2760 53),(R Z4995 u112 112)⟩,⟨⟨Z750,(R (R Z7035 u64 64) u128 128),Z750,Z750⟩,(R u68 Z1854 68),Z3351,(R Z5228 u112 112)⟩,⟨⟨(R u117 Z1067 117),(R (R Z7596 u64 64) u128 128),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2033,Z3696,(R (R Z5516 u96 96) u115 115)⟩⟩,⟨⟨⟨Z270,(R (R Z5690 u112 112) u124 124),Z270,Z270⟩,(R u123 (R u91 Z1386 91) 123),(R u16 Z2472 16),(R (R Z4444 u96 96) u112 112)⟩,⟨⟨(R u68 Z592 68),(R (R Z6747 u64 64) u128 128),(R u68 Z592 68),(R u68 Z592 68)⟩,(R u91 Z1596 91),(R u53 Z2818 53),(R (R Z5041 u112 112) u127 127)⟩,⟨⟨Z864,(R (R Z7166 u64 64) u128 128),Z864,Z864⟩,(R u117 Z1913 117),Z3427,(R (R Z5281 u107 107) u120 120)⟩,⟨⟨Z1114,(R (R Z7687 u64 64) u128 128),Z1114,Z1114⟩,(R (R u106 (R Z2183 u105 105) 106) u122 122),Z3776,(R (R Z5567 u112 112) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5582 u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1120,(R (R Z7729 u64 64) u128 128),Z1120,Z1120⟩,Z2196,Z3803⟩,⟨⟨Z281,(R (R Z5718 u107 107) u112 112),Z281,Z281⟩,(R Z1415 u27 27),Z2582,(R (R Z4459 u96 96) u124 124)⟩,⟨⟨(R u14 Z609 14),Z6776,(R u14 Z609 14),(R u14 Z609 14)⟩,Z1611,Z2878,Z5061⟩,⟨⟨Z895,Z7185,Z895,Z895⟩,Z1948,Z3471,(R (R Z5294 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5604 u96 96) u120 120),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1162,Z7810,Z1162,Z1162⟩,Z2320,Z3861⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R (R Z5796 u107 107) u112 112),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,(R Z1497 u125 125),Z2678,(R (R Z4720 u120 120) u127 127)⟩,⟨⟨(R u16 (R u14 Z666 14) 16),(R (R Z6883 u64 64) u128 128),(R u16 (R u14 Z666 14) 16),(R u16 (R u14 Z666 14) 16)⟩,(R u106 Z1743 106),(R u57 Z2955 57),(R (R Z5119 u96 96) u109 109)⟩,⟨⟨(R u4 Z980 4),Z7332,(R u4 Z980 4),(R u4 Z980 4)⟩,Z1973,Z3581,(R (R Z5344 u96 96) u109 109)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z5631 u96 96) u109 109) u127 127),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1205,(R (R Z7850 u64 64) u128 128),Z1205,Z1205⟩,Z2403,Z3886⟩,⟨⟨(R Z464 u42 42),(R (R Z5837 u109 109) u127 127),(R Z464 u42 42),(R Z464 u42 42)⟩,Z1515,(R u117 Z2741 117),(R Z4975 u120 120)⟩,⟨⟨Z716,(R (R Z6991 u64 64) u128 128),Z716,Z716⟩,(R u4 Z1827 4),(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R Z5174 u112 112) u120 120)⟩,⟨⟨Z1023,(R (R Z7500 u64 64) u128 128),Z1023,Z1023⟩,Z2018,Z3635,(R (R Z5398 u112 112) u115 115)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z5647 u96 96) u120 120) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,Z1328,Z2420,(R Z4240 u120 120)⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R Z6565 u64 64) u128 128),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,Z1557,(R u117 Z2785 117),(R (R Z5022 u107 107) u112 112)⟩,⟨⟨(R Z755 u80 80),Z7058,(R Z755 u80 80),(R Z755 u80 80)⟩,(R u68 Z1863 68),Z3359,(R (R Z5239 u96 96) u109 109)⟩,⟨⟨Z1093,(R (R Z7642 u64 64) u128 128),Z1093,Z1093⟩,(R (R Z2077 u112 112) u120 120),Z3732,(R Z5525 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5587 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1125,(R (R Z7747 u64 64) u128 128),Z1125,Z1125⟩,(R Z2212 u59 59),Z3823⟩,⟨⟨Z327,(R (R Z5728 u109 109) u120 120),Z327,Z327⟩,(R u91 Z1423 91),(R (R Z2608 u113 113) u122 122),(R (R Z4467 u96 96) u127 127)⟩,⟨⟨(R Z646 u78 78),(R (R Z6817 u64 64) u128 128),(R Z646 u78 78),(R Z646 u78 78)⟩,(R u16 Z1618 16),(R Z2884 u64 64),(R Z5070 u124 124)⟩,⟨⟨Z911,Z7244,Z911,Z911⟩,Z1954,Z3495,(R Z5298 u115 115)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z5617 u96 96) u107 107) u109 109),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1166,(R (R Z7829 u64 64) u128 128),Z1166,Z1166⟩,Z2351,Z3874⟩,⟨⟨(R u68 Z367 68),(R (R Z5800 u107 107) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,Z1501,(R (R Z2718 u120 120) u124 124),(R Z4913 u109 109)⟩,⟨⟨(R u14 Z677 14),Z6901,(R u14 Z677 14),(R u14 Z677 14)⟩,(R u106 Z1755 106),(R (R Z3075 u59 59) u64 64),(R Z5125 u96 96)⟩,⟨⟨(R u4 Z987 4),Z7343,(R u4 Z987 4),(R u4 Z987 4)⟩,Z1977,Z3586,(R Z5350 u96 96)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z5635 u96 96) u112 112) u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,(R (R Z1230 u96 96) u120 120),Z2407,Z4068⟩,⟨⟨(R Z514 u27 27),(R (R (R Z5843 u112 112) u115 115) u120 120),(R Z514 u27 27),(R Z514 u27 27)⟩,(R u14 Z1520 14),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R Z4982 u96 96) u107 107)⟩,⟨⟨Z742,(R (R Z7008 u64 64) u128 128),Z742,Z742⟩,(R u4 Z1834 4),(R (R Z3233 u59 59) u64 64),(R Z5188 u120 120)⟩,⟨⟨(R u117 Z1053 117),Z7518,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2025,Z3642,(R (R Z5402 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R (R Z5651 u96 96) u124 124) u127 127),(R u65 Z212 65),(R u65 Z212 65)⟩,(R (R Z1338 u89 89) u122 122),(R (R (R Z2451 u109 109) u112 112) u127 127),(R Z4427 u96 96)⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R (R Z6730 u64 64) u128 128),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,Z1567,(R u117 Z2789 117),(R (R Z5032 u109 109) u120 120)⟩,⟨⟨(R u16 (R u14 Z771 14) 16),Z7114,(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,(R u53 Z1879 53),Z3390,(R (R Z5244 u96 96) u124 124)⟩,⟨⟨Z1101,(R (R Z7659 u64 64) u128 128),Z1101,Z1101⟩,(R (R Z2081 u112 112) u120 120),Z3738,(R (R Z5555 u107 107) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5592 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1129,(R (R Z7765 u64 64) u128 128),Z1129,Z1129⟩,Z2249,Z3829⟩,⟨⟨(R u4 Z335 4),(R (R Z5735 u112 112) u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,Z1470,(R Z2634 u59 59),(R (R Z4595 u107 107) u112 112)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z6838 u64 64) u128 128),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,Z1659,(R u57 Z2927 57),(R Z5081 u112 112)⟩,⟨⟨(R Z938 u27 27),Z7273,(R Z938 u27 27),(R Z938 u27 27)⟩,Z1964,Z3527,(R (R Z5304 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5623 u96 96) u107 107),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1181,Z7835,Z1181,Z1181⟩,(R u14 Z2358 14),Z3878⟩,⟨⟨Z387,(R (R Z5816 u107 107) u127 127),Z387,Z387⟩,(R u14 Z1506 14),(R u53 Z2728 53),(R Z4924 u96 96)⟩,⟨⟨(R u16 Z708 16),Z6923,(R u16 Z708 16),(R u16 Z708 16)⟩,Z1782,(R u57 (R u53 Z3123 53) 57),(R (R Z5157 u107 107) u109 109)⟩,⟨⟨(R u68 Z1002 68),(R (R Z7361 u64 64) u128 128),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z1995,Z3594,(R (R Z5382 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5639 u96 96) u120 120),(R u68 Z169 68),(R u68 Z169 68)⟩,(R (R Z1234 u96 96) u120 120),Z2411,(R Z4108 u120 120)⟩,⟨⟨(R Z519 u27 27),(R (R (R Z5847 u112 112) u120 120) u124 124),(R Z519 u27 27),(R Z519 u27 27)⟩,Z1544,(R u53 Z2756 53),(R (R Z4988 u96 96) u124 124)⟩,⟨⟨Z746,Z7028,Z746,Z746⟩,(R u68 Z1848 68),Z3331,(R Z5201 u112 112)⟩,⟨⟨(R u117 Z1062 117),(R (R Z7563 u64 64) u128 128),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2029,Z3684,(R (R Z5512 u96 96) u107 107)⟩⟩,⟨⟨⟨Z228,(R Z5685 u109 109),Z228,Z228⟩,(R u123 (R u91 Z1376 91) 123),(R u16 Z2463 16),(R (R Z4439 u96 96) u109 109)⟩,⟨⟨(R u68 Z581 68),Z6740,(R u68 Z581 68),(R u68 Z581 68)⟩,(R u91 Z1590 91),(R u53 Z2809 53),(R (R Z5038 u112 112) u120 120)⟩,⟨⟨(R u1 Z814 1),(R (R Z7144 u64 64) u128 128),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u117 Z1903 117),Z3422,(R Z5251 u112 112)⟩,⟨⟨Z1108,(R (R Z7681 u64 64) u128 128),Z1108,Z1108⟩,(R u106 Z2175 106),Z3758,(R (R Z5562 u109 109) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5599 u96 96) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1146,(R (R Z7795 u64 64) u128 128),Z1146,Z1146⟩,(R (R (R Z2293 u107 107) u112 112) u124 124),Z3854⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R (R (R Z5792 u107 107) u109 109) u120 120),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,Z1476,Z2667,(R Z4644 u109 109)⟩,⟨⟨(R u16 (R u14 Z656 14) 16),(R (R Z6873 u64 64) u128 128),(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,Z1712,(R u57 Z2948 57),(R Z5111 u120 120)⟩,⟨⟨Z970,(R (R Z7291 u64 64) u128 128),Z970,Z970⟩,Z1968,Z3547,(R Z5336 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z5627 u96 96) u109 109) u115 115),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1191,(R (R Z7842 u64 64) u128 128),Z1191,Z1191⟩,(R u106 Z2391 106),Z3882⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5820 u109 109) u112 112) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1511,(R u53 Z2735 53),(R Z4945 u112 112)⟩,⟨⟨(R u16 Z712 16),(R (R Z6970 u64 64) u128 128),(R u16 Z712 16),(R u16 Z712 16)⟩,(R (R Z1816 u107 107) u115 115),(R Z3182 u64 64),(R (R Z5165 u109 109) u112 112)⟩,⟨⟨(R u68 Z1012 68),(R (R Z7391 u64 64) u128 128),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2009,Z3614,(R (R Z5390 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z5643 u96 96) u115 115) u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,Z1302,Z2415,Z4124⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5851 u112 112) u124 124) u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,(R (R Z1552 u78 78) u96 96),(R u53 Z2761 53),(R Z5004 u109 109)⟩,⟨⟨Z751,(R (R Z7036 u64 64) u128 128),Z751,Z751⟩,(R u68 Z1857 68),Z3352,(R Z5231 u120 120)⟩,⟨⟨(R u117 Z1069 117),(R (R Z7604 u64 64) u128 128),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2038,Z3719,(R (R Z5517 u96 96) u120 120)⟩⟩,⟨⟨⟨(R Z275 u78 78),(R Z5691 u112 112),(R Z275 u78 78),(R Z275 u78 78)⟩,(R u123 (R u91 Z1387 91) 123),(R Z2475 u64 64),(R (R Z4453 u96 96) u120 120)⟩,⟨⟨Z599,(R (R Z6763 u64 64) u128 128),Z599,Z599⟩,(R (R Z1603 u96 96) u127 127),(R u53 Z2819 53),(R Z5043 u120 120)⟩,⟨⟨Z882,(R (R Z7169 u64 64) u128 128),Z882,Z882⟩,Z1924,Z3428,(R (R Z5285 u109 109) u112 112)⟩,⟨⟨Z1116,(R (R Z7696 u64 64) u128 128),Z1116,Z1116⟩,(R (R u106 (R Z2185 u105 105) 106) u122 122),Z3780,(R (R Z5568 u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5583 u120 120) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1122,(R (R Z7731 u64 64) u128 128),Z1122,Z1122⟩,Z2198,Z3805⟩,⟨⟨Z302,(R (R Z5721 u107 107) u120 120),Z302,Z302⟩,(R Z1419 u27 27),Z2585,(R Z4461 u96 96)⟩,⟨⟨Z615,(R (R Z6778 u64 64) u128 128),Z615,Z615⟩,(R u16 Z1612 16),(R Z2880 u64 64),(R Z5064 u107 107)⟩,⟨⟨Z899,(R (R Z7187 u64 64) u128 128),Z899,Z899⟩,Z1949,Z3472,(R (R Z5295 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5605 u96 96) u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1163,(R (R Z7817 u64 64) u128 128),Z1163,Z1163⟩,Z2321,Z3866⟩,⟨⟨(R u4 Z353 4),(R (R (R Z5797 u107 107) u112 112) u115 115),(R u4 Z353 4),(R u4 Z353 4)⟩,(R (R Z1498 u89 89) u125 125),(R (R (R Z2713 u115 115) u120 120) u124 124),(R Z4732 u127 127)⟩,⟨⟨(R u16 (R u14 Z667 14) 16),Z6890,(R u16 (R u14 Z667 14) 16),(R u16 (R u14 Z667 14) 16)⟩,Z1744,Z3072,(R (R Z5120 u96 96) u112 112)⟩,⟨⟨(R u4 Z982 4),Z7333,(R u4 Z982 4),(R u4 Z982 4)⟩,Z1974,Z3582,(R (R Z5345 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5632 u96 96) u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1207,(R (R Z7852 u64 64) u128 128),Z1207,Z1207⟩,Z2404,Z4052⟩,⟨⟨(R u106 Z476 106),(R (R Z5838 u112 112) u115 115),(R u106 Z476 106),(R u106 Z476 106)⟩,(R u14 Z1516 14),(R u117 Z2744 117),Z4977⟩,⟨⟨Z717,Z6995,Z717,Z717⟩,(R u4 Z1828 4),(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R Z5175 u112 112) u124 124)⟩,⟨⟨(R u53 Z1027 53),Z7508,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2020,Z3637,(R (R Z5399 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5648 u96 96) u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,Z1331,Z2421,(R Z4396 u112 112)⟩,⟨⟨(R u4 Z560 4),Z6719,(R u4 Z560 4),(R u4 Z560 4)⟩,Z1561,(R u117 Z2786 117),(R (R Z5025 u107 107) u120 120)⟩,⟨⟨(R Z756 u80 80),Z7064,(R Z756 u80 80),(R Z756 u80 80)⟩,(R u68 Z1864 68),Z3382,(R (R Z5240 u96 96) u112 112)⟩,⟨⟨Z1097,Z7643,Z1097,Z1097⟩,(R Z2078 u112 112),Z3733,(R Z5538 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5589 u96 96) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1126,(R (R Z7753 u64 64) u128 128),Z1126,Z1126⟩,Z2242,Z3826⟩,⟨⟨Z328,(R Z5730 u109 109),Z328,Z328⟩,(R (R Z1446 u96 96) u124 124),(R (R Z2610 u113 113) u122 122),(R Z4520 u107 107)⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z6819,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,(R u16 Z1620 16),(R Z2885 u64 64),Z5071⟩,⟨⟨Z913,(R (R Z7256 u64 64) u128 128),Z913,Z913⟩,Z1959,Z3501,(R Z5299 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z5618 u96 96) u107 107) u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1176,(R (R Z7831 u64 64) u128 128),Z1176,Z1176⟩,(R u14 Z2352 14),Z3875⟩,⟨⟨(R u68 Z372 68),(R (R (R Z5801 u107 107) u112 112) u127 127),(R u68 Z372 68),(R u68 Z372 68)⟩,Z1502,(R u53 Z2721 53),(R Z4914 u112 112)⟩,⟨⟨Z705,Z6914,Z705,Z705⟩,Z1761,(R u57 (R u53 Z3110 53) 57),(R (R Z5126 u96 96) u127 127)⟩,⟨⟨(R u4 Z989 4),(R (R Z7352 u64 64) u128 128),(R u4 Z989 4),(R u4 Z989 4)⟩,Z1982,Z3589,(R (R Z5351 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5636 u96 96) u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,(R Z1231 u120 120),Z2408,(R Z4072 u96 96)⟩,⟨⟨Z515,(R (R (R Z5844 u112 112) u115 115) u124 124),Z515,Z515⟩,Z1531,Z2753,(R (R Z4983 u96 96) u109 109)⟩,⟨⟨Z743,(R (R Z7015 u64 64) u128 128),Z743,Z743⟩,(R u4 Z1836 4),(R (R Z3234 u59 59) u64 64),(R (R Z5189 u120 120) u127 127)⟩,⟨⟨(R u117 Z1056 117),(R (R Z7530 u64 64) u128 128),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2026,Z3651,(R (R Z5408 u115 115) u120 120)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z5652 u96 96) u127 127),(R u65 Z218 65),(R u65 Z218 65)⟩,(R (R Z1339 u89 89) u122 122),(R u16 Z2458 16),(R Z4428 u96 96)⟩,⟨⟨(R u4 Z566 4),Z6732,(R u4 Z566 4),(R u4 Z566 4)⟩,Z1568,Z2806,(R Z5034 u109 109)⟩,⟨⟨(R u16 (R u14 Z773 14) 16),(R (R Z7117 u64 64) u128 128),(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,(R u53 Z1885 53),Z3412,(R Z5245 u96 96)⟩,⟨⟨Z1102,(R (R Z7666 u64 64) u128 128),Z1102,Z1102⟩,(R (R Z2082 u112 112) u120 120),Z3739,(R (R Z5556 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5594 u96 96) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1134,(R (R Z7767 u64 64) u128 128),Z1134,Z1134⟩,Z2250,Z3830⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R Z5736 u112 112),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,Z1471,(R Z2635 u59 59),(R (R Z4620 u107 107) u127 127)⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R (R Z6847 u64 64) u128 128),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,(R u1 Z1663 1),(R u57 Z2928 57),(R Z5102 u96 96)⟩,⟨⟨Z940,Z7275,Z940,Z940⟩,Z1965,Z3531,(R Z5308 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z5624 u96 96) u107 107) u127 127),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1182,(R (R Z7836 u64 64) u128 128),Z1182,Z1182⟩,(R u14 Z2363 14),Z3879⟩,⟨⟨(R u1 Z389 1),(R (R Z5817 u109 109) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1507,(R u53 Z2729 53),(R Z4933 u120 120)⟩,⟨⟨(R u16 Z709 16),Z6929,(R u16 Z709 16),(R u16 Z709 16)⟩,Z1787,(R Z3179 u64 64),(R (R Z5158 u107 107) u112 112)⟩,⟨⟨(R u68 Z1004 68),Z7367,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z1998,Z3595,(R (R Z5383 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5640 u96 96) u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,(R u57 Z1242 57),Z2412,Z4116⟩,⟨⟨(R u91 Z531 91),(R (R Z5848 u112 112) u120 120),(R u91 Z531 91),(R u91 Z531 91)⟩,(R (R Z1547 u78 78) u96 96),(R u53 Z2757 53),(R Z4989 u96 96)⟩,⟨⟨Z747,(R (R Z7030 u64 64) u128 128),Z747,Z747⟩,(R u68 Z1851 68),Z3337,(R Z5222 u96 96)⟩,⟨⟨(R u117 Z1064 117),(R (R Z7566 u64 64) u128 128),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2030,Z3689,(R (R Z5513 u96 96) u109 109)⟩⟩,⟨⟨⟨(R u14 Z248 14),(R Z5687 u112 112),(R u14 Z248 14),(R u14 Z248 14)⟩,(R u123 (R u91 Z1377 91) 123),(R u16 Z2467 16),(R (R Z4441 u96 96) u112 112)⟩,⟨⟨(R u68 Z586 68),Z6744,(R u68 Z586 68),(R u68 Z586 68)⟩,(R u91 Z1591 91),(R u53 Z2810 53),(R (R Z5039 u112 112) u124 124)⟩,⟨⟨(R u65 Z840 65),(R (R Z7151 u64 64) u128 128),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u117 Z1907 117),Z3424,(R Z5254 u120 120)⟩,⟨⟨Z1110,(R (R Z7684 u64 64) u128 128),Z1110,Z1110⟩,(R u106 Z2177 106),Z3762,(R Z5564 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5600 u96 96) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1152,(R (R Z7796 u64 64) u128 128),Z1152,Z1152⟩,Z2316,Z3858⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5793 u107 107) u109 109) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,Z1481,Z2668,(R (R Z4669 u112 112) u127 127)⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R (R Z6877 u64 64) u128 128),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,Z1724,(R u57 Z2950 57),Z5113⟩,⟨⟨(R u4 Z973 4),(R (R Z7292 u64 64) u128 128),(R u4 Z973 4),(R u4 Z973 4)⟩,Z1970,Z3548,(R Z5340 u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z5628 u96 96) u109 109) u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1197,(R (R Z7845 u64 64) u128 128),Z1197,Z1197⟩,(R (R (R Z2398 u78 78) u109 109) u112 112),Z3883⟩,⟨⟨(R u65 Z424 65),(R (R Z5821 u109 109) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u14 Z1512 14),(R u53 Z2736 53),(R Z4948 u120 120)⟩,⟨⟨(R u16 Z713 16),Z6976,(R u16 Z713 16),(R u16 Z713 16)⟩,Z1818,Z3183,(R (R Z5168 u109 109) u120 120)⟩,⟨⟨(R u68 Z1013 68),(R (R Z7394 u64 64) u128 128),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2010,Z3620,(R (R Z5393 u109 109) u120 120)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z5644 u96 96) u115 115) u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,Z1313,Z2416,(R Z4140 u96 96)⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R Z5852 u112 112) u127 127),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,Z1553,(R u53 Z2762 53),(R Z5005 u112 112)⟩,⟨⟨(R Z752 u80 80),Z7042,(R Z752 u80 80),(R Z752 u80 80)⟩,(R u68 Z1859 68),Z3353,(R Z5234 u127 127)⟩,⟨⟨Z1070,(R (R Z7629 u64 64) u128 128),Z1070,Z1070⟩,Z2044,Z3725,(R (R Z5518 u96 96) u124 124)⟩⟩,⟨⟨⟨(R Z276 u78 78),(R (R Z5692 u112 112) u127 127),(R Z276 u78 78),(R Z276 u78 78)⟩,(R u91 (R Z1388 u89 89) 91),(R u57 (R u53 Z2512 53) 57),(R (R Z4455 u96 96) u120 120)⟩,⟨⟨(R u14 Z602 14),Z6767,(R u14 Z602 14),(R u14 Z602 14)⟩,Z1607,(R u53 Z2820 53),(R Z5052 u120 120)⟩,⟨⟨Z885,(R (R Z7171 u64 64) u128 128),Z885,Z885⟩,Z1928,Z3430,(R Z5286 u109 109)⟩,⟨⟨Z1117,(R (R Z7704 u64 64) u128 128),Z1117,Z1117⟩,(R (R u106 (R Z2186 u105 105) 106) u122 122),Z3787,(R (R Z5569 u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5584 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1123,(R (R Z7732 u64 64) u128 128),Z1123,Z1123⟩,Z2207,Z3806⟩,⟨⟨Z303,(R (R Z5724 u107 107) u127 127),Z303,Z303⟩,Z1420,Z2602,(R Z4463 u96 96)⟩,⟨⟨Z637,Z6798,Z637,Z637⟩,(R u16 Z1614 16),(R Z2881 u64 64),(R Z5065 u109 109)⟩,⟨⟨Z901,(R (R Z7226 u64 64) u128 128),Z901,Z901⟩,Z1950,Z3489,(R Z5296 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5606 u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1164,Z7820,Z1164,Z1164⟩,Z2348,Z3868⟩,⟨⟨(R u68 Z361 68),(R (R (R Z5798 u107 107) u112 112) u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,(R (R Z1499 u89 89) u125 125),(R (R (R Z2714 u115 115) u120 120) u124 124),Z4907⟩,⟨⟨(R u16 (R u14 Z668 14) 16),Z6891,(R u16 (R u14 Z668 14) 16),(R u16 (R u14 Z668 14) 16)⟩,(R u106 Z1746 106),(R (R Z3073 u59 59) u64 64),(R (R Z5123 u96 96) u120 120)⟩,⟨⟨(R u4 Z984 4),Z7339,(R u4 Z984 4),(R u4 Z984 4)⟩,Z1975,Z3583,(R (R Z5348 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z5633 u96 96) u112 112) u115 115),(R u68 Z161 68),(R u68 Z161 68)⟩,Z1208,Z2405,Z4056⟩,⟨⟨(R u106 Z482 106),(R (R Z5840 u112 112) u124 124),(R u106 Z482 106),(R u106 Z482 106)⟩,(R u14 Z1517 14),(R u117 Z2745 117),(R Z4978 u127 127)⟩,⟨⟨Z719,(R (R Z7000 u64 64) u128 128),Z719,Z719⟩,(R u4 Z1831 4),(R (R Z3209 u122 122) u125 125),(R Z5176 u112 112)⟩,⟨⟨(R u53 Z1032 53),Z7510,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2021,Z3639,(R (R Z5400 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R Z5649 u96 96) u120 120) u127 127),(R u65 Z207 65),(R u65 Z207 65)⟩,(R (R Z1336 u89 89) u122 122),(R (R (R (R Z2448 u107 107) u109 109) u112 112) u127 127),Z4416⟩,⟨⟨(R u4 Z561 4),Z6720,(R u4 Z561 4),(R u4 Z561 4)⟩,Z1562,(R u117 Z2787 117),(R (R Z5028 u107 107) u127 127)⟩,⟨⟨(R u16 (R u14 Z761 14) 16),Z7065,(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,Z1871,Z3385,(R Z5241 u96 96)⟩,⟨⟨Z1098,Z7649,Z1098,Z1098⟩,(R Z2079 u120 120),Z3735,(R (R Z5551 u107 107) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5590 u96 96) u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1127,(R (R Z7758 u64 64) u128 128),Z1127,Z1127⟩,Z2247,Z3827⟩,⟨⟨Z329,(R (R Z5731 u109 109) u127 127),Z329,Z329⟩,Z1447,(R (R Z2611 u113 113) u122 122),(R Z4552 u127 127)⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z6825,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,(R u16 Z1623 16),(R u57 Z2917 57),(R Z5072 u127 127)⟩,⟨⟨Z914,(R (R Z7264 u64 64) u128 128),Z914,Z914⟩,Z1961,Z3503,(R Z5300 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z5621 u96 96) u107 107) u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1179,(R (R Z7832 u64 64) u128 128),Z1179,Z1179⟩,Z2356,Z3876⟩,⟨⟨(R u68 Z373 68),(R (R (R Z5813 u107 107) u120 120) u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,(R u14 Z1503 14),(R u53 Z2724 53),(R Z4917 u120 120)⟩,⟨⟨(R u16 Z706 16),(R (R Z6916 u64 64) u128 128),(R u16 Z706 16),(R u16 Z706 16)⟩,Z1765,(R u57 (R u53 Z3116 53) 57),(R Z5131 u112 112)⟩,⟨⟨(R u4 Z990 4),Z7358,(R u4 Z990 4),(R u4 Z990 4)⟩,Z1984,Z3591,(R Z5356 u112 112)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z5637 u96 96) u112 112) u127 127),(R u68 Z167 68),(R u68 Z167 68)⟩,(R (R Z1232 u96 96) u120 120),Z2409,(R Z4092 u109 109)⟩,⟨⟨(R Z517 u27 27),(R (R Z5845 u112 112) u115 115),(R Z517 u27 27),(R Z517 u27 27)⟩,Z1533,(R u53 Z2754 53),(R (R Z4984 u96 96) u112 112)⟩,⟨⟨Z744,(R (R Z7021 u64 64) u128 128),Z744,Z744⟩,(R u4 Z1837 4),(R Z3235 u64 64),(R Z5195 u96 96)⟩,⟨⟨(R u117 Z1058 117),Z7540,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2027,Z3675,(R Z5413 u120 120)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5673 u107 107) u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,(R u91 Z1373 91),Z2459,(R (R Z4436 u96 96) u107 107)⟩,⟨⟨(R u68 Z574 68),Z6734,(R u68 Z574 68),(R u68 Z574 68)⟩,Z1569,(R u53 Z2807 53),(R (R Z5035 u109 109) u127 127)⟩,⟨⟨(R u16 (R u14 Z774 14) 16),Z7133,(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,(R u53 Z1888 53),Z3413,(R (R Z5246 u96 96) u127 127)⟩,⟨⟨Z1104,(R (R Z7672 u64 64) u128 128),Z1104,Z1104⟩,(R u57 Z2095 57),Z3741,(R Z5557 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5596 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1135,(R (R Z7768 u64 64) u128 128),Z1135,Z1135⟩,Z2259,Z3835⟩,⟨⟨(R u4 Z340 4),(R (R Z5737 u112 112) u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,Z1472,(R Z2639 u59 59),(R (R Z4624 u109 109) u112 112)⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R (R Z6855 u64 64) u128 128),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,(R u65 Z1689 65),(R (R u57 Z2929 57) u59 59),(R Z5107 u109 109)⟩,⟨⟨(R u91 Z954 91),Z7280,(R u91 Z954 91),(R u91 Z954 91)⟩,Z1966,Z3534,(R (R Z5309 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z5625 u96 96) u109 109) u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1184,(R (R Z7839 u64 64) u128 128),Z1184,Z1184⟩,(R u14 Z2364 14),Z3880⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5818 u109 109) u112 112) u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u14 Z1508 14),(R u53 Z2731 53),(R Z4936 u127 127)⟩,⟨⟨(R u16 Z710 16),(R (R Z6931 u64 64) u128 128),(R u16 Z710 16),(R u16 Z710 16)⟩,Z1788,(R Z3180 u64 64),(R (R Z5161 u107 107) u120 120)⟩,⟨⟨(R u68 Z1008 68),(R (R Z7369 u64 64) u128 128),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2005,Z3596,(R (R Z5386 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5641 u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,Z1288,Z2413,(R Z4118 u127 127)⟩,⟨⟨(R Z541 u107 107),(R (R (R Z5849 u112 112) u120 120) u127 127),(R Z541 u107 107),(R Z541 u107 107)⟩,(R (R Z1549 u78 78) u96 96),(R u53 Z2758 53),(R (R Z4990 u96 96) u127 127)⟩,⟨⟨Z749,(R (R Z7033 u64 64) u128 128),Z749,Z749⟩,(R u68 Z1853 68),Z3341,(R Z5227 u109 109)⟩,⟨⟨(R u117 Z1065 117),(R (R Z7577 u64 64) u128 128),(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2032,Z3691,(R (R Z5514 u96 96) u112 112)⟩⟩,⟨⟨⟨Z264,(R (R Z5689 u112 112) u120 120),Z264,Z264⟩,(R u123 (R u91 Z1385 91) 123),(R u16 Z2469 16),(R (R Z4443 u96 96) u112 112)⟩,⟨⟨(R u68 Z587 68),Z6745,(R u68 Z587 68),(R u68 Z587 68)⟩,Z1593,(R u53 Z2817 53),(R Z5040 u112 112)⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R (R Z7162 u64 64) u128 128),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,(R u117 Z1909 117),Z3425,(R (R Z5278 u107 107) u112 112)⟩,⟨⟨Z1113,(R (R Z7686 u64 64) u128 128),Z1113,Z1113⟩,(R u106 Z2180 106),Z3763,(R Z5566 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5601 u96 96) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1157,Z7803,Z1157,Z1157⟩,Z2318,Z3859⟩,⟨⟨(R u4 Z347 4),(R (R Z5794 u107 107) u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,(R (R Z1495 u89 89) u125 125),Z2671,(R (R Z4671 u112 112) u127 127)⟩,⟨⟨(R u16 (R u14 Z664 14) 16),(R (R Z6880 u64 64) u128 128),(R u16 (R u14 Z664 14) 16),(R u16 (R u14 Z664 14) 16)⟩,(R Z1734 u42 42),(R u57 Z2951 57),(R Z5115 u96 96)⟩,⟨⟨(R u4 Z976 4),(R (R Z7319 u64 64) u128 128),(R u4 Z976 4),(R u4 Z976 4)⟩,Z1971,Z3550,(R Z5341 u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z5629 u96 96) u109 109) u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1198,(R (R Z7847 u64 64) u128 128),Z1198,Z1198⟩,Z2401,Z3884⟩,⟨⟨Z440,(R (R (R Z5822 u109 109) u112 112) u127 127),Z440,Z440⟩,Z1513,(R u117 Z2737 117),(R Z4966 u96 96)⟩,⟨⟨(R u16 Z714 16),Z6978,(R u16 Z714 16),(R u16 Z714 16)⟩,(R u4 Z1822 4),Z3204,(R Z5170 u109 109)⟩,⟨⟨(R u68 Z1015 68),(R (R Z7396 u64 64) u128 128),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2011,Z3632,(R Z5395 u109 109)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5645 u96 96) u115 115),(R u1 Z176 1),(R u1 Z176 1)⟩,Z1325,Z2417,(R Z4176 u120 120)⟩,⟨⟨(R u4 Z554 4),(R (R Z5859 u120 120) u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,Z1555,(R u53 Z2763 53),(R Z5011 u127 127)⟩,⟨⟨(R Z753 u80 80),Z7048,(R Z753 u80 80),(R Z753 u80 80)⟩,(R u68 Z1860 68),Z3355,(R Z5235 u96 96)⟩,⟨⟨Z1076,(R (R Z7632 u64 64) u128 128),Z1076,Z1076⟩,Z2052,Z3727,(R Z5519 u96 96)⟩⟩,⟨⟨⟨(R Z279 u78 78),(R (R Z5704 u120 120) u127 127),(R Z279 u78 78),(R Z279 u78 78)⟩,Z1394,(R u57 (R u53 Z2518 53) 57),(R (R Z4456 u96 96) u120 120)⟩,⟨⟨(R u14 Z603 14),Z6769,(R u14 Z603 14),(R u14 Z603 14)⟩,Z1608,(R u53 Z2821 53),(R (R Z5053 u120 120) u127 127)⟩,⟨⟨Z887,(R (R Z7172 u64 64) u128 128),Z887,Z887⟩,Z1935,Z3458,(R (R Z5288 u109 109) u120 120)⟩,⟨⟨Z1118,(R (R Z7722 u64 64) u128 128),Z1118,Z1118⟩,Z2191,Z3789,(R Z5570 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16645 ok16645)
