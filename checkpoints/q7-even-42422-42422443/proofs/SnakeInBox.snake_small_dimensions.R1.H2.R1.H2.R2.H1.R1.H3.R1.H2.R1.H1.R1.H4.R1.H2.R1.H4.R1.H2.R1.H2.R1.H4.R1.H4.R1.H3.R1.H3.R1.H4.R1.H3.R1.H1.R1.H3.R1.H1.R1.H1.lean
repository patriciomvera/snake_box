import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s39414 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3244301) (lf 7969741114352389636108) (lf 548869)) (node (lf 55528894341157) (lf 13825515598) (lf 7969885242734605287460) (lf 55528894341157)) (node (lf 14161584323) (lf 139646433263662) (lf 14161584323) (lf 14161584323)) (node (lf 122610245034143) (lf 1022425976594284558) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 7379454317793767374980) (lf 3440955) (lf 7305793436785970806798) (lf 7379454317793767374980)) (node (lf 1417261) (lf 131950455947348) (lf 8117450199120411656248) (lf 1417261)) (node (lf 13893198019) (lf 1035927976699265078) (lf 13893198019) (lf 13893198019)) (node (lf 909387) (lf 1022420479841370138) (lf 909387) (lf 909387))) (node (node (lf 10403094675) (lf 3359079) (lf 792716001010778134) (lf 10403094675)) (node (lf 1482805) (lf 12215107638) (lf 1482805) (lf 1482805)) (node (lf 62127843434513) (lf 17046683748) (lf 62127843434513) (lf 62127843434513)) (node (lf 111225344864161882050265136) (lf 999890383385903142) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12550660251) (lf 138549069389948) (lf 990882084149297184) (lf 12550660251)) (node (lf 101717107974313) (lf 100067101294636) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076798001593970114710) (lf 1144031961552814166) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 1022438074846249028) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1204363) (lf 3227927) (lf 8191201122429109239820) (lf 1204363)) (node (lf 56628540203047) (lf 15436128358) (lf 7010609516003201613862) (lf 56628540203047)) (node (lf 109964384813188) (lf 126455917625396) (lf 109964384813188) (lf 109964384813188)) (node (lf 14765719760) (lf 1022408384810631188) (lf 14765719760) (lf 14765719760))) (node (node (lf 7453250302387237781643) (lf 3211591) (lf 828743699054985236) (lf 7453250302387237781643)) (node (lf 103915728511117) (lf 1080983766262743130) (lf 8191345264005464424508) (lf 103915728511117)) (node (lf 100344827939109294114947084) (lf 9298077849736501100602) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1859755) (lf 138001057775648) (lf 1859755) (lf 1859755))) (node (node (lf 10268876947) (lf 3441009) (lf 6936768487716607623190) (lf 10268876947)) (node (lf 99517816152213) (lf 1294436) (lf 99517816152213) (lf 99517816152213)) (node (lf 16174948553) (lf 1144026463994544204) (lf 16174948553) (lf 16174948553)) (node (lf 974947) (lf 936845486160740400) (lf 974947) (lf 974947))) (node (node (lf 12684845197) (lf 1144008871808172037) (lf 999895880608120864) (lf 12684845197)) (node (lf 94905178115550791936065562) (lf 9298077842039919706156) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232909905995) (lf 1144052852273938532) (lf 52232909905995) (lf 52232909905995)) (node (lf 1007707) (lf 1130524466708447312) (lf 1007707) (lf 1007707)))) (node (node (node (lf 122887) (lf 3227941) (lf 7674521152677973508110) (lf 122887)) (node (lf 3288670247) (lf 963882479369502796) (lf 8560118009296671146032) (lf 3288670247)) (node (lf 8486466157489704943750) (lf 1144013269855141940) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273252903) (lf 1022439171136667668) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9961593089371192508422) (lf 3293521) (lf 6936768486617095995412) (lf 9961593089371192508422)) (node (lf 34637770711055) (lf 1144040758250029158) (lf 7969930296323065118788) (lf 34637770711055)) (node (lf 8707854109071898083468) (lf 131955086458956) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980517101) (lf 124809468690464) (lf 16980517101) (lf 16980517101))) (node (node (lf 118208171532435) (lf 3506557) (lf 7969885235038023893014) (lf 118208171532435)) (node (lf 34638441930775) (lf 1080977170870698062) (lf 34638441930775) (lf 34638441930775)) (node (lf 48933972254741) (lf 963883575726997582) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056403) (lf 1130512370469748792) (lf 2056403) (lf 2056403))) (node (node (lf 122606218076303) (lf 139646432821255) (lf 936857579513495584) (lf 122606218076303)) (node (lf 68723570860077) (lf 981883680853491758) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810525) (lf 1130504670935449612) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 8117206980551277395980) (lf 2089087) (lf 2089087)))) (node (node (node (lf 79791760605869320014184452) (lf 3244337) (lf 7674584203072756809742) (lf 79791760605869320014184452)) (node (lf 12416589993) (lf 981897977524863054) (lf 8117459201921619902512) (lf 12416589993)) (node (lf 14027399365) (lf 139650191573046) (lf 14027399365) (lf 14027399365)) (node (lf 13282128667113555558440) (lf 1022425977131155478) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5435957261) (lf 3359067) (lf 8191210134026410508308) (lf 5435957261)) (node (lf 131953274978448) (lf 112160789856302) (lf 131953274978448) (lf 131953274978448)) (node (lf 131405666967751) (lf 16912449620) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523735087) (lf 1022439172210409508) (lf 8523735087) (lf 8523735087))) (node (node (lf 5972959257) (lf 10604306478) (lf 8117423161029972967450) (lf 5972959257)) (node (lf 135802102669463) (lf 126454441230436) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110882003) (lf 119853479051348) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023543) (lf 1130524465366270012) (lf 2023543) (lf 2023543))) (node (node (lf 158331889188880) (lf 963870384875814966) (lf 8191102056431446442020) (lf 158331889188880)) (node (lf 69823216705583) (lf 16107044910) (lf 69823216705583) (lf 69823216705583)) (node (lf 52232909938767) (lf 1130484879860072462) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195139) (lf 792710503452639244) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548875) (lf 3211535) (lf 7305703363693911605260) (lf 548875)) (node (lf 95119098552483) (lf 688135) (lf 8191345250811324891172) (lf 95119098552483)) (node (lf 1613893) (lf 7527091336166825705524) (lf 1613893) (lf 1613893)) (node (lf 140202699579551) (lf 1022435872199081998) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 2885787659) (lf 3195197) (lf 8117504219226196017166) (lf 2885787659)) (node (lf 26941055082509) (lf 139647037456468) (lf 8560226100085774745656) (lf 26941055082509)) (node (lf 14698504331) (lf 9372026953419035902006) (lf 14698504331) (lf 14698504331)) (node (lf 614443) (lf 1022431474957811738) (lf 614443) (lf 614443))) (node (node (lf 12013723795) (lf 3211625) (lf 972859988789952534) (lf 12013723795)) (node (lf 33538930286629) (lf 1035927980457377846) (lf 33538930286629) (lf 33538930286629)) (node (lf 12396716465226540187664) (lf 138554572243056) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132507057856721) (lf 828759095103651888) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12550627467) (lf 810742499852582956) (lf 891803990382395424) (lf 12550627467)) (node (lf 12416639129) (lf 9371783753541599313964) (lf 12416639129) (lf 12416639129)) (node (lf 1549287205854838808) (lf 9372026971011221946454) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 16443580633) (lf 1022431477910601798) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1597587) (lf 3162395) (lf 7674728317161321299980) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 16107233392) (lf 7674701309857208188966) (lf 88859811120685952419553286)) (node (lf 56630687948871) (lf 7600977391653600460852) (lf 56630687948871) (lf 56630687948871)) (node (lf 811043) (lf 1022418280415428628) (lf 811043) (lf 811043))) (node (node (lf 9887797105876965343236) (lf 3342663) (lf 972858889278324756) (lf 9887797105876965343236)) (node (lf 130303739076749) (lf 1144034161180262490) (lf 7674737351848366751806) (lf 130303739076749)) (node (lf 112713566560397) (lf 9298122885732774887482) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023323630321834) (lf 138001460477984) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1237015) (lf 3424627) (lf 6936804516513626652694) (lf 1237015)) (node (lf 134702591025317) (lf 17046945918) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167571) (lf 8486484170782192386124) (lf 5839167571) (lf 5839167571)) (node (lf 679987) (lf 1022435874480783408) (lf 679987) (lf 679987))) (node (node (lf 14832279693) (lf 1089582) (lf 936849882931986464) (lf 14832279693)) (node (lf 105016045559963) (lf 963864884029325356) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584816600607743361050) (lf 124807858315334) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2056411) (lf 1022438076188426328) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1171591) (lf 3211559) (lf 693632410088325134) (lf 1171591)) (node (lf 3825541157) (lf 1080976069681348684) (lf 7969840213335401267248) (lf 3825541157)) (node (lf 5973286983) (lf 102266795671606) (lf 5973286983) (lf 5973286983)) (node (lf 135805324288199) (lf 137998775877654) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 711647915559436422) (lf 3473749) (lf 7674638249566820237332) (lf 711647915559436422)) (node (lf 1450033) (lf 1144052852743716988) (lf 8560262135479863541828) (lf 1450033)) (node (lf 44535523106831) (lf 117661569302606) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484269) (lf 1022413883442593828) (lf 16980484269) (lf 16980484269))) (node (node (lf 7895918115861830975622) (lf 3441023) (lf 8560226081394077073430) (lf 7895918115861830975622)) (node (lf 34638307581975) (lf 119857371365460) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 9298122896727891165262) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 1022439173552586808) (lf 1728691) (lf 1728691))) (node (node (lf 122608365592727) (lf 12080021511) (lf 990906273405468704) (lf 122608365592727)) (node (lf 103916399665325) (lf 12214255662) (lf 103916399665325) (lf 103916399665325)) (node (lf 68725718556749) (lf 1022424876948422668) (lf 68725718556749) (lf 68725718556749)) (node (lf 140203773386943) (lf 7231790286609372577804) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1384583) (lf 3424565) (lf 8117315068041846112270) (lf 1384583)) (node (lf 1400875) (lf 1080977169327194190) (lf 8191291214212866113584) (lf 1400875)) (node (lf 15638077641) (lf 9298077847537477845046) (lf 15638077641) (lf 15638077641)) (node (lf 132506789404873) (lf 1022435872735952918) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9731956877) (lf 3490139) (lf 8560181044298291658772) (lf 9731956877)) (node (lf 3959857203) (lf 131951999451182) (lf 3959857203) (lf 3959857203)) (node (lf 131406606491847) (lf 126458199326806) (lf 131406606491847) (lf 131406606491847)) (node (lf 16175194319) (lf 1130500274633703462) (lf 16175194319) (lf 16175194319))) (node (node (lf 14563877015) (lf 1294341) (lf 7969885237237047148570) (lf 14563877015)) (node (lf 7010591510958326464662) (lf 1144040759793533030) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653084887) (lf 126450683117652) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986798679) (lf 1022424880303865918) (lf 7986798679) (lf 7986798679))) (node (node (lf 3422855203) (lf 12483338298) (lf 7010555471708161441828) (lf 3422855203)) (node (lf 140200551866527) (lf 981896874993221678) (lf 140200551866527) (lf 140200551866527)) (node (lf 1576329145188270158) (lf 124804099473422) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3326211) (lf 891789696731185164) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138821) (lf 3178773) (lf 8560081960708442816524) (lf 1138821)) (node (lf 6641602578041397330052) (lf 14362402902) (lf 7231916401692590342182) (lf 6641602578041397330052)) (node (lf 55531042054213) (lf 7600896326860307644468) (lf 55531042054213) (lf 55531042054213)) (node (lf 14967087313) (lf 1130525561790906382) (lf 14967087313) (lf 14967087313))) (node (node (lf 10403029131) (lf 3424579) (lf 7969669061156398088212) (lf 10403029131)) (node (lf 90673421238059478307651596) (lf 1080981567239487574) (lf 8560145037491505184828) (lf 90673421238059478307651596)) (node (lf 42336231399437) (lf 12482936890) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056429) (lf 1022439171539320858) (lf 2056429) (lf 2056429))) (node (node (lf 7748434236364146507923) (lf 3359083) (lf 7969732112650693017622) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 102265185271866) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027448521) (lf 8043708269816829296716) (lf 14027448521) (lf 14027448521)) (node (lf 1085498367919587536) (lf 1130506872374657072) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 120407194820755) (lf 11543830572) (lf 1044926379994693664) (lf 120407194820755)) (node (lf 1531963) (lf 117659287601196) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 9298194960918998990938) (lf 14564384969) (lf 14564384969)) (node (lf 135256306680024) (lf 1022438074980466758) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 172037) (lf 3211553) (lf 8560226075896518934540) (lf 172037)) (node (lf 127005875298467) (lf 16912539772) (lf 8117504232420335550502) (lf 127005875298467)) (node (lf 98531217821735768226848774) (lf 9371873829932193398836) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 59930430971941) (lf 1130511268542185492) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 11610988683) (lf 3490125) (lf 6493992585651732906004) (lf 11610988683)) (node (lf 8707709976289488486540) (lf 138547525812324) (lf 8191291221909447508030) (lf 8707709976289488486540)) (node (lf 130306155323533) (lf 9298239979323086733370) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194637) (lf 138001997414432) (lf 7584194637) (lf 7584194637))) (node (node (lf 10256777044238889312262) (lf 3449251) (lf 7010609507207108591638) (lf 10256777044238889312262)) (node (lf 6936804533563976614036) (lf 112160790052940) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134467) (lf 1035940071327170636) (lf 14430134467) (lf 14430134467)) (node (lf 2007267) (lf 1130524464560963632) (lf 2007267) (lf 2007267))) (node (node (lf 120956615032972) (lf 9060384814) (lf 936852081955274784) (lf 120956615032972)) (node (lf 9224227824150620029098) (lf 9298194935630231552044) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733439131) (lf 1022399588180606988) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389566525) (lf 999920070199853148) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 139271) (lf 3375405) (lf 846754799298019342) (lf 139271)) (node (lf 7046897705) (lf 1144026463994478597) (lf 7305766433879904206896) (lf 7046897705)) (node (lf 7047028805) (lf 113261912113206) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394278) (lf 792716004433461270) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 927828394254614662) (lf 3424599) (lf 7305739396888977145876) (lf 927828394254614662)) (node (lf 11216124826914795094032) (lf 819749700785061932) (lf 8560226107782356140102) (lf 11216124826914795094032)) (node (lf 52232104501263) (lf 131955220676686) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584211047) (lf 1022421580024102948) (lf 7584211047) (lf 7584211047))) (node (node (lf 1677910037) (lf 3211649) (lf 936833390257373210) (lf 1677910037)) (node (lf 93696104730988573316399126) (lf 981902377114878038) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65427317923927) (lf 1035941170838798414) (lf 65427317923927) (lf 65427317923927)) (node (lf 8389566549) (lf 1022424880169648188) (lf 8389566549) (lf 8389566549))) (node (node (lf 999903581552459926) (lf 1035926879402246196) (lf 1044953867785797664) (lf 999903581552459926)) (node (lf 16980091067) (lf 102260219002926) (lf 16980091067) (lf 16980091067)) (node (lf 1810651) (lf 1022431474018287628) (lf 1810651) (lf 1810651)) (node (lf 1148555359906676926) (lf 6493929530858903093260) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1384581) (lf 3473719) (lf 8560081961807954444302) (lf 1384581)) (node (lf 3020251147) (lf 117656670355540) (lf 8560280138883256778800) (lf 3020251147)) (node (lf 5302231115) (lf 1135007169977679926) (lf 5302231115) (lf 5302231115)) (node (lf 16175145161) (lf 1130525562327777302) (lf 16175145161) (lf 16175145161))) (node (node (lf 14026940557) (lf 3318163) (lf 8560280123490093989908) (lf 14026940557)) (node (lf 12148170915) (lf 837768497341087796) (lf 12148170915) (lf 12148170915)) (node (lf 8781587041621250719886) (lf 14630551642) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1974385) (lf 1130507971215212582) (lf 1974385) (lf 1974385))) (node (node (lf 972878684850667668) (lf 113260301967438) (lf 8560280126788628873242) (lf 972878684850667668)) (node (lf 9076653869361651826838) (lf 11543101484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976631447) (lf 1144040757645852756) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023655) (lf 1022435875420307518) (lf 2023655) (lf 2023655))) (node (node (lf 12013838499) (lf 1135009369605242938) (lf 8191147092427720228900) (lf 12013838499)) (node (lf 1144019321196298398) (lf 1135020364117164078) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 14967070879) (lf 1130494775464869902) (lf 14967070879) (lf 14967070879)) (node (lf 3178761) (lf 1044912086343483404) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138823) (lf 3293461) (lf 7969822179145682452492) (lf 1138823)) (node (lf 810742502202318980) (lf 819205) (lf 6936804525309719674918) (lf 810742502202318980)) (node (lf 97926681115941660810297348) (lf 12080283700) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 122060556402896) (lf 1022401787740766228) (lf 122060556402896) (lf 122060556402896))) (node (node (lf 11476787339) (lf 3260741) (lf 6789095454835348815892) (lf 11476787339)) (node (lf 103915460059301) (lf 1144031962157006934) (lf 7674737350748855124028) (lf 103915460059301)) (node (lf 51132727140365) (lf 126456320278586) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056431) (lf 137999849668640) (lf 2056431) (lf 2056431))) (node (node (lf 10182836929063844724740) (lf 3506539) (lf 7674593214670058078230) (lf 10182836929063844724740)) (node (lf 101716973740197) (lf 13825720398) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027432137) (lf 963882476215369804) (lf 14027432137) (lf 14027432137)) (node (lf 1085498367650955440) (lf 882802292242808880) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 8043618172539877081226) (lf 1035922481355735084) (lf 891809487940616224) (lf 8043618172539877081226)) (node (lf 33539064422427) (lf 131952938975276) (lf 33539064422427) (lf 33539064422427)) (node (lf 1794139) (lf 9372081016405773746266) (lf 1794139) (lf 1794139)) (node (lf 134155989614776) (lf 1044959921408114758) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 1220741) (lf 3326241) (lf 675618011578810382) (lf 1220741)) (node (lf 1035927981128999046) (lf 17046757502) (lf 7305739412282139934768) (lf 1035927981128999046)) (node (lf 7896134315035445444742) (lf 9298122882434240004148) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 107598678076771388835266596) (lf 1130517865612050452) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 13758734477) (lf 3178833) (lf 6494001592850987663380) (lf 13758734477)) (node (lf 34637904994343) (lf 1135033558861054054) (lf 7969885260326791331908) (lf 34637904994343)) (node (lf 8117504253868195217548) (lf 117661435084876) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315693613) (lf 138003205521440) (lf 7315693613) (lf 7315693613))) (node (node (lf 100615985504407) (lf 3391869) (lf 7674701301061115166742) (lf 100615985504407)) (node (lf 9002857884217955877012) (lf 1144026466142371916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 981902380672499858) (lf 9371981929517390020684) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023651) (lf 1044959919931719728) (lf 2023651) (lf 2023651))) (node (node (lf 87421577519247) (lf 126450682675207) (lf 936856480001851424) (lf 87421577519247)) (node (lf 9224227823600260169882) (lf 12080021550) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675162) (lf 1022407284762116108) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1139548161054703804) (lf 1044959923018727518) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 598033) (lf 3408175) (lf 990869989521358862) (lf 598033)) (node (lf 15637749927) (lf 113258623828046) (lf 8117450194722365145136) (lf 15637749927)) (node (lf 13490512069) (lf 12214632502) (lf 13490512069) (lf 13490512069)) (node (lf 62129454243941) (lf 1022420479572934678) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288473615) (lf 3227993) (lf 7010609506107596963860) (lf 3288473615)) (node (lf 97318323159184) (lf 1135001674701570092) (lf 8560280156475442823248) (lf 97318323159184)) (node (lf 114912858300615) (lf 14630469716) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523735143) (lf 1022425978070679588) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214797333) (lf 3342721) (lf 8117360110635189665818) (lf 2214797333)) (node (lf 105015777091751) (lf 1035947771666677850) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641372183) (lf 9298239990318203011150) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852433461) (lf 1130517868296405052) (lf 7852433461) (lf 7852433461))) (node (node (lf 158331889188880) (lf 1144013269854748679) (lf 7010510435711887654948) (lf 158331889188880)) (node (lf 1135011022429913260) (lf 14362001454) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1810637) (lf 1022438071088152588) (lf 1810637) (lf 1810637)) (node (lf 25770836092) (lf 7969669056758351577100) (lf 25770836092) (lf 25770836092)))) (node (node (node (lf 1646737) (lf 3277113) (lf 8191201123528620867598) (lf 1646737)) (node (lf 12550774955) (lf 9060515924) (lf 8560136028093227171896) (lf 12550774955)) (node (lf 13893214411) (lf 9298122883533751631926) (lf 13893214411) (lf 13893214411)) (node (lf 893003) (lf 1022407285701640218) (lf 893003) (lf 893003))) (node (node (lf 1543675923) (lf 3424613) (lf 7674539171474529533974) (lf 1543675923)) (node (lf 12282388627) (lf 1080962877219536948) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 139652607492186) (lf 1712209) (lf 1712209)) (node (lf 7584161873) (lf 1022431475763118118) (lf 7584161873) (lf 7584161873))) (node (node (lf 1270046982567772170) (lf 10604306532) (lf 846766893925957664) (lf 1270046982567772170)) (node (lf 1405154423445291032) (lf 7896017206044386557996) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 8191327264458147414166) (lf 9298140915524447191126) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783959) (lf 1022431477776384068) (lf 17114783959) (lf 17114783959))) (node (node (lf 8338730055520019054755) (lf 13690830853) (lf 7010609514903689986084) (lf 8338730055520019054755)) (node (lf 4765294659) (lf 139646433132590) (lf 4765294659) (lf 4765294659)) (node (lf 17114587343) (lf 1022420479036063758) (lf 17114587343) (lf 17114587343)) (node (lf 3293449) (lf 8191093036038052151308) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 155655) (lf 3260685) (lf 8117315066942334484492) (lf 155655)) (node (lf 88253503491431971867082756) (lf 13825531982) (lf 8117459195324550135844) (lf 88253503491431971867082756)) (node (lf 13624729795) (lf 1080990361923141678) (lf 13624729795) (lf 13624729795)) (node (lf 140202699612319) (lf 1130512367651176462) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1138699) (lf 3473723) (lf 7674728318260832927758) (lf 1138699)) (node (lf 33538124898341) (lf 138547391594580) (lf 8117459206319666413624) (lf 33538124898341)) (node (lf 14698537163) (lf 1080963973644058678) (lf 14698537163) (lf 14698537163)) (node (lf 909355) (lf 1022421579353014298) (lf 909355) (lf 909355))) (node (node (lf 12013707411) (lf 3408231) (lf 828744798566613014) (lf 12013707411)) (node (lf 31339638579221) (lf 918834390145531958) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843418129) (lf 131956831289446) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192074449) (lf 1022439172344627238) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14698143899) (lf 138549069406332) (lf 1044925280483049504) (lf 14698143899)) (node (lf 101717107974297) (lf 8486322023603420708908) (lf 101717107974297) (lf 101717107974297)) (node (lf 1777753) (lf 8855473100950141190230) (lf 1777753) (lf 1777753)) (node (lf 16577798361) (lf 1130524465903140932) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 1335435) (lf 3277079) (lf 7231979437793722482700) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 15436144742) (lf 8117414160427787976742) (lf 88858040197222780681601030)) (node (lf 112163408068740) (lf 131953475846196) (lf 112163408068740) (lf 112163408068740)) (node (lf 827491) (lf 792714904921833492) (lf 827491) (lf 827491))) (node (node (lf 1155085) (lf 3227975) (lf 846758097832902676) (lf 1155085)) (node (lf 130304812916909) (lf 1135026961791287386) (lf 8560280145480326545468) (lf 130304812916909)) (node (lf 100344827939107644646129676) (lf 9371864826031473524794) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056395) (lf 124807186710560) (lf 2056395) (lf 2056395))) (node (node (lf 12147925139) (lf 3482023) (lf 7674638250666331865110) (lf 12147925139)) (node (lf 103916265447589) (lf 15436333158) (lf 103916265447589) (lf 103916265447589)) (node (lf 16174948497) (lf 8486466156383682871372) (lf 16174948497) (lf 16174948497)) (node (lf 974931) (lf 1022431476434206768) (lf 974931) (lf 974931))) (node (node (lf 14832328845) (lf 1144008872278605868) (lf 1044931877552914464) (lf 14832328845)) (node (lf 94905178124557991190806554) (lf 9371864818334892130348) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825608357357961290) (lf 9298240003512342544486) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007675) (lf 1022439175163199568) (lf 1007675) (lf 1007675)))) (node (node (node (lf 188423) (lf 3260709) (lf 7969669057857863204878) (lf 188423)) (node (lf 3825541159) (lf 963882479503720524) (lf 7231970450385677025328) (lf 3825541159)) (node (lf 1646665) (lf 9298194940028278063156) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798918) (lf 1044959918052671508) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81605370723237347941498886) (lf 3342673) (lf 7010555462912068419604) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169894) (lf 1135039056419192944) (lf 8191291225207982391364) (lf 91277957943850287122169894)) (node (lf 1695823) (lf 138552156323916) (lf 1695823) (lf 1695823)) (node (lf 16175177933) (lf 138003608223776) (lf 16175177933) (lf 16175177933))) (node (node (lf 118209782145171) (lf 3359103) (lf 8117459187627968741398) (lf 118209782145171)) (node (lf 65425170178103) (lf 1135020366399242318) (lf 65425170178103) (lf 65425170178103)) (node (lf 51132995510293) (lf 1135020364117213262) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056371) (lf 1022431476971077688) (lf 2056371) (lf 2056371))) (node (node (lf 122608365592731) (lf 139647037456430) (lf 972886377069330464) (lf 122608365592731)) (node (lf 68723570810925) (lf 98962757812270) (lf 68723570810925) (lf 68723570810925)) (node (lf 51133398294605) (lf 1022420478901846028) (lf 51133398294605) (lf 51133398294605)) (node (lf 8523604031) (lf 666609712812425228) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1106053) (lf 3260721) (lf 7010510423617259749390) (lf 1106053)) (node (lf 15637815465) (lf 113258758176846) (lf 8191246178216592326704) (lf 15637815465)) (node (lf 14564270277) (lf 918834385179476022) (lf 14564270277) (lf 14564270277)) (node (lf 13282160193960348811304) (lf 1130512368188047382) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 3288604689) (lf 3391835) (lf 7674728321559367811092) (lf 3288604689)) (node (lf 1080961228892078224) (lf 10603888686) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 114912858267791) (lf 17046683732) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449731119) (lf 1044959919126413348) (lf 7449731119) (lf 7449731119))) (node (node (lf 5973155865) (lf 98966650789940) (lf 7305793443383040573466) (lf 5973155865)) (node (lf 105015642841255) (lf 138549069316196) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441748167) (lf 1035947767908483156) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800679) (lf 1022439173821022268) (lf 8523800679) (lf 8523800679))) (node (node (lf 1335331) (lf 1135007170716205110) (lf 8560036937906308562980) (lf 1335331)) (node (lf 69823216672815) (lf 16912449582) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364451415) (lf 1022399588314824718) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227907) (lf 828739301008474124) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 286739) (lf 3244303) (lf 7674638245168773726220) (lf 286739)) (node (lf 99517145063587) (lf 1106004) (lf 8560280132286187012132) (lf 99517145063587)) (node (lf 55531042021443) (lf 9371765743541136310324) (lf 55531042021443) (lf 55531042021443)) (node (lf 140202699514015) (lf 1130522263255973902) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 1812062219) (lf 3350935) (lf 8560280120191559106574) (lf 1812062219)) (node (lf 33538393350157) (lf 981902375571374166) (lf 8560280143281303289912) (lf 33538393350157)) (node (lf 8043708269824413548682) (lf 9372080996614564446262) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 109412288176133264657432618) (lf 1022435873004388378) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14161207443) (lf 3228009) (lf 990874387567869974) (lf 14161207443)) (node (lf 33538930286613) (lf 1080963976731164726) (lf 33538930286613) (lf 33538930286613)) (node (lf 12396716465226405969936) (lf 139654083887216) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507057856689) (lf 1022418282294476848) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14698111115) (lf 11543085061) (lf 936839987327189024) (lf 14698111115)) (node (lf 12416622761) (lf 112161729380396) (lf 12416622761) (lf 12416622761)) (node (lf 1549287205720621080) (lf 9372081014206750490710) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 16443580601) (lf 1130517868967493702) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1597603) (lf 3244315) (lf 8117450174931155845132) (lf 1597603)) (node (lf 100616656707747) (lf 16912449541) (lf 8117423167627042734118) (lf 100616656707747)) (node (lf 98530627489893313900199942) (lf 918833286741590068) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892579) (lf 1022420479438716948) (lf 1892579) (lf 1892579))) (node (node (lf 81000834017446539126980612) (lf 3375437) (lf 990873288056242196) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 126452763508836) (lf 8117459209618201296958) (lf 6936768500368374268044)) (node (lf 121510062301381) (lf 1035930175722520634) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941613) (lf 124807723647008) (lf 1941613) (lf 1941613))) (node (node (lf 10256632912558071889926) (lf 3473779) (lf 7674674279463350894614) (lf 10256632912558071889926)) (node (lf 134702591025301) (lf 927853684028194892) (lf 134702591025301) (lf 134702591025301)) (node (lf 6107603027) (lf 8855419052257054507084) (lf 6107603027) (lf 6107603027)) (node (lf 111830139851395718072385586) (lf 1130522265537675312) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14832607381) (lf 1105966) (lf 972878680487821344) (lf 14832607381)) (node (lf 103916399648923) (lf 9298122878036193493036) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825607806998102042) (lf 1022395190134030348) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056379) (lf 1022439175700070488) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1237127) (lf 3227943) (lf 747675606019473422) (lf 1237127)) (node (lf 7046766629) (lf 1080976069815566412) (lf 8117414165925346115632) (lf 7046766629)) (node (lf 7047028807) (lf 837769591886659638) (lf 7047028807) (lf 7047028807)) (node (lf 135805324288167) (lf 1022407285433204758) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7600770206283894702214) (lf 3490133) (lf 8117360107336654782484) (lf 7600770206283894702214)) (node (lf 62125695688749) (lf 1144052852273938439) (lf 8191345268403510935620) (lf 62125695688749)) (node (lf 61029271347279) (lf 119860592590926) (lf 61029271347279) (lf 61029271347279)) (node (lf 15906480301) (lf 1022418281489170468) (lf 15906480301) (lf 15906480301))) (node (node (lf 7896026202252887867526) (lf 3473791) (lf 8117540252421261557782) (lf 7896026202252887867526)) (node (lf 65425170161703) (lf 126454441230420) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232775721043) (lf 981897975176052814) (lf 52232775721043) (lf 52232775721043)) (node (lf 9224480056518695862450) (lf 1130525564609478712) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 122608365592719) (lf 12080701492) (lf 999913472794427424) (lf 122608365592719)) (node (lf 12685107381) (lf 1035927976698888238) (lf 12685107381) (lf 12685107381)) (node (lf 1567320846287667276) (lf 1130511268005314572) (lf 1567320846287667276) (lf 1567320846287667276)) (node (lf 1148555360443678942) (lf 7674512144379207122956) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1646727) (lf 3473717) (lf 6936768483318561112078) (lf 1646727)) (node (lf 3154485291) (lf 1135020364721520718) (lf 8560226095687728234544) (lf 3154485291)) (node (lf 15638143177) (lf 9371864823832450269238) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404841) (lf 1130522263792844822) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11879456911) (lf 3539291) (lf 8117504222524730900500) (lf 11879456911)) (node (lf 3959873587) (lf 138549069316142) (lf 3959873587) (lf 3959873587)) (node (lf 122609439662223) (lf 131955757547606) (lf 122609439662223) (lf 122609439662223)) (node (lf 17114718439) (lf 1022418281623388198) (lf 17114718439) (lf 17114718439))) (node (node (lf 12416393365) (lf 1294469) (lf 8117504225823265783834) (lf 12416393365)) (node (lf 9076653869361651925158) (lf 1144052854421438588) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610110881943) (lf 138546787418196) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798647) (lf 1022425979815510078) (lf 7986798647) (lf 7986798647))) (node (node (lf 87650737709102135901454371) (lf 12483354682) (lf 7231916400593078714404) (lf 87650737709102135901454371)) (node (lf 140200551833759) (lf 1135019264605519918) (lf 140200551833759) (lf 140200551833759)) (node (lf 14967070935) (lf 137998239006734) (lf 14967070935) (lf 14967070935)) (node (lf 3416479) (lf 936825693675978764) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 3195157) (lf 6936804511016068513804) (lf 1204357)) (node (lf 774711505958748292) (lf 14630469637) (lf 7674638259462424887334) (lf 774711505958748292)) (node (lf 55531042086981) (lf 9371783757939645825076) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967054545) (lf 1044959917650018318) (lf 14967054545) (lf 14967054545))) (node (node (lf 11476770955) (lf 3457347) (lf 8117243013746342936596) (lf 11476770955)) (node (lf 90673421238057828838834188) (lf 1080981567373705302) (lf 7674728343549600366652) (lf 90673421238057828838834188)) (node (lf 51132458688525) (lf 117660227125306) (lf 51132458688525) (lf 51132458688525)) (node (lf 1941707) (lf 1044959918455324698) (lf 1941707) (lf 1941707))) (node (node (lf 1220629) (lf 3391851) (lf 8117306065240637866006) (lf 1220629)) (node (lf 93091568025198314593337380) (lf 1080966175754420282) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16174948559) (lf 8855365009061525962828) (lf 16174948559) (lf 16174948559)) (node (lf 1085498367919587504) (lf 1022421580829409328) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 102815008776331) (lf 918828890909671468) (lf 828759092217905184) (lf 102815008776331)) (node (lf 34638710399027) (lf 119858310889516) (lf 34638710399027) (lf 34638710399027)) (node (lf 14564384921) (lf 9371981937213971415130) (lf 14564384921) (lf 14564384921)) (node (lf 135256306679992) (lf 1130524466037358662) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 303109) (lf 3244321) (lf 8560280119092047478796) (lf 303109)) (node (lf 819747502366670982) (lf 17046683653) (lf 8191291208715307974694) (lf 819747502366670982)) (node (lf 127008023060679) (lf 98962758074420) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731139018789) (lf 1022425976996937748) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13758472331) (lf 3408207) (lf 7231862348601457147924) (lf 13758472331)) (node (lf 8707709974640019669132) (lf 139646903238756) (lf 8117540274411494113342) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 9372080998813587701818) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194605) (lf 124808529051680) (lf 7584194605) (lf 7584194605))) (node (node (lf 87421443301523) (lf 3187075) (lf 7674692293861860409366) (lf 87421443301523)) (node (lf 9002857885867424759972) (lf 1035940075085283404) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 1135019264605716556) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 999895880944042032) (lf 2007251) (lf 2007251))) (node (node (lf 120958896783508) (lf 117656804573230) (lf 1044938474622779424) (lf 120958896783508)) (node (lf 9224227824150620029082) (lf 9371981911925203976236) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245066907) (lf 1022401787203895308) (lf 122610245066907) (lf 122610245066907)) (node (lf 8389369917) (lf 1022439175968505948) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 335879) (lf 3440941) (lf 891790796242812942) (lf 335879)) (node (lf 11342766245) (lf 1144026464464650316) (lf 8117423173124600873008) (lf 11342766245)) (node (lf 5973352521) (lf 12214501430) (lf 5973352521) (lf 5973352521)) (node (lf 9076843046387410583718) (lf 1022413882503069718) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1187857) (lf 3473751) (lf 7674674278363839266836) (lf 1187857)) (node (lf 11216124826914660876304) (lf 837764099294576684) (lf 8117540278809540624454) (lf 11216124826914660876304)) (node (lf 100949364644900102929465414) (lf 138552290541646) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523751535) (lf 1130507971080994852) (lf 8523751535) (lf 8523751535))) (node (node (lf 2214797335) (lf 3244417) (lf 6125057707475405668378) (lf 2214797335)) (node (lf 105015777091763) (lf 1080981568917209174) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232775720983) (lf 1135020364117344334) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389566517) (lf 1022425979681292348) (lf 8389566517) (lf 8389566517))) (node (node (lf 999903581552459918) (lf 1135006071204577332) (lf 1044956066809085984) (lf 999903581552459918)) (node (lf 12685058221) (lf 13690830894) (lf 12685058221) (lf 12685058221)) (node (lf 14832853197) (lf 1130517865075179532) (lf 14832853197) (lf 14832853197)) (node (lf 9408965512754617893054) (lf 6936651388628737638412) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1646725) (lf 3178809) (lf 7674674275065304383502) (lf 1646725)) (node (lf 3959808043) (lf 117656804573268) (lf 7010609525898806263864) (lf 3959808043)) (node (lf 6107537483) (lf 1144014369366638646) (lf 6107537483) (lf 6107537483)) (node (lf 16175145129) (lf 1044959918186889238) (lf 16175145129) (lf 16175145129))) (node (node (lf 14027202705) (lf 3514795) (lf 8560289130689348747284) (lf 14027202705)) (node (lf 12148170899) (lf 12080889908) (lf 12148170899) (lf 12148170899)) (node (lf 8781650092566125297806) (lf 126458467762266) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856913489) (lf 1022424878693253158) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1269787) (lf 10604306516) (lf 747687700647411744) (lf 1269787)) (node (lf 9076653868811560468630) (lf 1144008871808188460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976533143) (lf 1144046255204073556) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023639) (lf 1130522266477199422) (lf 2023639) (lf 2023639))) (node (node (lf 11476983971) (lf 1135009369739460666) (lf 8560081973902582349860) (lf 11476983971)) (node (lf 139650796044446) (lf 1144027563506122798) (lf 139650796044446) (lf 139650796044446)) (node (lf 14967038159) (lf 1022413881966198798) (lf 14967038159) (lf 14967038159)) (node (lf 3211529) (lf 6125057699778824273932) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204359) (lf 3326229) (lf 8117396131735627300876) (lf 1204359)) (node (lf 1368103) (lf 1089636) (lf 7010591501604692099110) (lf 1368103)) (node (lf 97926681115943860034904068) (lf 117659824472116) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 14899970264) (lf 124804502126612) (lf 14899970264) (lf 14899970264))) (node (node (lf 13624270987) (lf 3293509) (lf 738671705165398036) (lf 13624270987)) (node (lf 95119232770189) (lf 119855827943514) (lf 8191246184813662093372) (lf 95119232770189)) (node (lf 51132458639373) (lf 131953878499386) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958091) (lf 96763667415072) (lf 1958091) (lf 1958091))) (node (node (lf 10182981044251920580612) (lf 3539307) (lf 7969741119849947774998) (lf 10182981044251920580612)) (node (lf 101716973740181) (lf 1294420) (lf 101716973740181) (lf 101716973740181)) (node (lf 16174948557) (lf 112156897607756) (lf 16174948557) (lf 16174948557)) (node (lf 1085497268139327664) (lf 1130511270421233712) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10403094669) (lf 1080958477495304236) (lf 936845484885409824) (lf 10403094669)) (node (lf 94905178124558541550665770) (lf 138550008840236) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52233044189211) (lf 1135033558256894052) (lf 52233044189211) (lf 52233044189211)) (node (lf 2056315) (lf 1022435876628267088) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1351813) (lf 3359011) (lf 6051207674188580175886) (lf 1351813)) (node (lf 1035927981061849222) (lf 927853682350473292) (lf 7674674293757002055728) (lf 1035927981061849222)) (node (lf 8486430125394151096454) (lf 981883681524891700) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 1022435872601735188) (lf 1892455) (lf 1892455))) (node (node (lf 7527046280383705464964) (lf 3211601) (lf 7010510426915794632724) (lf 7527046280383705464964)) (node (lf 26941189316623) (lf 1135033558256893959) (lf 8117459212916736180292) (lf 26941189316623)) (node (lf 8707800064226900869260) (lf 119860458373196) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389501005) (lf 120952923586592) (lf 8389501005) (lf 8389501005))) (node (node (lf 118208171548823) (lf 3416479) (lf 8117423158830949711894) (lf 118208171548823)) (node (lf 9002857885867424645268) (lf 113260301549646) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972369429) (lf 9298239989218691383372) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023635) (lf 1022420481854636088) (lf 2023635) (lf 2023635))) (node (node (lf 105014032031895) (lf 126452897726510) (lf 972885277557686304) (lf 105014032031895)) (node (lf 1548349) (lf 927840484519739438) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029609626) (lf 1022408384273760268) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1139548161054572732) (lf 639588115048153100) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 335897) (lf 3440943) (lf 1044913185855111182) (lf 335897)) (node (lf 11879653541) (lf 113258758045774) (lf 8560172052492199690288) (lf 11879653541)) (node (lf 14027399367) (lf 126456051843126) (lf 14027399367) (lf 14027399367)) (node (lf 57731273498697) (lf 1022421579084578838) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5435957263) (lf 3277145) (lf 7674692292762348781588) (lf 5435957263)) (node (lf 131953275011240) (lf 1144008873956327468) (lf 8560289163674697580624) (lf 131953275011240)) (node (lf 122609573945547) (lf 819284) (lf 122609573945547) (lf 122609573945547)) (node (lf 7449927759) (lf 1022431475628900388) (lf 7449927759) (lf 7449927759))) (node (node (lf 3825410069) (lf 1105925) (lf 8560081968405024210970) (lf 3825410069)) (node (lf 105015777091735) (lf 1080983767940464730) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151174) (lf 9372081009808703979598) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2072821) (lf 1022435875286089788) (lf 2072821) (lf 2072821))) (node (node (lf 19327623192) (lf 12214902838) (lf 7231871364596804927524) (lf 19327623192)) (node (lf 1564735) (lf 14630469678) (lf 1564735) (lf 1564735)) (node (lf 2072797) (lf 1022439170599796748) (lf 2072797) (lf 2072797)) (node (lf 25770836080) (lf 8117243009348296425484) (lf 25770836080) (lf 25770836080)))) (node (node (node (lf 1384601) (lf 3309881) (lf 7305766415188206534670) (lf 1384601)) (node (lf 11611234443) (lf 126452763508820) (lf 7674701319752812838968) (lf 11611234443)) (node (lf 13758980291) (lf 8855419040162426601526) (lf 13758980291) (lf 13758980291)) (node (lf 892971) (lf 1022408385213284378) (lf 892971) (lf 892971))) (node (node (lf 1812111379) (lf 3457381) (lf 8117261029244364079126) (lf 1812111379)) (node (lf 12550824099) (lf 1135006072748081204) (lf 12550824099) (lf 12550824099)) (node (lf 44535523156041) (lf 15435874404) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584161841) (lf 1130517866820010022) (lf 7584161841) (lf 7584161841))) (node (node (lf 1270064574753816586) (lf 126454441500774) (lf 891802890870751264) (lf 1270064574753816586)) (node (lf 11511025036863824265240) (lf 8043591158634331406380) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9076798002144061571222) (lf 9371927891819419615318) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783927) (lf 1130517868833275972) (lf 17114783927) (lf 17114783927))) (node (node (lf 1351717) (lf 13691297868) (lf 7231970443788607258660) (lf 1351717)) (node (lf 97322144410151951708749891) (lf 1035947767908483118) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 14966972575) (lf 1130506870092955662) (lf 14966972575) (lf 14966972575)) (node (lf 3326217) (lf 6936723446222775697420) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155659) (lf 3326221) (lf 6936768482219049484300) (lf 155659)) (node (lf 88255274378863047984037892) (lf 688133) (lf 8117504231320823922724) (lf 88255274378863047984037892)) (node (lf 14161600707) (lf 1144052852273938478) (lf 14161600707) (lf 14161600707)) (node (lf 140202699579599) (lf 1022431474152505358) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1006739467) (lf 3506491) (lf 8191237152325639897102) (lf 1006739467)) (node (lf 24741897609229) (lf 138547525812308) (lf 8117504242315940200504) (lf 24741897609229)) (node (lf 13893197963) (lf 1144014369366769718) (lf 13893197963) (lf 13893197963)) (node (lf 811083) (lf 1022424877887946778) (lf 811083) (lf 811083))) (node (node (lf 14161191059) (lf 3424615) (lf 882787994900365334) (lf 14161191059)) (node (lf 33538661834773) (lf 100066162016310) (lf 33538661834773) (lf 33538661834773)) (node (lf 12396576851988690042896) (lf 138553901154406) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 132507192074417) (lf 1130525563401519142) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12550627475) (lf 139648581017726) (lf 792724797103849504) (lf 12550627475)) (node (lf 12416639157) (lf 9371765739143089799212) (lf 12416639157) (lf 12416639157)) (node (lf 12691760790363645214744) (lf 9371981935014948159574) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16577798329) (lf 1022439174357893188) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1597579) (lf 3293463) (lf 7674701295563557027852) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 16107044869) (lf 7231979452087373643814) (lf 88859811084653856798556166)) (node (lf 112163609419908) (lf 138550545711156) (lf 112163609419908) (lf 112163609419908)) (node (lf 843875) (lf 1022413882368851988) (lf 843875) (lf 843875))) (node (node (lf 42334217707533) (lf 3260743) (lf 882786895388737556) (lf 42334217707533)) (node (lf 103915460010125) (lf 1135026961925505114) (lf 8117450202418946539582) (lf 103915460010125)) (node (lf 121510062301387) (lf 927843783457488954) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056363) (lf 138001326243872) (lf 2056363) (lf 2056363))) (node (node (lf 12147957909) (lf 3359091) (lf 7969786155846221561878) (lf 12147957909)) (node (lf 103916265447573) (lf 16107421808) (lf 103916265447573) (lf 103916265447573)) (node (lf 8855378520966094717072) (lf 9371909871923351961676) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 811091) (lf 936845487771353136) (lf 811091) (lf 811091))) (node (node (lf 14832607387) (lf 1144008871808172039) (lf 846777889042399264) (lf 14832607387)) (node (lf 105016045559987) (lf 9298086849239174463532) (lf 105016045559987) (lf 105016045559987)) (node (lf 104576584825608357357961242) (lf 9372081023002843512934) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072827) (lf 1130525566220091472) (lf 2072827) (lf 2072827)))) (node (node (node (lf 319495) (lf 3309861) (lf 8117243010447808053262) (lf 319495)) (node (lf 7046766631) (lf 981896877879017548) (lf 7305757426680649449520) (lf 7046766631)) (node (lf 4899528773) (lf 9372026952319524274228) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798886) (lf 1022401787874983958) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 113810124972175) (lf 3375445) (lf 7231916391796985692180) (lf 113810124972175)) (node (lf 91277957943850287122169870) (lf 1144046255673950320) (lf 8560226106682844512324) (lf 91277957943850287122169870)) (node (lf 44535523139599) (lf 139651667968076) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175177901) (lf 127558583386144) (lf 16175177901) (lf 16175177901))) (node (node (lf 118209782210711) (lf 3383707) (lf 8117504223624242528278) (lf 118209782210711)) (node (lf 31339772698647) (lf 1144027565653999694) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400632900) (lf 1144027563506171982) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1859795) (lf 1130517868027969592) (lf 1859795) (lf 1859795))) (node (node (lf 105014031999119) (lf 12080021509) (lf 990900775847247904) (lf 105014031999119)) (node (lf 1423171021246464044) (lf 1035926877187244078) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 68725718605909) (lf 1022421578413490188) (lf 68725718605909) (lf 68725718605909)) (node (lf 115457101795695841518534718) (lf 6051198665889813790732) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1187975) (lf 3309873) (lf 7305658328797149446158) (lf 1187975)) (node (lf 15637881001) (lf 1035941173053407310) (lf 8560181059691454447664) (lf 15637881001)) (node (lf 15638012101) (lf 8043699250522946633782) (lf 15638012101) (lf 15638012101)) (node (lf 13282160193960214593576) (lf 1022431474689376278) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 5436088337) (lf 3440987) (lf 8117450179329202356244) (lf 5436088337)) (node (lf 1466419) (lf 119857371365422) (lf 1466419) (lf 1466419)) (node (lf 122609573945487) (lf 119861129461846) (lf 122609573945487) (lf 122609573945487)) (node (lf 16175194343) (lf 792724800526483494) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268893333) (lf 100066162434102) (lf 7674728324857902694426) (lf 10268893333)) (node (lf 105015642841239) (lf 139648580960356) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441748119) (lf 1135026961187029076) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800663) (lf 1130525564877914172) (lf 8523800663) (lf 8523800663))) (node (node (lf 2617548835) (lf 1144014369970962486) (lf 6789194542823244169252) (lf 2617548835)) (node (lf 105015911309471) (lf 17046683694) (lf 105015911309471) (lf 105015911309471)) (node (lf 69825364451407) (lf 1130485979371716622) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260675) (lf 846753699786391564) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 548883) (lf 3260687) (lf 8117360102938608271372) (lf 548883)) (node (lf 99517413499043) (lf 14362001413) (lf 6789194543922755797030) (lf 99517413499043)) (node (lf 46734412161093) (lf 102266661453876) (lf 46734412161093) (lf 46734412161093)) (node (lf 9371950412022486253726) (lf 1130524462279262222) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 2885804043) (lf 3547567) (lf 675621310113693716) (lf 2885804043)) (node (lf 33538124849165) (lf 117656804687958) (lf 7231979464182001549372) (lf 33538124849165)) (node (lf 1679437) (lf 112162668904506) (lf 1679437) (lf 1679437)) (node (lf 1958125) (lf 990876587061379098) (lf 1958125) (lf 1958125))) (node (node (lf 12013756563) (lf 3309929) (lf 1044917583901622294) (lf 12013756563)) (node (lf 31339638464533) (lf 1144014371514466358) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027448525) (lf 139654889193596) (lf 14027448525) (lf 14027448525)) (node (lf 132507057660081) (lf 846773493613166640) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14698373275) (lf 11543814188) (lf 972868784883023904) (lf 14698373275)) (node (lf 12416622745) (lf 113261241024556) (lf 12416622745) (lf 12416622745)) (node (lf 1777879) (lf 1035947767908565082) (lf 1777879) (lf 1777879)) (node (lf 16443449529) (lf 1022435875957178438) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 7158066364012550996100) (lf 3277083) (lf 7969885229540465754124) (lf 7158066364012550996100)) (node (lf 127004935774371) (lf 16912523388) (lf 7674728331454972461094) (lf 127004935774371)) (node (lf 98531217785703672605851654) (lf 9371864822732938641460) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859779) (lf 1022421578950361108) (lf 1859779) (lf 1859779))) (node (node (lf 9887797121270329483268) (lf 3440973) (lf 1044916484389994516) (lf 9887797121270329483268)) (node (lf 8707709976289488486564) (lf 126452897726564) (lf 8191246185913173721150) (lf 8707709976289488486564)) (node (lf 114912724033677) (lf 1135009369001066554) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194661) (lf 138001863180320) (lf 7584194661) (lf 7584194661))) (node (node (lf 10256777027746147745798) (lf 3506547) (lf 7969822184643240591382) (lf 10256777027746147745798)) (node (lf 103915996881045) (lf 112160789921868) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107619411) (lf 9298140910026889052236) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 990888681689284656) (lf 2023669) (lf 2023669))) (node (node (lf 14832607373) (lf 112159112134702) (lf 990893079265738784) (lf 14832607373)) (node (lf 105015911276699) (lf 9371909854331165917228) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610379350219) (lf 1130481581190922252) (lf 122610379350219) (lf 122610379350219)) (node (lf 2072701) (lf 1130525566756962392) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1368199) (lf 3260711) (lf 792711602964267022) (lf 1368199)) (node (lf 3825606697) (lf 1135019265209892940) (lf 8191201142220318539824) (lf 3825606697)) (node (lf 5436416069) (lf 9371783759039157452854) (lf 5436416069) (lf 5436416069)) (node (lf 128108608413863) (lf 1022408384944848918) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 927820697673220230) (lf 3359063) (lf 8191147083631627206676) (lf 927820697673220230)) (node (lf 11215841098488869093392) (lf 1144052852877934716) (lf 8560280149878373056580) (lf 11215841098488869093392)) (node (lf 52232238784527) (lf 13825245262) (lf 52232238784527) (lf 52232238784527)) (node (lf 1135039063399170220) (lf 1022420480512458788) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 7896026205551489900678) (lf 3506559) (lf 8560280124589605617686) (lf 7896026205551489900678)) (node (lf 93696104730989123407855654) (lf 138549069316180) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106587159) (lf 8855419053356566134862) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007157) (lf 1044959920468590648) (lf 2007157) (lf 2007157))) (node (node (lf 855771350710796430) (lf 927840488345157684) (lf 1044949469739221024) (lf 855771350710796430)) (node (lf 139100906021045) (lf 1135007169977434158) (lf 139100906021045) (lf 139100906021045)) (node (lf 14832853197) (lf 1022425976460066828) (lf 14832853197) (lf 14832853197)) (node (lf 1148555360443678910) (lf 8559955859918876213260) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1187973) (lf 3408183) (lf 7674638246268285353998) (lf 1187973)) (node (lf 3020251171) (lf 1135020364855738446) (lf 8117540266714912718896) (lf 3020251171)) (node (lf 8560262142083443769540) (lf 9371873831031705026614) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257865) (lf 1022438071759241238) (lf 15638257865) (lf 15638257865))) (node (node (lf 14026940559) (lf 3195229) (lf 8560226080294565445652) (lf 14026940559)) (node (lf 12282405043) (lf 139648580960302) (lf 12282405043) (lf 12282405043)) (node (lf 8781650092566125297862) (lf 138552827412566) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911055) (lf 1022420480646676518) (lf 16040911055) (lf 16040911055))) (node (node (lf 14563877013) (lf 1294471) (lf 8191291202118238208026) (lf 14563877013)) (node (lf 9076653869361651925142) (lf 819749693805674540) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415303) (lf 139646433263700) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 1022431477373730878) (lf 7986667575) (lf 7986667575))) (node (node (lf 11208532131) (lf 918836587491065914) (lf 7674638258362913259556) (lf 11208532131)) (node (lf 105015844192414) (lf 1144026463994478638) (lf 105015844192414) (lf 105015844192414)) (node (lf 14967070927) (lf 1022407284896333838) (lf 14967070927) (lf 14967070927)) (node (lf 3514795) (lf 972854491231813644) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3227925) (lf 7231952416195958210572) (lf 1335429)) (node (lf 810740302977712260) (lf 14630821978) (lf 8117360117232259432486) (lf 810740302977712260)) (node (lf 97926090784102505085681668) (lf 112162266251316) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832836817) (lf 1022399588717477908) (lf 14832836817) (lf 14832836817))) (node (node (lf 13624254603) (lf 3490115) (lf 8559964871516177481748) (lf 13624254603)) (node (lf 97318390292645) (lf 1135024762902249558) (lf 8191237177614407335996) (lf 97318390292645)) (node (lf 51132727140421) (lf 119859250413626) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941675) (lf 124805575901216) (lf 1941675) (lf 1941675))) (node (node (lf 46732801122323) (lf 3441003) (lf 6936723451720333836310) (lf 46732801122323)) (node (lf 93091568025196665124454420) (lf 1135009371282964538) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14027448465) (lf 9298086866831360507980) (lf 14027448465) (lf 14027448465)) (node (lf 8892402629997261095088) (lf 1130507971886301232) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 120407194820747) (lf 94566926155820) (lf 846773490995822624) (lf 120407194820747)) (node (lf 34638710399003) (lf 11543543852) (lf 34638710399003) (lf 34638710399003)) (node (lf 1777865) (lf 9298239996915272777818) (lf 1777865) (lf 1777865)) (node (lf 135256306548920) (lf 1022439174492110918) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 565253) (lf 3277089) (lf 6493920524759159963662) (lf 565253)) (node (lf 1035920284480454790) (lf 17046741118) (lf 8560280133385698639910) (lf 1035920284480454790)) (node (lf 127007486173379) (lf 1144013269855010868) (lf 127007486173379) (lf 127007486173379)) (node (lf 107598678076773038304280644) (lf 1130512368053829652) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11611021453) (lf 3440975) (lf 7674584206371291693076) (lf 11611021453)) (node (lf 8707709976289488437388) (lf 139647037456484) (lf 8191327250706466537534) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 113263388508236) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501029) (lf 138002668584992) (lf 8389501029) (lf 8389501029))) (node (node (lf 100615582834835) (lf 3219847) (lf 8117414151631694954518) (lf 100615582834835)) (node (lf 9002857885867424759956) (lf 1080976071359070284) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698569923) (lf 1144026463994675276) (lf 14698569923) (lf 14698569923)) (node (lf 2007219) (lf 1022439173015715888) (lf 2007219) (lf 2007219))) (node (node (lf 120958896783500) (lf 119855693643822) (lf 990896377800671264) (lf 120958896783500)) (node (lf 9224227824150619963546) (lf 9372026947921477763116) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245001371) (lf 124803965255692) (lf 122610245001371) (lf 122610245001371)) (node (lf 114852565098911132447113276) (lf 1130525567025397852) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 204817) (lf 3457325) (lf 936826793187606542) (lf 204817)) (node (lf 11879653543) (lf 1144026463994478599) (lf 7305793455477668479024) (lf 11879653543)) (node (lf 7047094345) (lf 117659958689846) (lf 7047094345) (lf 7047094345)) (node (lf 9076870067985174806694) (lf 1130500273559961622) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1140973581) (lf 3178841) (lf 8117396136133673811988) (lf 1140973581)) (node (lf 132503030833321) (lf 11544018988) (lf 8560280150977884684358) (lf 132503030833321)) (node (lf 100949364644900102929465358) (lf 139651802185806) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211023) (lf 1022424878559035428) (lf 7584211023) (lf 7584211023))) (node (node (lf 3825410071) (lf 3277185) (lf 6936768489915630878746) (lf 3825410071)) (node (lf 101717107957927) (lf 1135024764445753430) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106488855) (lf 1144027563506303054) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564565) (lf 1130512370738184252) (lf 7852564565) (lf 7852564565))) (node (node (lf 999903581552427150) (lf 1144013269854748677) (lf 6494001601647080685604) (lf 999903581552427150)) (node (lf 16980091061) (lf 13825065006) (lf 16980091061) (lf 16980091061)) (node (lf 16980353243) (lf 1022435872064864268) (lf 16980353243) (lf 16980353243)) (node (lf 8523849841) (lf 7231799293808627335180) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1253521) (lf 3211577) (lf 7674692289463813898254) (lf 1253521)) (node (lf 3959775267) (lf 119855693643860) (lf 7674692312553558081592) (lf 3959775267)) (node (lf 6107553867) (lf 8486466144289054965814) (lf 6107553867) (lf 6107553867)) (node (lf 1080992019110232232) (lf 124804904779802) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 936845489248256140) (lf 3375461) (lf 6493947550754970746902) (lf 936845489248256140)) (node (lf 12550856883) (lf 98966650388532) (lf 12550856883) (lf 12550856883)) (node (lf 8781650092566125265038) (lf 131956025983066) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584194641) (lf 1022425978204897318) (lf 7584194641) (lf 7584194641))) (node (node (lf 50031738707987) (lf 117658348478550) (lf 792723697592205344) (lf 50031738707987)) (node (lf 1515577) (lf 98967589650476) (lf 1515577) (lf 1515577)) (node (lf 135804653068439) (lf 1144052852273938516) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023607) (lf 1044959920871243838) (lf 2023607) (lf 2023607))) (node (node (lf 12013854883) (lf 1144016568860000314) (lf 7674674287159932289060) (lf 12013854883)) (node (lf 139650796011678) (lf 131948912214062) (lf 139650796011678) (lf 139650796011678)) (node (lf 17114587351) (lf 1022418280012775438) (lf 17114587351) (lf 17114587351)) (node (lf 3227913) (lf 7231862344203410636812) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335431) (lf 3162391) (lf 7010609501709550452748) (lf 1335431)) (node (lf 56628003282983) (lf 819207) (lf 7674674288259443916838) (lf 56628003282983)) (node (lf 918844288368394372) (lf 119858847760436) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 14899970256) (lf 137998641659924) (lf 14899970256) (lf 14899970256))) (node (node (lf 11476885643) (lf 3342661) (lf 747678904554356756) (lf 11476885643)) (node (lf 103915728511141) (lf 1035947769988956250) (lf 8191291220809935880252) (lf 103915728511141)) (node (lf 59928551661581) (lf 138550948364346) (lf 59928551661581) (lf 59928551661581)) (node (lf 1958059) (lf 124806381305888) (lf 1958059) (lf 1958059))) (node (node (lf 83418980840614172431630340) (lf 3285391) (lf 8117315072439892623382) (lf 83418980840614172431630340)) (node (lf 103915996995749) (lf 14362591318) (lf 103915996995749) (lf 103915996995749)) (node (lf 14027432081) (lf 1035940071327039564) (lf 14027432081) (lf 14027432081)) (node (lf 958563) (lf 1022425978875985968) (lf 958563) (lf 958563))) (node (node (lf 12684845205) (lf 1135001673023848492) (lf 972874282441244704) (lf 12684845205)) (node (lf 94905178124558541550665754) (lf 139649520484396) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398278219) (lf 1144040757645852772) (lf 51133398278219) (lf 51133398278219)) (node (lf 1024123) (lf 1130522267685158992) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1613957) (lf 3178789) (lf 6493929531958414721038) (lf 1613957)) (node (lf 1384489) (lf 927853682484691020) (lf 8117396151526836600880) (lf 1384489)) (node (lf 8486466154191170060422) (lf 9298140896832749518900) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 65427989127239) (lf 1130522263658627092) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 1171471) (lf 3244369) (lf 7674593213570546450452) (lf 1171471)) (node (lf 34637904994319) (lf 1135033558995271782) (lf 8191246189211708604484) (lf 34637904994319)) (node (lf 8707854109071898132620) (lf 13691027532) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389500973) (lf 124809334456352) (lf 8389500973) (lf 8389500973))) (node (node (lf 118209782161559) (lf 3441021) (lf 7674728322658879438870) (lf 118209782161559)) (node (lf 1499191) (lf 963883580558852174) (lf 1499191) (lf 1499191)) (node (lf 51133264076869) (lf 9372026965513663807564) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023603) (lf 1022424879901212728) (lf 2023603) (lf 2023603))) (node (node (lf 122606218076311) (lf 138547525812270) (lf 990899676335603744) (lf 122606218076311)) (node (lf 33539064504365) (lf 98961684070446) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224362949183415074970) (lf 792710506875322380) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1139548160517701820) (lf 6493893502061884063756) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 598041) (lf 3457327) (lf 6936714440123032567822) (lf 598041)) (node (lf 12416524453) (lf 963883579015348302) (lf 7674737344151785357360) (lf 12416524453)) (node (lf 14564270279) (lf 131953610063926) (lf 14564270279) (lf 14564270279)) (node (lf 62129454227529) (lf 1022424877619511318) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2214731789) (lf 3293529) (lf 8560136008302017871892) (lf 2214731789)) (node (lf 1080961228892078224) (lf 98966650126382) (lf 8560280160873489334360) (lf 1080961228892078224)) (node (lf 114912858300559) (lf 15435874388) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449927727) (lf 1022435873675477028) (lf 7449927727) (lf 7449927727))) (node (node (lf 5972893717) (lf 139647037456389) (lf 7674674281662374150170) (lf 5972893717)) (node (lf 135802505339063) (lf 1135026963469008986) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151126) (lf 1135024762163740756) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007221) (lf 1130522266342981692) (lf 2007221) (lf 2007221))) (node (node (lf 19327623184) (lf 12214919222) (lf 7305658340891777351716) (lf 19327623184)) (node (lf 34638576148527) (lf 819246) (lf 34638576148527) (lf 34638576148527)) (node (lf 16980353229) (lf 1044959917515800588) (lf 16980353229) (lf 16980353229)) (node (lf 25770819696) (lf 7674539165976971395084) (lf 25770819696) (lf 25770819696)))) (node (node (node (lf 1646745) (lf 3359035) (lf 8117423154432903200782) (lf 1646745)) (node (lf 12550758563) (lf 126452897726548) (lf 8117423177522647384120) (lf 12550758563)) (node (lf 14698520779) (lf 9298140897932261146678) (lf 14698520779) (lf 14698520779)) (node (lf 909411) (lf 792718203456716826) (lf 909411) (lf 909411))) (node (node (lf 1812127763) (lf 3506533) (lf 738672804677025814) (lf 1812127763)) (node (lf 12550824083) (lf 1144013272002838580) (lf 12550824083) (lf 12550824083)) (node (lf 62127843434573) (lf 16107044964) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129454063665) (lf 1022435873809694758) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671579283) (lf 131951999623280) (lf 936838887815544864) (lf 10671579283)) (node (lf 1405154423445192728) (lf 8486313016404165951532) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 9076770979996205891734) (lf 1035945568885309526) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781975) (lf 1022435875822960708) (lf 16577781975) (lf 16577781975))) (node (node (lf 55528894275619) (lf 13691314252) (lf 7674692301558441803812) (lf 55528894275619)) (node (lf 13356277955) (lf 1135026961187029038) (lf 13356277955) (lf 13356277955)) (node (lf 17114587295) (lf 1022424877082640398) (lf 17114587295) (lf 17114587295)) (node (lf 3178765) (lf 7231871351402665394188) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 286731) (lf 3162383) (lf 7231916387398939181068) (lf 286731)) (node (lf 88255274414891845003001860) (lf 1089620) (lf 8560226089090658467876) (lf 88255274414891845003001860)) (node (lf 14161633475) (lf 100067638165556) (lf 14161633475) (lf 14161633475)) (node (lf 122609976598687) (lf 1130517865209397262) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 1812045835) (lf 3522875) (lf 7674737325460087685134) (lf 1812045835)) (node (lf 33538393350181) (lf 139646903238740) (lf 8191291218610912624696) (lf 33538393350181)) (node (lf 14698504387) (lf 9371981917422762115126) (lf 14698504387) (lf 14698504387)) (node (lf 811051) (lf 1022425977399590938) (lf 811051) (lf 811051))) (node (node (lf 10403111059) (lf 3457383) (lf 936831191234117654) (lf 10403111059)) (node (lf 29140480991253) (lf 100066162147382) (lf 29140480991253) (lf 29140480991253)) (node (lf 12396716465226540220432) (lf 139653412798566) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132507191877809) (lf 1044959919260631078) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14698111123) (lf 139648581034110) (lf 882796790993436704) (lf 14698111123)) (node (lf 12416639145) (lf 102266124582956) (lf 12416639145) (lf 12416639145)) (node (lf 12691760790363645214744) (lf 9298239994716249522262) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16577667257) (lf 1044959921273897028) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 1335443) (lf 3326231) (lf 8117423153333391573004) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 16107217008) (lf 7305766428382346068006) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 139650057355316) (lf 1630279) (lf 1630279)) (node (lf 811075) (lf 1130500273425743892) (lf 811075) (lf 811075))) (node (node (lf 9887652990688889487364) (lf 3293511) (lf 936830091722489876) (lf 9887652990688889487364)) (node (lf 130304812884133) (lf 1144034161046044762) (lf 8191237178713918963774) (lf 130304812884133)) (node (lf 114912724082829) (lf 963872580610719802) (lf 114912724082829) (lf 114912724082829)) (node (lf 1663147) (lf 124807320944672) (lf 1663147) (lf 1663147))) (node (node (lf 810731505810817156) (lf 3391859) (lf 8117360108436166410262) (lf 810731505810817156)) (node (lf 101716973625493) (lf 16912728188) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 981896875664425036) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 972874283179769904) (lf 811059) (lf 811059))) (node (node (lf 12684796045) (lf 100064618266670) (lf 882806686598234144) (lf 12684796045)) (node (lf 105016045559979) (lf 9371873825534146887724) (lf 105016045559979) (lf 105016045559979)) (node (lf 104576584825608357357895706) (lf 9372081028500401651824) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2089211) (lf 1044959922079203408) (lf 2089211) (lf 2089211)))) (node (node (node (lf 581639) (lf 3326245) (lf 8559964868217642598414) (lf 581639)) (node (lf 3288670245) (lf 1035940073407561804) (lf 7674692308155511570480) (lf 3288670245)) (node (lf 5436416071) (lf 9372080995515052818484) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563297027211302) (lf 124804636344342) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 113810124955787) (lf 3424597) (lf 7305703368091958116372) (lf 113810124955787)) (node (lf 91277957943850287122137102) (lf 1144046255204073479) (lf 8117540277710028996676) (lf 91277957943850287122137102)) (node (lf 52232238784583) (lf 13825114190) (lf 52232238784583) (lf 52232238784583)) (node (lf 16980484301) (lf 1022408385884373028) (lf 16980484301) (lf 16980484301))) (node (node (lf 6715326495144419672198) (lf 3408255) (lf 8191291199919214952470) (lf 6715326495144419672198)) (node (lf 30239992635415) (lf 117658348077140) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726246480931749908) (lf 8855401038958056620110) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1859763) (lf 1022438074040942648) (lf 1859763) (lf 1859763))) (node (node (lf 122606218043535) (lf 12080685108) (lf 1044943972181000224) (lf 122606218043535)) (node (lf 1423205656064114740) (lf 1135006070465789998) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 68725718605901) (lf 1130507969470382092) (lf 68725718605901) (lf 68725718605901)) (node (lf 140204310257855) (lf 6493920523659648335884) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1253511) (lf 3375413) (lf 7674593210272011567118) (lf 1253511)) (node (lf 8560118009301034123428) (lf 1080977169192976462) (lf 8117504237917893689392) (lf 8560118009301034123428)) (node (lf 14564335817) (lf 8855355989767643299894) (lf 14564335817) (lf 14564335817)) (node (lf 16175145191) (lf 1130517865746268182) (lf 16175145191) (lf 16175145191))) (node (node (lf 5436219409) (lf 3473755) (lf 7674737328758622568468) (lf 5436219409)) (node (lf 3691421747) (lf 126454441230382) (lf 3691421747) (lf 3691421747)) (node (lf 131405666967695) (lf 14362116182) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114734831) (lf 1022413883576811558) (lf 17114734831) (lf 17114734831))) (node (node (lf 12416393367) (lf 102265185689658) (lf 8191237158922709663770) (lf 12416393367)) (node (lf 105015642742935) (lf 1080990365010231398) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881991) (lf 1144034160575987796) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800631) (lf 1044959920737026108) (lf 8523800631) (lf 8523800631))) (node (node (lf 2885984291) (lf 12482723845) (lf 6936768495413189017636) (lf 2885984291)) (node (lf 140200551866551) (lf 112155823800366) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825364418639) (lf 1130488178395004942) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293443) (lf 882782497342226444) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326223) (lf 8191147079233580695564) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 14362386518) (lf 6936768496512700645414) (lf 99517413531813)) (node (lf 55530505183301) (lf 7527109350565335220276) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967087321) (lf 1022439170734014478) (lf 14967087321) (lf 14967087321))) (node (node (lf 9597722763) (lf 3359043) (lf 6789077440436839301140) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 1035945571099918422) (lf 7674701321951836094524) (lf 90673421238059478307651620)) (node (lf 51132458688581) (lf 113262180548666) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941731) (lf 1022438072027676698) (lf 1941731) (lf 1941731))) (node (node (lf 14161240211) (lf 3342697) (lf 6125057705276382412822) (lf 14161240211)) (node (lf 33538661720085) (lf 12483543098) (lf 33538661720085) (lf 33538661720085)) (node (lf 132505178595533) (lf 927853679062138956) (lf 132505178595533) (lf 132505178595533)) (node (lf 132506789224625) (lf 1022420481317765168) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 102815008776339) (lf 11543085063) (lf 990883183660941344) (lf 102815008776339)) (node (lf 833265998702641304) (lf 11543412780) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14564384921) (lf 1135026961187111002) (lf 14564384921) (lf 14564384921)) (node (lf 15638143161) (lf 1130522267014070342) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 106501) (lf 3178785) (lf 8117504218126684389388) (lf 106501)) (node (lf 127005875314855) (lf 16912449543) (lf 7674737338654227218470) (lf 127005875314855)) (node (lf 98531217821732469624815622) (lf 9298086853637220974644) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859747) (lf 1022424877485293588) (lf 1859747) (lf 1859747))) (node (node (lf 9731940491) (lf 3457357) (lf 6125057704176870785044) (lf 9731940491)) (node (lf 8707655931444491223180) (lf 131950455947364) (lf 8117504245614475083838) (lf 8707655931444491223180)) (node (lf 121510062301325) (lf 1144016568390025274) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389533805) (lf 124807857881120) (lf 8389533805) (lf 8389533805))) (node (node (lf 84023517546404981246148614) (lf 3252619) (lf 8560117995003019984918) (lf 84023517546404981246148614)) (node (lf 134702322458773) (lf 981896879556739148) (lf 134702322458773) (lf 134702322458773)) (node (lf 14698602707) (lf 9371927886321861476428) (lf 14698602707) (lf 14698602707)) (node (lf 2056437) (lf 1022438073504071728) (lf 2056437) (lf 2056437))) (node (node (lf 103364428988556) (lf 113258757996590) (lf 1044936275599491104) (lf 103364428988556)) (node (lf 105015911211163) (lf 9298140892434703007788) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610379350171) (lf 1022398488668962828) (lf 122610379350171) (lf 122610379350171)) (node (lf 8389566557) (lf 1044959922616074328) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 1630343) (lf 3309863) (lf 828740400520101902) (lf 1630343)) (node (lf 7046832169) (lf 1135019265344110668) (lf 8560136023695180660784) (lf 7046832169)) (node (lf 5973286981) (lf 112162400469046) (lf 5973286981) (lf 5973286981)) (node (lf 9076870068535266394310) (lf 1130494776001740822) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 927828394321764486) (lf 3408215) (lf 8560081965106489327636) (lf 927828394321764486)) (node (lf 91882494582086001678942224) (lf 810742501530304556) (lf 8117504250012521594950) (lf 91882494582086001678942224)) (node (lf 61028331806735) (lf 126457662455886) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 1130506871569350692) (lf 1957999) (lf 1957999))) (node (node (lf 1253401) (lf 3539327) (lf 792718200034033690) (lf 1253401)) (node (lf 93696104730989123407757334) (lf 139648580960340) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 52232775721031) (lf 9298140911126400680014) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389566565) (lf 1130507972691607612) (lf 8389566565) (lf 8389566565))) (node (node (lf 999886538786652302) (lf 963869285364187188) (lf 990910671452045344) (lf 999886538786652302)) (node (lf 12685107373) (lf 12482723886) (lf 12685107373) (lf 12685107373)) (node (lf 16980353243) (lf 1130512367516958732) (lf 16980353243) (lf 16980353243)) (node (lf 1148555360443547838) (lf 675616912067182604) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1253509) (lf 3424567) (lf 8117360104038119899150) (lf 1253509)) (node (lf 3959791659) (lf 1144027564110495822) (lf 8191345257408394657840) (lf 3959791659)) (node (lf 1663051) (lf 1080963973643927606) (lf 1663051) (lf 1663051)) (node (lf 15638257833) (lf 1022439171270885398) (lf 15638257833) (lf 15638257833))) (node (node (lf 11879456909) (lf 3162463) (lf 8117540251321749930004) (lf 11879456909)) (node (lf 12550840499) (lf 819754098831573044) (lf 12550840499) (lf 12550840499)) (node (lf 8191291231262545068174) (lf 139652339056726) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718415) (lf 1022421580158320678) (lf 17114718415) (lf 17114718415))) (node (node (lf 14564139161) (lf 112160790339660) (lf 8560226083593100328986) (lf 14564139161)) (node (lf 9076626847213796245654) (lf 837764092583591980) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441649815) (lf 1135033558256894036) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089207) (lf 1130517868430622782) (lf 2089207) (lf 2089207))) (node (node (lf 11476967587) (lf 102263507550266) (lf 8117360116132747804708) (lf 11476967587)) (node (lf 139650796044470) (lf 1035941170838618158) (lf 139650796044470) (lf 139650796044470)) (node (lf 17114587355) (lf 1022408384407977998) (lf 17114587355) (lf 17114587355)) (node (lf 3383707) (lf 990868890009731084) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 7674674273965792755724) (lf 1597573)) (node (lf 810742502000967812) (lf 14630838362) (lf 8560081975002093977638) (lf 810742502000967812)) (node (lf 97926681079912863791333380) (lf 113261777895476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 122060556402896) (lf 1130485979774369812) (lf 122060556402896) (lf 122060556402896))) (node (node (lf 10403045515) (lf 3195205) (lf 6493947549655459119124) (lf 10403045515)) (node (lf 103915728511147) (lf 1144031962022789206) (lf 8560172059089269456956) (lf 103915728511147)) (node (lf 44535388872717) (lf 12483067962) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958115) (lf 124805710135328) (lf 1958115) (lf 1958115))) (node (node (lf 46732801155093) (lf 3457387) (lf 7305658333195195957270) (lf 46732801155093)) (node (lf 103916265447603) (lf 13691502668) (lf 103916265447603) (lf 103916265447603)) (node (lf 132505178595473) (lf 9371873843126332932172) (lf 132505178595473) (lf 132505178595473)) (node (lf 1085498367919390896) (lf 1022424879364341808) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 120409073901723) (lf 94567060373548) (lf 882802288551657504) (lf 120409073901723)) (node (lf 33539064487979) (lf 126455380754476) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777817) (lf 9372026973210245202010) (lf 1777817) (lf 1777817)) (node (lf 135255501242552) (lf 1130525565549002822) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 1155205) (lf 3293473) (lf 7674512145478718750734) (lf 1155205)) (node (lf 8486322021408760414342) (lf 17046683655) (lf 6936804530807277813808) (lf 8486322021408760414342)) (node (lf 127008023109831) (lf 963869283015376948) (lf 127008023109831) (lf 127008023109831)) (node (lf 107598678076773038304280612) (lf 1022431474555158548) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13758505101) (lf 3457359) (lf 8560027921910960783380) (lf 13758505101)) (node (lf 26941189349391) (lf 1080990363332509798) (lf 7674737355146901635140) (lf 26941189349391)) (node (lf 8707854109071898132676) (lf 13690896460) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315693645) (lf 124809065988128) (lf 7315693645) (lf 7315693645))) (node (node (lf 118207768879251) (lf 3375485) (lf 8560136009401529499670) (lf 118207768879251)) (node (lf 9002839869819446395028) (lf 1135019266887614540) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698569875) (lf 9298194953222417596492) (lf 14698569875) (lf 14698569875)) (node (lf 2056439) (lf 1130525564072607792) (lf 2056439) (lf 2056439))) (node (node (lf 120958896734348) (lf 9060515886) (lf 891820483057057824) (lf 120958896734348)) (node (lf 9224218816401005428890) (lf 9372080991117006307372) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029675210) (lf 137998104789004) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1139548161054703836) (lf 1044959922884509788) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 335889) (lf 3522861) (lf 972855590743441422) (lf 335889)) (node (lf 12416524455) (lf 1144026464598868044) (lf 7674728336952530599984) (lf 12416524455)) (node (lf 7047159881) (lf 119858981978166) (lf 7047159881) (lf 7047159881)) (node (lf 1908841) (lf 1022418280549646358) (lf 1908841) (lf 1908841))) (node (node (lf 2214731791) (lf 3211609) (lf 8191183112428646236180) (lf 2214731791)) (node (lf 132503030833297) (lf 94568603877420) (lf 8560262142076933308496) (lf 132503030833297)) (node (lf 100949364644899552838074382) (lf 14362001492) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584210991) (lf 1130511269615927332) (lf 7584210991) (lf 7584210991))) (node (node (lf 5972893719) (lf 3309953) (lf 7674638252865355120666) (lf 5972893719)) (node (lf 101717107957911) (lf 1144031963700510806) (lf 101717107957911) (lf 101717107957911)) (node (lf 65427317907527) (lf 9371981930616901648462) (lf 65427317907527) (lf 65427317907527)) (node (lf 7852564533) (lf 1022431477239513148) (lf 7852564533) (lf 7852564533))) (node (node (lf 158331889188880) (lf 1144013270325116980) (lf 6936723459416915230756) (lf 158331889188880)) (node (lf 16980091053) (lf 688174) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 1130522263121756172) (lf 16980353229) (lf 16980353229)) (node (lf 211114689265776) (lf 7674521151578461880332) (lf 211114689265776) (lf 211114689265776)))) (node (node (node (lf 1384593) (lf 3227961) (lf 8117414147233648443406) (lf 1384593)) (node (lf 11611234467) (lf 119855827861588) (lf 8117414170323392626744) (lf 11611234467)) (node (lf 6107521035) (lf 8855401025763917086774) (lf 6107521035) (lf 6107521035)) (node (lf 893027) (lf 137999044313114) (lf 893027) (lf 893027))) (node (node (lf 1204243) (lf 3391845) (lf 7231817313704694988822) (lf 1204243)) (node (lf 12282388643) (lf 981883685417205812) (lf 12282388643) (lf 12282388643)) (node (lf 8781650092016033906830) (lf 138553095848026) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194609) (lf 1130512369261789222) (lf 7584194609) (lf 7584194609))) (node (node (lf 50031738707979) (lf 119857371734106) (lf 828752495148040224) (lf 50031738707979)) (node (lf 11511025036863824265240) (lf 7600869300864496861228) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9076798002144061571270) (lf 8855419057754612645974) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783975) (lf 1022425980218163268) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013887651) (lf 1144016568994218042) (lf 8117396144929766834212) (lf 12013887651)) (node (lf 1597507) (lf 138546787287086) (lf 1597507) (lf 1597507)) (node (lf 14967038111) (lf 1130504671069667342) (lf 14967038111) (lf 14967038111)) (node (lf 3260681) (lf 7674584201973245181964) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1597575) (lf 3211543) (lf 7674692288364302270476) (lf 1597575)) (node (lf 56628540153895) (lf 1106020) (lf 8560118003799113007142) (lf 56628540153895)) (node (lf 918844288368394372) (lf 12080414772) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 14899937488) (lf 1022407285298987028) (lf 14899937488) (lf 14899937488))) (node (node (lf 13624369291) (lf 3162439) (lf 792714901499150356) (lf 13624369291)) (node (lf 97318390243469) (lf 1035947770123173978) (lf 8560226102284798001212) (lf 97318390243469)) (node (lf 100344827939109294114947140) (lf 139650460008506) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1859787) (lf 124806918242336) (lf 1859787) (lf 1859787))) (node (node (lf 10182981059645284720644) (lf 3408241) (lf 6789194535126662774806) (lf 10182981059645284720644)) (node (lf 103915996995733) (lf 14631026778) (lf 103915996995733) (lf 103915996995733)) (node (lf 132505178579089) (lf 1080976068271833164) (lf 132505178579089) (lf 132505178579089)) (node (lf 958547) (lf 1130512369932877872) (lf 958547) (lf 958547))) (node (node (lf 14832328853) (lf 1135001672419213319) (lf 990888681219162144) (lf 14832328853)) (node (lf 94905178124558541550600218) (lf 8855355984270085161004) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398212635) (lf 1144046255204073572) (lf 51133398212635) (lf 51133398212635)) (node (lf 1040507) (lf 1022438075651555408) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1105927) (lf 3195173) (lf 7305586271203111387150) (lf 1105927)) (node (lf 2751782949) (lf 112159112200268) (lf 8191183127821809025072) (lf 2751782949)) (node (lf 8486466157489772093574) (lf 1035926877187637300) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 65427989127207) (lf 1022438071625023508) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 9961448974183116652550) (lf 3260753) (lf 6789194534027151147028) (lf 9961448974183116652550)) (node (lf 25841409253391) (lf 1144040758115811430) (lf 8560181070686570725444) (lf 25841409253391)) (node (lf 8707854107422429315212) (lf 126457528238156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315497005) (lf 138003473989664) (lf 7315497005) (lf 7315497005))) (node (node (lf 100615985488019) (lf 3473789) (lf 8117450180428713984022) (lf 100615985488019)) (node (lf 34638441930791) (lf 981897979068366926) (lf 34638441930791) (lf 34638441930791)) (node (lf 51133264076821) (lf 9372081008709192351820) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056419) (lf 1022425979412856888) (lf 2056419) (lf 2056419))) (node (node (lf 105014032031887) (lf 139646903238702) (lf 1044942872669356064) (lf 105014032031887)) (node (lf 68723570860085) (lf 963869282075574318) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956382669815962) (lf 1022413881831981068) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9335178535360133824700) (lf 7674485122781442850828) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 598057) (lf 3211569) (lf 7010501416418004992014) (lf 598057)) (node (lf 15637749925) (lf 981897977390645326) (lf 7969885249331675054128) (lf 15637749925)) (node (lf 15638012103) (lf 138550679928886) (lf 15638012103) (lf 15638012103)) (node (lf 62129454227497) (lf 1130511268676403222) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 3288473613) (lf 3342681) (lf 8117423157731438084116) (lf 3288473613)) (node (lf 131953275011216) (lf 1294382) (lf 8560289170271767347292) (lf 131953275011216)) (node (lf 122609573945543) (lf 16107044948) (lf 122609573945543) (lf 122609573945543)) (node (lf 8523735119) (lf 1022438072698765348) (lf 8523735119) (lf 8523735119))) (node (node (lf 3825475609) (lf 94568604278828) (lf 7674692296060883664922) (lf 3825475609)) (node (lf 101717107859607) (lf 1144034162723766362) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038389123694614) (lf 1144031961552699476) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980549813) (lf 1022438074309378108) (lf 16980549813) (lf 16980549813))) (node (node (lf 158331889188880) (lf 927841587856785462) (lf 7674593222366639472676) (lf 158331889188880)) (node (lf 69823216705591) (lf 15435874350) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826911) (lf 1022398488803180558) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 747674506507845644) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1646761) (lf 3391803) (lf 8191210130727875624974) (lf 1646761)) (node (lf 12550758539) (lf 131950321729620) (lf 7674728341350577111096) (lf 12550758539)) (node (lf 13758980235) (lf 9371927874227233570870) (lf 13758980235) (lf 13758980235)) (node (lf 1007727) (lf 1022413882771505178) (lf 1007727) (lf 1007727))) (node (node (lf 10134659219) (lf 3539301) (lf 747680004065984534) (lf 10134659219)) (node (lf 6863008549520194945170) (lf 837769596852715574) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535523155985) (lf 16912449636) (lf 44535523155985) (lf 44535523155985)) (node (lf 7583965233) (lf 1130522264866586662) (lf 7583965233) (lf 7583965233))) (node (node (lf 10671579275) (lf 131951999639664) (lf 972867685371379744) (lf 10671579275)) (node (lf 1405154423310975000) (lf 6863008545114027376684) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 9076798002144061472918) (lf 1135024762163855446) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781943) (lf 1130522266879852612) (lf 16577781943) (lf 16577781943))) (node (node (lf 55528894308389) (lf 13825064965) (lf 8191201135623248773156) (lf 55528894308389)) (node (lf 13624713411) (lf 126450683117614) (lf 13624713411) (lf 13624713411)) (node (lf 122610245099679) (lf 1130511268139532302) (lf 122610245099679) (lf 122610245099679)) (node (lf 3195149) (lf 7674593209172499939340) (lf 3195149) (lf 3195149)))))))
set_option maxRecDepth 524288 in
private def p39414 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x371e3d38d009a371e9c34c93f704ca19c4333878f1a36503438b8dc71a01389e1108ed29b8f0b24a06879b0f56286c64b8cfb0c3e502436c87630bbe0b5c5ee83d904e60f841c293690442316268dcd1b27ee1e3c33382650f4e1eac3788067029e0e341c483d90502371ca098e271e560fbc7544f2b81c60b4c78ac86503c223c441b4ed38f4e1eac1f794109b8f0a043d387ab0e1e0a8414e83ef0472504c7b98ef1008a3dbc6e38ed308a600bc07081e500c20814774c83f0fe5389e3d583890f4e504c7134d1ba7ee19c41328cff0f4e1a643d5940b0e2e50341c6838907b2504c68d82411c4f0fbc78a4d1b84ca19c4a06816b071a1e3c1dd8d1b048e199c32b83750f4e1eac64b8d0119f64c7431286d90ec61d4c17483130c8a4f6c4354d1b8f521a947138f2b1dd24d8415781ad1e6214fc68d54138f4e1eac64b8d0107be3162a08c2391de1503650d85232811502e3c786670ce209943d387ab0e1e50341ec83851a020b24a05540d85920b5ca06940f94365022a06c7a707123404a05c79b0f56325c67d8c5917ba187c36c876307be087c13985df26d1502650f8080a80f013498c82350712005499954058b161fde03087f711b5346e6b085c70a36346aa01c7f5125e22f2a00c2d701014fde34c871327ee1c42420c92f10812ace5598ab501014fde50d8a1f27ed4ffe3d387ab07e54ff60768080a7f7148c04053f992964f6c9e953f784c21cdc397870f0a42148c3c893f582de0202474c7650bc614b42d288e911e622144a6839f0d061f129f9c7410e6e16342bd53f18bca35229f7ccff0d7a2e529f6c26f07820e7a9f5c52f080a10e29f4c37306d6041c0b38148a7cf0604978c3cf25e14f9617e82fb27214f8e443888d11d54f863d387770dd61f32468c93111a14f7e4468886a7bb21c49edc923120d4dde3d183df26ed4f669848936a6fb18949be53d781d6032a9eac69f0e8a16f29e9c4290c854f4636087b8a79f143c27853cd88f212da9e5c46501014e563d592e3076e4b9417d82fd27294f2623a852d0b4520a64998828a78f20d49e2c7f700c14b8e3d586a704fa09fc97153c390664f06497887690f723c443d47ef8fde21429dfc6c30e214ef648b868aa7271b9c3e549398f561d2417d82fd272616fa3f5c7eb12714db617a936ca77706049d953b78d964eda9dcc279079e4ede05c82b0a76b251447052ff87a21eac97f53b38f560bd41f283b285bf098c16c42db85be01dc16d53b1817a13ca2bfc781028a0dca2bcc57f0e7615e29d7c485090200b2323c6250c8d4eb631586ed086e1df432a538988f24e229d5c7790f954ea6315862f04694e9e47089110b461c9434553a58fde244434553a38d160b0c489893b10b14e863da939f8d1624dc4a28910a73b146c245539b84aa0b623f6c7ed11d14e6605c82b2a72f24ec471539589124e4e243802ca72311fc23d802ca5c34b84471538fa70225229c6c62d0c5e00b29c5c93f115f248c45752ff8bae4bfa9c4c6cb266d4e1e29585c30b454e160c083b8a70707d417a823aa6db1e040a2836c92874db44a1485b8c8a216c9c0c93112094dfe13582cb05854bb6976868aa6fb10a432348d3920e248c469537b81de0b829b4c7c526d20b0a9bcc68b11ce248c48b537785d60e6a9bac5290ab54dce2d184a126e323844a288aaa6df23849b6c945126d4dae491885ca6d32174491894aa6cf03fc0935365809a08ca43cc37d00c221e43fbc91d0fed4d8e1fe843aa6c300ec12981ed04290cee1ad838e86630cc439a833aa6bf013412a8232a6bb056407d811903b64d6e4099359926a20c29abc52f0b71075e06e81d6a6ab0414081874aa6a70bbc1d85351828e1e040a4534f85da0db29a6c45b09c214929a4c101080a4d222b4c5610ad21d2a9a5c10f269316cc29c5347807205ac04053458c9a117c996534383da084a9a0c75d06694cfe026827704694cf699b86a90f52066299dc25504a60ab299cd339237e11348e651b7a36e111c22291b8a36f470422691b6a38f4cec8e38445237d4cee2258451236d4ce622a845123714cde3d582790d51460e99b9191047e460a99bc245049645ca99ac241049e4642154c037055212c405d532d809a4cb2999c04d04ae0202851c19b0342428a998c5b50d514cbe49a885ea65b08dc015843ca657013c22f8080a6531bec37f91cca64f0a8417153258c561e9c3bb874aa6470e3c990c75d06714c7e191838e907f24d441f531b84a64c6a98ec38d183d4c6e02681ed046d4c6602682550471227e499889ea62f146404053158bfa186a989c7ef126e1ed238fc79d10fa22143f787ed126e23a42d285a70e3e19e43da531184f20acc0d183b6a61f11a4040530da61a1ed449b87ef10fa24941cd86870e554c3633b867b0e560e6c985c9291262220297dc7a90bda4bea0cac8b10d161fb448c4191832206540165309928a21f2970c7eb128d4a3e97085bea03b4a3480e8497251d4bce31187570d724bca983c1450af54c161778338a6071e9436483d70eb61ee2980c821125e202a97fc6c70f794bf62318790a5f7120c2db52f9928e4bde49d887ea5eb0ba41cd52f3840218e2978c27907694bbe345894725db24ec48952eb8f4214ac2e285a2a5d30ff422c8420a5cf25144a152e58b7a1d241db52e38b7a4b8629a85370059) (ReplayFast.packedGroup 6 0x17041c98913a7de16221c9c7ab07260e5c7aa8f8f0e9e1ad431187a90f4e1e6c7c987b5035624fc49b8e351246251447d88e10c6a15046b18d710bca4f221cbcc99077e0f046108b97071a50021c9cf8f1f161d3c35a86230f361a8c36d876927a624044818905128a24ec49888f5126e238c4898927129218dc31a84091e0a1ed41c98e6302ce020416b80ef0976373c24b828d17150e4e3d487a70f361eac2a9854d0e560e5c23a8cf9192a0e4c3e243978d16168c1cb8c949e0b102435185c1092a14f425b8cb6868f1b6c3b593d312060d1c77bc93b124e1caa778c6671dee012c39b8743009a0dbc7788a229def1d3c35a86671ded14ee10e8a85110e3cac291853a9a93269c5c383bf16e9269e1e083c3181916860ec8d49104114ee4d386670ce614ec39b872f0f2a1d3c35a86230b421cdc397879501024d1c0a781671e0a146c2124f059c3a392407c80311d723cdc756453b8e6e1cbc4d387950e1e1d3c33386730cae1ea43cd87ab0de2146c2128f0501024d1c0a7838d02ce0e2478d853b19e6326466e8c2118b6171429582e9077e0f7c3b3930c8a771d3c31187a90f361d0439b87ab0ec614ec66c8cb71922306462985c705d20efc1ef8f65261a14b466b453b8ec61b643a787a90f361eac29d8413182a313c65d8c8d05ce0efc1ef85c50a564c3229dc74f0d6a188c3cd87410e6e18d47bf8e311cbe23d447c853f0a7625144988f831202249449e86110c861cac3da857b0aaa0c1460d4f1b8f4e1f6c6718cc512ae104c4788f1b106e3d2e07181e09e8300d479bc5411caa046c78fc8d7102724d44094f058e9e1ad477bc6230b4301342d04e718ffe4cbc1694e55889e162a727c061014e37c67ae87f2934f148c3c7870f0ce6165c30985130b1a503c995804b009237c44d38e551ce2379473182bb09a226ba4d3c049134e380c7278e10934f37c402587370e8601341b78ef71c9e3d2c4d38f369c9f15647274ef780961cdc3a1804d06de3c7c4d38f409c9f1ea43d38a5d153217945454df1809a01240258df11c9e3bdc782855909a22972769c41110f1269e1a282bb134d2a9607c812c950b221c339821d1e561ea43d387370d321cbc55287171da61e54542940ea82305a40a35359a6b21ffaa07c59727f53b4e76987a70f563274a06cd0d07c22f8a7acc7630ed6322a437c93110dd3b4e44386670ce63caca068ed31eb1503634c8aa51b8d502e3ab9409926224a43954ed380ce0e2476953f9925e23629fbc82f27e324cc40353ef83b223646a4c92f10652f365e693f11af12f362f185e71a9d2a9644386670ce6087479587370f561cbc55287951a922f340338389278e3b4e7698d0517c6088462f53c7993a0f7c62f4f658ec61b642be8f650af54c763b186d909e613c47b2c5df084e1f149c786429c4f177c30f4bcd8ce6199c39b872f0f2a35243d58bcd070a32745188be31a0a317c1f08e26979b2f347acca3101012f363d582d7043232743d583d9173630941de8bcc9d9f01843fa892f106607626a4c7a71a192f361008ece91a71da42ad88d30c852a963d38d0d110e1e3c38786670ce6195c10e86231e561ea435186990b2e16345528ced179a352467b4bcd8eca1e6c35186990f560124026804f13e62af45e684f10db21f149fc8a6c9a931a6435187a9154a33b404080ef01d6352430784bd084a3d627b0c8bb1ebb24d43ff4f5999c2330c20985c31f053526351869909e6334c21f8d0508523e5a552c5df154a178c2f28a951a92020407584f2954b177c5528d790102179c07584f31a9d3cc60758080979b1d0c39b83db07be0f841b58bcc910f087479587a90f4e1cdc34c872f0e261c443c887931e62098407988871eba0204542caa5159a007c28d86130a261854527841f14da3d645424f5d8e5e1cdc3c887a90f4e00f45518ac90a36184c2898615149a29ac5418f59882617942e192ca910f1cbc39b87910f521e9c443803d146a285428d86130a2618544fd8a01140e104c2e385e52595221e3a786b501e61cbc39b87931e62188c34c873f0e6e4ccc32882610102168651187a714721d8c36c87a9142e1eac4f5879b13560f841398ef1070a272c1df82e90736220c4408887124624c444689171252253c345872b0b421f12778c7a714721eac4f589ab07c20fbc4ee82211de1087679586991eca087413086730e253cae39b86990e5e19c43888d1b88ce1e4210ecf2b1a364fbc67f87370f561cbc98e8f610f22199c3878f5d1eb2114c16487a70f361eac50d8d01192e287450c940919f6034c16b861f0db21d8c5ca8ea517ba177c137816107c24da40f0821d278d4c76a0782d726394fbe79593eea63b325c1e08b949ecb4c7468d872f0e6e1e5467f8f618f521e9c6808cf10b1a339c66d85e30b8a3d943078f60a7df1a64a068716a63b346c795872f0e6e1e4c339867127de4c741df8cfea7df1eac64b531d8e861cbc60f833519fe00e435283c1143e2e5404082d71e9f02d41584f318e6e1cbc3c8816f0f253cae68d8cff1e560e243d387ab07de504c7a7931d077e325a795c7370e5e165c3ca4dc78a461c5a68dc72f0e6e346c3c986670ce219cc3ca8cff07761ea43cd86990f56371c50d8cf1192e33ec2c685970db21d8c6738cdb281a50242f187510b8a1c5c16b8bdd27de0f843da89430f89)) (q (ReplayFast.packedGroup 6 0x11cc2e393a087271d3c35a8039006e00ec01e86230f361d0c39784130b9218d46e58e311dae23e4498893d0f6a0eec146830f06722622060c74f0d6a188c3d487a70f361eac50a8a3513d228844fd86d908e6171c50384130a5618d447a88f9128a24c44708911127a16a434583990f69017629d872f0e6e3cac44386730d321c5c10e8a851de2141c75a83930de2107c3ca8ea10b2e020406982d701de03ac6e08db71bd60c0402080850182202c403892f126621dc45c850900be01741bf441f8cce19cc3d387ab0de21e3c20f808102ce0e2472483ef12263aa26e0c7ab1a920f6475249138f4e1eaca038e99069231845e483e1189120762fd861e883f034c07780eb083e36dc6f588b9010a010440e474180820302283c393043a221c542853b1de21a6438b86231e56141c6e08dfb0cce19cc32b87a70f361a8c34c87ab0e822c645948b230b2e0204075891326391d060af86731b9e19cc35186991c0e035c0ef882f1266201c6e98f8b1bee1d026e9ce07008e165c04080ef1bfe374a6fdcf2b043a221c542853b0d321c5c77885070ce6373c0728f2b043a188c4438a850e9e14ec34c87171de20e4c2838dc102be1ad433386570d461bc40ef8833106a20dc497891d11e221dc45f89570a121f6c02f8447089a0df431a876711ea25144808dd71646333c6fbc5fb09e5375e36c86428a0f0e4c39787371e56221c33986990a761c5c10e8a851de2199c37887950a0e034c07780eb1bee107c45c88bf1266247440388351bf6375c70580411bff02140604dfb82c207826fbc6990a761c5c795821d110e19cc3338a851de20e4c39b872f0f2a141c07580ef01a63e746e98e0702c201040428e03105e207649988070181141e040838902ce053c9a386f10a0e3e7471c8e6701f237ec06b8e071bee3dbc0ed80430f5620bc41b893311e220744ab812d02561f6c2a9855507be3e947c584eb191d37ee0b38e6700860e240a78dfb1ede077c4178933103a04b409585490aaa0d247c5932d1df5141e040814f0de203946f3841f8a12141c2298447089a12347c78f7f07fa107a6fdc3891bef1e9c3d583ee8feb24bc3fa80609bcf230c0ec888b10713796284940300c1370633986f10f1e3d140728597010203bc0758dc11bee010404280c1100e24cc41788b903b20174284491395be0f8458748d580c23ba410144cf91f224c449e439782ce02021c9c4c31e56221c34c853b0e2e08745428ef10cce0e4c21d843f26c600942a483971d6a3dec3a093d71c0e035c46a8567099d235675a88d91f391d0633393631ef61cbc39b86731d6a10fc2a4843b00561e9c3d58741046a3bec022858d0f2a3e740b0844f0b122354499881d07de0cf41ad81311ccd1d0675a85490e82381c06b88d91f3a159c2b781d491b3058422789128e831d0439b80eb11b10e5e79584c3110e199c10e8a850a763bc41c9843b004a10fc34c87170ce61d0439b839701d64f5c46cc0810b2604ec2fb857a872f3cac4438673150a14ec34c8717043a3bc41c984c30cce10fc9b1843b072e152401587a70f563794267856707e6039411a88d91c163dcc77f82c115bd3796795821d110e2a1429d8ef10726130c333843f1bc317dc3ff48d988a6058448947ff8b1a187a267d3f30ade187a1cbc3970e821cdc39785df099a1ffc3ca857b02ce133a3ffc593099f3cc46f543978e6e1cbc1cb87950ace3b0a1cbc5490f1e3ae47568ec308a63c142b98ebf1c92010c0ab858911aa24cc40e8aa5025a387407e819f1ced0e4e261821d110e2a1429d8ef10d321c5c33386731e561ea43d387370e5e0e4c02384cf0f2a38343ff84470992131c1cb8eb91bd63b0c075860d01024d1c0e3814f1c3a23647244dad926620721cbc7370e5e1e543ff84c70992111c26187a90f4e1eac37880e51c2e0b5c07780eb1bfe382c7088dad08521554306802f072e37943108dfb037a06ac1ec8de71bc20c049ae4e178e6e1cbc3ca804709861ea43d387ab0de202049a3814f02ce385c7358e0b1f5a38f430680f903963dcc0ef882f106e24cc478881d12ae2a9409587db08520f7c64c4e178e6e1cbc3ca808102ce053c9a393ef0b1616242aa8e170c42150472f85d908491ffe0238f9d1d6a11240b087ff01024d1c0b38e391cce23662aa858911aa24cc40e8aa48fff058422480d301de03ac6e98e07005e02140ec8831106624d449787ff11b202a42c5848d082610947bd4e0d9e56221c33986990a761c5c10e8a851de21cdc3978393099e1e543a086f10a9215f40b3808101a603bc0758dff1f3a3ad422481610b12236449788331c0714ec0ec8eb49bff111c2648e0b1bd636b40b0858911b224bc45e850b091a125c2128dfe899f199c339878f0b1a133c7a28eb502be3ad435185970102034c07780eb1ba6381c017808509a23e943078fa1097a077c21288311ef624d424d87ff0151373e0758d638b2e0202267c4c709921a8c2cb808101de03ac7088dad0c1e383425e8499197210a465f4393843a221c542853b1de21a6438b86670ce6195c3118f2b0f521a8c7c583930b0616342cb808101de03ac6e78e03099e13347cb860f1f2612f424c8cb9197e32ec29688d2924f4f6c47343939f1e3cac44386730d3214ec38b821d150a3bc439b872f0f2a3ac40b08f8b01ca114c33386570c42) (q (ReplayFast.packedGroup 6 0xaba718c6230c4a366a55cc2d7157138762fb93069be30e246f84e17a5be482431992ca9c0f0e2409e836e9bef04f46fb45938276164c7034e11a37a18cc8c04e078ee615e42bd845b080a10ea3ccc403090e381c30647978f2e1cb43cc4e0d8c42358e2ca8d629c1705a40b387949c0f164c2be4e038e7a1cd46ffc7910f2605bc1c74dfb8b2e187a6fbc5930af137c61c380809bd734142148cec9ba71dd433983870f25373e034801d0429372e83f92b109924ab26e0c04b009a0dca55cc6e90a2e1c5a541c775071204e41b6487d8c4a1b743b582210c8921e60ad88788fdf1fbc43e4a4d8e6615943ca49078c4623d443386370626195c1ba879290ff1d3c35a86230f3a23d443389370c720c542a187b490ab18ac55c48078ede1cba3cdc86b0d4b248c42a4233806e00f428d84c080c728b43ce8039007608cc398862b0e8e018c3528a1b135227a4510879b138e1ad43a7885b06720cdc4ed83bb06ea0f7417582210ed61ed41a6886f12791a960318233145a01743a987390f3a286c4d489e90d6a0efc3cd87b5126e251443e85ad07b60f84352479b8d3e00dc01e85c1097e27ec2e48a068b3b11d4975406380c601c411993a90c5601b401b803b135228842ce89c710b6201c1e489db05b226341108ee71b760a24763459d846618ac51089a900c601c49d4806f007200ec180859d13b60e3c1108eeb1c420c34763459d945a286c119862b0e721a8401b803b00ba1e6c54144a58c1e06c2119c03d0072018c00a803b00e20174252859d0f82293450d89a913d2271c31186e104e60f8442d823313b60fbc55c876705d62884110922523b218cc3228903120e24ec491887f10e24ddc1a683bb06ea0cc2526c9c713db0f2c403c039007616be3ae93048b3b16742d788070ede1cbc3b793930dce01c40368039007627b43ae82ef06720f241d382d90d52293438b49ed87d2258a403c0390076275c3ae89ec8b3b1dd442d89d70e5e0fac4b144a5945a018c00a80710b3a08cc55c84a5100e1f04037830100e20e3c0318015046600e401d83ef135227a44ed8a2107c208846e0480780de0c04038838f00c6005411980390076286c4d489db14420f8c11088071b83486c85d830d23b1201e4ed89a9144208841c8806300e20054119806d007200dc01d880705b226341e1820123aa42bc8b98ff323ae038c0ac83a903c2454c417808701f636de4148178894b167402e84a50b5f28d43b793930e5e17f41f645ad84e64bd2252c07100da017440382d9146a1dbc9c986e70e5e1c5c01c80370022005c2d783a9074e06c435485ad094916be01c80370022005c0db81af0b5e0ebc35484a589b612942454ab98cce1dc42834aa3852e1aa22ceca1b0eea28b4180806d007200dc0318015007601c402e859d05b229d411a8a8307b22a8c3e0898d078608048f391d7135227a41f082bb035e47e482e81bf07e52a8e01c80370026004451a81b7035e4e4c39785af03860662541c06d00e20b6435a86230ea60bd448b8a35131a0f0c10089a914421b84135876315060f6c4b593850d3a1c4c32b863711ea23e44a289311202214c32282b9051d2a0e4d4807100c6005411a806d002200ec54191e923b20aec82f80cd150b1ba4289871695070f944b54a758cce29ae3728712922f0f9c39746a58e5e28d22ceca2d0d6a188c3ba87530f3a00dc01e805d0b3a1cbc51a89a90dc21a944f483bf04e60ba41f0839b10fa220c4a28923126e245c3da868b0b8211bc25f89fb0926123c81149298a5a178c2d2485d90ba4a4245bc923116d2176319928c8d4b0bd413c83cf076116762ce86671442167432b83db145a1ad431187530f3a00dc01e86a48b3b28b42ce83db0d6a1d4c3ce8a2113521b943888a07100e27a41df827305d20e6c43e8945126e1ed42e4851b13f516761ed8a2d0d6a188c3a9879d006e00f42ce86a5900e27a44d483bf04e60ba41cd86dd10fa220c4a2892311ea24dc48b86350f6a1a2c2e0848f08de12fc4fd459d8d4a0b241ed8a2d0d6a188c3a9879d006e00f402e880713d226a41df827305d20e6c36e887d110622044a28923126224dc42e891712521ed4161868b0b8218fc23784bf0e5627ec293859d08e2285450085ed0b6d158e2b1874a949b136c00880170bde4e724f8c2ff0e95216e3ae885a93df1e8c13983dd0735201e01b803b100d27b617783cb067123ee47d892310d52656147899391f224c442949898d3a1c5a4c0d36b1105244e985872a922310a495e49058be6187a42dc03900760bb448242c78dba1dac110885b058d24161c2833691c308047664887847e3c1a43bcdf100c1201e13c879b879e0aca39bc51b0e211cbe37387cc8d4b00dc01d87130d3a0aba34cc5fd1301141e3728650883f18249c943938dd2144c388421d8ee616343c840c1920a24c445a405d80ba00dc01d8887043a1a94060870f055e146c33386230f521e9c3cd87ab0a0e1adc1c98aa3159227c455c899d08e609bc36c868b122e248c473851314d62a0c2f2938687271adc32b86230f521e9c3cd87ab0e9e0e4c20f453b924623ea283c62314a6291c4f68a4d1326291436c826f0d6a1d3c1e085131476107c2f284750b8a4c4c9d340c180ba00dc01e88870cce195c10e86a309760304516441f93de265451f8a8714f629d41e0826f0db2) (ReplayFast.packedGroup 6 0x4e0e1328674a6ff09e41db537387960eda9b7c261071d4da62ad88d111c94d9e9a585a6a6c708044835357812e03428e8d18d0c8247428ebc6b723ad486e2e1921b12354d4e28685d70c394d464a3939712354d2e9b787b4a693176431053458bb61eea9a1c09701954cbe34987b6a65b1dbc3e553278c6a4c7e2a2931d919623f2989c0ed019d4b7e23a92df25d54c4645b88e6a61b1b1c3dc530b8dde3e3a983c6c70bba1eda97ac52d0b8e4bc623985a2a5d317342db4eff8dde3bfa972c69b0f954b7e47388b709a94ac63ad8792a55b176c3db52918a564a3e23a85a2a437151446388e4a4131fcc43282d28a6715e42bb8533028d47a62f5852f0b6d47661318674a3af104c31a51d58d6a1ed28c0c2730745454e3b790bb8dde1f2a782c6ef1e0922d645a88d10ab542be07580cea0ff09ac47c44ef8d3613ba82fd2ed12053d9630787ca923711cc48d49078eae241a3ccc4810f310d1e312834692c717f44b14ef18f3e3d92775c0471de138763cf93689c0f1e849b9421584ba08526ebc7ab26212a963ce930c949b0124775459380ce164a469c62511a52566290940e92af37049f448e98f4623a24a2c7a9251d0b1e31282c692771da49e949358f564b92322c6250c8924ce3c08e1c92631dcc703492f8e76293248bc7a7122d16b63d185ac925b010c552492b8c4a375a20fc7a7083d24a63cf8928924b1e8c9f6433b82ce0cea491c6d726fd2476365939892371e849c345618ac24d2248cc5612695242e12e931e920303bc993439f8f460e7a31ac6230c69046601881188c871894321420580660812103c033040d080e0198202882f00d420b4415806a105220cc035083102ae01780aa814f00bc05340a9805e02a2056c02f015904be021812e825b010c0964131808604c2095c04302550476018811c817f010405f40c38082030a112c0450449089e022822684470114111411f8062047a20dc035083508a60228228823700c408d442d808e10b2217c047085d10ae023842a8863011c21848f7927623da449c94511251fe64a287f883d725140f548f3928a2402466c94511991f9648e87e49133247444c484d923a2132421c91d1085200e48e880290c72474431480d923a203245fc91d117d229648e88a48fc724bc3f148a3925e242a425c92f109520864978820902b24bc40a488d925e228a42bc88d10ad1fee47987fa919723cc46548b191e622c247cc92327790fee49183fa907724c441d4869926221a2463c931118d227649888f89117222c44e490f9116243a46fc88b11bd230e44588c2921b222c4ac48a9911622a2478c8f1121921964788864909f23c4427484591e2211248ac8f112ad1f8649a87e091db24d44764897926a225a444c93511111f7e49987de91df24cc477472b925a1caa44ac92b0e55224e492872a8d17246c345489192321a2a447c9150d150fee44983fa907722441fd47fb912a0fea3fcc88f07f507ae41d81ea80c31fec03047f38ff201823f8c7f300c11fa63f88060801f1fa400747e58fca003a3f3c7e7001d1f8e3f1800e8fc31f84007505d88261adc3aa84a301460acc0fd863891c7251c49d88e30b550e6e3d1839a87471e8c1d1439d8f460e721d0c7a307411ed63ce87b48f8b1e7c3e245a78f42169a2d5c7a10b55168e3d085a28b4b1e842d245a98f4216a231bc6230c6d18e631186389ccf013c7334e6b809e39aa55cc6c51571408e0259410900f1e9c403472f8f4e1cba7f9c04927ad141e31585069f5b1b2c9dc42338d8608ca02ec7a500b93e9602793ea9f431eac9784f9d8f564f9a7cbc7a527a13e4e3d393929f1f1e9c9d54f8b80964d427c1c04d27053dfe12993649ef700e49b34f73809e4d8a7b7c7a926ad3d563d593529e8b094c9a14f4184b24d12154c0f1055108d60268234846f013411b423b809a08ea21ec04f0879110602784408877013c21d4439809e10e221fc04f087d1f3e3d387ce8f9b1e9c3e647d18f4e1f423e5c7a70f951f4e3d387d28473013411c42138076084a2ddc7a90b7516e63d485b887731eac1dc45bf8f5216fa2dbc7a90b6d16f63d485bc8f771e943dd41f98c5e07e2066c0490199034602480d08cab18ac32a4149809605220a5c04b02950536025814c819f012406740c980920322065c049019502ee01b80ba824f00e409341478096051a329c62b0ca5194631586508c9f18ac32742118076084210cc03b04313cde01d8214842f00ec10b441d807a1072211c03d0845108601e8420884b00f421243b18f560ec21d9c7ab07650ed63d583b4876f1eac1db47bf8f4a1efa3dec7a50f791ee63d287b88f6f1e943db4e3d8f3a38f26e7c03b1b9d3cc63d493d49e5701349d44f1b807a4ba277fc7a71dfd1f7e3ef800e9e0b1e9c3b78eff8bf21f2a77dc4c30a113bc62238de49dd7032404c8ee981361aa276bcd0917c60b2c5cd4ec3887a18b4202874a9d7f1d2c0888eac9d731a8413f827d0e963ad6298853300593ab63508eac9d6305747a04ead8d3e02849c64ea986d607241b74ea5a41e48dc1a291209d4300a4010848a9d33101c24580210a7139de0db81b3012202ea322c6d90c8939ae26c8e67880610ea731c7310e721e4272fcb430bce2d52724c6b904020a3a2bfc2f507ca15fa71ec7a10f3e366271cc04f0af138d631786a1042a)))) (q (q (ReplayFast.packedGroup 6 0xb541328712aae70d14723556180725582ab8cee31c860c347a6550faa1e18d2ab7c62b00d601a433a556d9f4e1bfc79c556b8ce21c4268dc7390e6211a468d53a78e721cc49d3556984ba3cdaab3ce9f1d2a0c3470d4fab9f2a3eac2aa8e6eaacb095411a556384ca0e3aab0c10101224e32aafc62b00fa01ec33a555d88523e62aadc18b030e00b23fbc7f70b0955660b4856f0295555e12b82369ef705947bd555583da0842aa9c2fb04fa0ec2aa8c655277a193aaa7c6cb056547fe81091ff05124932aa6c0ef01e612eaaa5c70d0e0e1aa2aa4c47d0b9a16ea49cc74912712516353827d04fe2512a92c4132a49551e12e8218aa8b0edc0e183f4aa87215453a945304aa54c2a29c6e50cce1c421e6c6c1079a514aa14c77506d91c6e97a85c728511c6638d868d0e311cde36187369277189449d4f978eb63e5aaa0c6f909a554fe173876d112554f60139364aa77059c0a648f391e624da49cc5bf091224e2a9cc52f0aed51763ba87ab28b954de24184ecaa6b096c16c55338bd64ba2167c24f01be029c1678f5d10bd54c607982d8aa5f0bd41d8552d8dce3e3aa95c8f9112954a62fc93eaaa4f14ec47355258c6a127ca91c8b111f94bf6212846525f954862f787caaa3f097c10c551d88ca1092a8dc7a70ef65466176874aaa2f09bc1cd55158efe1d2a9e6c50d2799544e12f8674aa231cf4199550f91ee247aa86c2f302460cd29a7c775070a4d3aa1ec7ab28794ee633793b90ca9542ea8281690292408c2b283652a0154260a483eb0295541e339806301015416084810b2a01540ea63841caa031e243c1874aa9ff0b0411154fd861a080aa7dc14b29f3042c084874aa85f150407c811c898350bc33a44b989821a4c25c4de781ca379c28254f785f609f41db54f5823253ce1bb887b1031534e22283f90236534c20a54f18c820892a77cdad025553b6324856d087952b6a5687f0a9d71a5435384bca9d31c2438186a8a9cf3d740558281043153961938126a9c707fc20c54e19152209a27ac113061a150419b8c3289df13bc27a48658fe6219416754df882a222c40254dd88d2119c03f807d071e1d743c8546f80f651baa6dc12b0016088aa6cc2e104c2098c3cb54d788be10faa6ac68d0d3612f2a69c88b1035534622587f4a99f01fc17054cd85da525a258c77b0f9d129e3af87be86e3129c25886a886d30dc439e8368a997057407c8555025d53269ed8894a92703a4a4954c78a1a10e2a62c10d0e95530e07694c189c60332a5fc0f9023552f60f88f36865f097c0139355065e3cdaa5dc119000a029aa5cc36106ae1d2aa5bc8411002029aa5ac0fb023552ce26f8573087152c649694af903e52b6409811a9057166c41554ab908a2062a54c34503ca089aa52c0852949529e7ae8808a8f70464a3d812c8187021406154a58e825294404482b81fa05ec0968821105552967ae80a8a947023c07480caa9431d1c39c836ea93f120c30085bea93b09e49bf83cf05de0bec15882b32937096c79b549984ba084aa4bc77506d54f2e01e93caa92b30945cd83bd1939524e04780baa7d317649f44d658a5a14a46b2549186ba0d64283548f81b2035c8cd548d81161d029ffc0e501b64132859c031006a00cc85948c191e22302526c0eb27fe2932a45c35b029952263f988f10cc9521e088802ca90b07941015483853e084aa40c0eb05b151fe1ac9412876b09e41da547d823251ee409881ea8f31b843e254778d2a0edaa3ac2e7283d51ce17a836ca8e3092c9e2542b8ea250aaa2fc2f507ce517ca3043b387660ed439e869d0f99510e35b9442a8df01d4170546d88e6128aa35c75b0f2151363ba944ca8d31a049755467820e0522a32c38528a9518e13c83cf076151863bd83e70f99517e34e83b8a8bb0bd43a553d78b064f5aa26c75d289938763708e1ca8b71bb43be84370c9d18de10087570c6d516634483a2a8af0efc2d6545585da4d02a29c75f0f7151463ad8794a89f0bdc11a544d870a1e52a25c67b0f69512617683850665511e06e80aca88b0804189543787ce0bd43bd94370f992e7e35d8b9e8b4b14ac2d25443882618e2a20c3f5283950fe1e58f54a83b0f2ca0e543d85de3ae47aa543b8fd61ed29d7d3af0d5150e675c83b68d0b1a142d154218ea61af4a1054378d3a50d61dc81a5076150ce3b787cea863023c016542f8ee21952601c6e1180550b607281e0a8571aec3da54298d764d2a6c1c76b0eda360aa13c165028d2e7e35e8b9ea84b1dac110887d28474f741a6542187861ed2a0fc6250ed65022a0ec2ef076541fe371907e9a2711d42398d12a837039476754198fea202aa0bc2eb07391c7e38f839ca82b05a40a6541384ae08e2a08c2ef06694dfe1e7937e854f0a9c354540f8d920f5c3df54078a521512a01c27907614fce23e85d30b794fbe177874a81a3026406853ed84f23d52974c47d25d14fae3bb86eb0f954fa636580b909794f9e3ac9408a7af195c3c848cd88261adc3aa85290a8a2324462853b119a18d42ad8657084e193a9cac18d27294f5623e85cd031a16f29e9c3fd08714f462098545093e22bc46453c9887200ac9b253bd84b24d929dcc1f526c94eae0838f8aa753176c30b53a788ba117c3c853a18fda1caa9cec41324354e6604b80c8a72711ac3ca538782ce051a9c2c5150c3d) (q (ReplayFast.packedGroup 6 0x4cac013838d1e6d0cbe3c2874a86574304014832f24920cacb3055cd81c2491a195c151004e0caca8ac0f72cd22042197c32f067a04a4013878f2a2954f619e81290036004c01380d3010205bca8ad3651d49538e222858724850cbe0138f3705e6430419792490f1e4d02a65d4e1085d161e0149612865f009c01496612996207c4098151065750bc1808f3680b7016c91b8251249e09248f38243241e08f47878f110b0e0414197872d0655192e00d801301d20484040458780b648dc12491e7004e08f4ae68f3686c3150cb1e432b804e4d9411a82f92a29085607b8f1e80b70d848908029042a49142c383012cd60cac86096132486016c3c79248865759ac2c382f32a7a08f40138f0f1e22041419596310e96483c325823680b7155402f805b285e15042c24587aa7a08f401396650b0e0854922953d0f1e538c92456699b5a5802a71c361224208f401380291e1e3c4479b91e7047e483c11b863b0c964d54860966107f2017c2aa842f1142204c44b94e28b0f54f4013878b047a599210ac23d2a7a009cb32953d06c2448402f805b047a004c01380291e1e3c443c2845f0f161e3cb3693552492483c860823f23ce584c9218541042a5884180942f1022206c9f888df2cd2161ab36c64d046d59aea9e823d004e599692782452cc959a61b0912100ae00a47878f110a92154cb2d8439249a192426195f30e9641ac087948d22a9538e02f805b285e1504a7156678966593c8025661ac26490ab2dc45f087954f619e805b06c2448407b812b1b5a20bc02b81d923290d8611e8f0f1e2254f4b30923706be0d84b2d5661acc2090c124920f26c2479aa9ec23d2cce48dc0b3953d071d599e11e8027048659969b2920eacc71e1c3c694f8acc303fcae6c3012182016c02b80f72cbe4652a9ed5cd047a3c3c788953d06be1dfcb2dd20f2cb608fc8f3553dab9a042c7878f112a7a483c11f966123cd54f611e953cacc31dc418c55cd847a009cb30924f048a094490795cd246d59867878f112cc21d74a7c566181fe042439687850669597e08c965d902658fab2dc10b004e0c6479b5659846e483ab2bc5412cab107492143fd87fa116420e56539d4a094c8f3565181c2125c054564f810e02a2b1ec1592c7958ce45e88bb111a3d74b198447085516860a985a1025959361328080aba70554128812b06fa209643d8824a95f0544a5795d2ac97095c1c7564988c60202b23c0d50e815916a7c8148ac87117421c564181fe06cab1fc83103c158f607c935aac77130c271924507f258e62ac842a86bb03fc0e2814886a70d741a9874aac6f097c995498783b205648604985930e261404056358dde1f42b19c009015158c6121823f246e0c9c8f354d1808e5342b17c75d05de15a2b16c01300360202194c0110032020218cc32906321d2ab0cc447098e14120dec1bd2c3152ee7ae94baac57126c054562980863b3ab13cef71206191ab12c4b30839588e3b987710879588618c8f368637049c18d832b0e95587e28a8d62ac3b1bb4328561b808e00d42228ecea96b0564a5a40958126025435456198ad64c2ab0bc03103c220c441988130fea000c08d5615899a1d02b09c4650841172e3d985caac230b0405f555584a65552b07c4c90e8152b601894acac1b00c40ae84532959582e1fc8641085958260df9398ac0f0a8c16d5605810a125c055557f8d8a55fa985c16928cd137626e84e70d511816302930aa9a7150ca695603837a519ab00c555025957fe07d830d023157f60b4856b029157ee3f9887b06ed57e603d807f084200a409355f78056009c210807d024d57d60a980fd0b4204aa78fc11b0b0b3c7c2c245718ae2042c0a45023820e408aaf9c4eb0871081e11f81e5040d57c60718ece81330264066535b83b24d6c08d53d388b213ac9e9530f81e64c3aaf7c035089e4f12af6c4ab083957ae04580beabd31b2439883d70f710de60af8378abcf025c9c655e5870a55a2af1c04b009a5282af0c04b020e4e340bf8146ab8357047658f3b061e38a2aefc0d71c09577670d815d1d6d576e24b80e1015957664fe8413143d575e185815b023157560a895d381f204aaadfd5bb1f0e11347d34887ab7e221c77155d1861e5212ae7c16102b238eaae6c35f046d572e074808f0191572601d80370565571e06e95c5810e029aae1c62f29355706ae08e2b0612387aae0c30b061a3b32adfc24b048a3b1aadec03500663b52addc45508a23de246ac1e511a956d6ada87f0ab7303740728dd0ab6f1fd43f888012977204ca5d55b59026047aad9c031006a38baad8c3272ad156be02280411bdd56b604780cc90cb1bf44324f39ab5a3ce41208f06ab5b093c1228ee68acf11742b355ab904604b2ad4c70f2705569e07d8eb0ab4b1bc49c155a391f2220c1d055a19e0e3ce415d8e12ab3f38b42a08f688b37166c736559d9832307c2098c14ab3703740439599814e4d669ac81d8ab2f1bfc76455698c5e55a2acad30910cd564e271843aab2318cc755558f82a604b2ac6c04700863982ac5c7390e8a18ac316857d0af6137c21d5589818a13caac3c6890b515616317958384be3cda993c6b708264c9aac0ceab0a823adaabfc2d70e2d55f63168420aaf701b403b80f101e638d2abcc8f10fe5159e315862d0ace10f2432c2bb10c955de7ae80a6aaeb) (ReplayFast.packedGroup 6 0xa6c0954eebaa7a00d4921802908b21074a9e80352486116407b813301fe44848ca802927a603940a9848d1bce3bac2d0560f88ba0202a9ec05b026603fc890919500524f4ca9e55158116583a3f4c0290266040c08293d3232a039407f912102a6010c02d80f71e1e3c44b1887e91b5a58a492296012a2958c601480352cc158a622f80f700b604cc080915501fe44848ca802927a6573480280e502a6006c01393f11b5a04ac096833d0a9259b421c8ea509864d1ca4680e920d54f4e22193d2ab9b00bca9ec0e52833054cb1453d3889a3d0621092429dd7130c2a484388c931e1c3c6935485370cf4a0c41358266009c20c863323ce048c79b4133aa7a3d0409a924f0536492432490c1232a04cc9238eeb2c62490a775c0f726b600c402d80212b9a01e422c924527a61be477555cd8a7e492c08391550052595c15a848d200a021ca76d359015104ce7a08107035e43047a0953d026a493c14d924908ae192402d80f70042006c00980f129da490c2a094ad008e0104922906b08b6138c0408133019553b6014846129d954f614d9249218200a4a9e85410a7e490c925919501ca0374923900508c20ad2a9ec135249e0a6c92484570c92162e86080f70236206c46f858aa963150429f9243249611641fe82b5095657348024f41826a493c14d924908ae1924860805b01ee00a489080432962490c2a094ad2a7a15242a98555249a4914154c2a908b63d04923553d88ae3c7aa58d121026a493c14d924908ae192486080f72a7a4654a5884572cd254f40219664acd354f4021803100b6118492380e52cb1599629f924b08ae00c402d8029056a401406e9659a78a236c2c4553d808600c402d80f7005215242a98555249a491422c84390552130c26f87f5295a491c45e9657091a1412a61c4ab2495506631d86412cb10aa621c84df2be6491c06d906a853704d492782a9248e11548ca80e50536491422e8649218200c402d80292a7a10e426196652242041c0b491552c5a530c835804128325232b32c03100b60394b14553d81ca15bcb149120a98703a48ca80e5218200c402d96292242041c0d74987906a0762154c29b248a0084a6190c1232a0a6c922864920d60aa400d80131ac50aa606b845d01ee00a430a851d26b6492c20e854324850a6e3248135249e4304018805b130e491c233829b224205a4b1680d329a220ccb32429b804243048ca8987248e119c32480f70036004c0138f0f1e2259a406980dd2a7a035c0409005025641ac0b7881f246e204c08c8301061a479c154821105361374ad64987826a493c8ca8649218200c402d80e529a220cc8ca80e5130d59a6023805b026a493c2258649218200c47679194accb261c8ca5655810e5942b1fc08701c221dcb2846498c924302a71cf0f1e22598a9e9c4c3098e1324926906b038e032a09ad0c10c9204d27a0c0e523290cae2a98555249a4f4c9224135865604d48f390c100523d04a71924908cb150429f924324961194b1254e380b603dca714f41826a479c860805b01ee046c40c887b1e8249243c792372c7b0c341bf4f4181ee430408d881b11be0cac0148f41248611942c58453248e53b6256841c9e83430407b811b1036237c72a432ba18203dc014963f06561e24924815d0236206c46f96131caa490a324c15923290cae860832b02ba056c924878f246d0cae802963d200a58fc07b90c10656016c01494ad088619242468f41089e59527a0d0c1200a58fc324848d065603dc02d94ad0886046c4088dad00524924b2a844300523c3c7888445248a53b4a7c919522421e3c7a0560d891a110c20796548c930cac07b811b102e200c7878f110152021c042915520d6041c087810d22421d2c3249515aa024922324c0f700b652b4221811b00525834a8a9247248a138c324843aac7f4304014963f24921504b30432b80860cac890563f826a479c8608f0f1e2258fca829120ac7f016c07b815129c71e3c91b830d0232138640c887b06fd0ad62a096570966490a155c2ab0d2a0ad209ac13523290cae0138029008e0114b329245241e050c22f864d087904d6014966121820cac890815909c2016c07b80210036004c013963f29c6491c234808102d204cc09a92490a825994a5680d7019241aab32c047008a4914b36920ea9c74304b1894e3249158c6072815901ee58c2b1fd0c102b203dc06994e3249258c62a0935aa9c70caca60d1211e1e3c44a8245878a82150c92486152495138619591210052110ca7192450b0e490c227844d2492491c0b4856f2c5a145421c432ba18203dc010832b248a161c9219631089a491c8ca963f09c2530483544e182a2113c924801301ee113492391952c7e4cacb35881f0042009c7878f112cd24014154966509b21384354829b04255996009932b08be00a4b325669810a59a2b1fc44d248e01640a880ed01e241ac80280852c7e59a602c8f5d102602a4206811aac630cac92290c102a2010c018805b2c6259a406987e91b5a1e3c7a09194acd30544021803100b6004c014932b2cd6208cb3493c4acd746540b78f4181ee04a4ac7812b0a920cf47a08ea4acd3465422f80e501ae491c83584e32ccb163c21c5631ac624922b1ec0dd232958c619592450b0e490c8608151008600c402d80271e6e0c04179942f102e4f149a0801301a6))) (q (ReplayFast.packedGroup 6 0x492409991211e1e3c4408e8549000201fc03d9505249e03fc860810b020e00a421c843d29c6588c91b94f90b0e3c6c3ae8253045e54a492191e7029a18cc186949f0bf6310461d85e32499085608e854904ce04cc89080ff218200c40839155000201fc02d80290552085419596570a7e491c246924b056a4014070964f100220143fa88c3008e14147759244855311243259244842b04cc890826701fe162a08ec2670266448407f90c1000203dc15492450c960854927825f04ca0dec8f3923724920c342328585023911960008215249e09649078045055249141bd92490c96099c099912101fe4304018810722aa01fc02d802929621194b2b87f1200a12347ae964e842b0aa4922864b04ce04cc89080ff218200c40839155000201fc02d80f700521fcc924887324860854129920f008a3c7ca5896570a7e1fc4246924b1eba599a10ac87324861fcc92482a9248a192c1338133224203fc8608031020e4554000807f00b600a48f382152962595c29f848d249612cc802964f100220543fa95ff008a48dc12b920e842b1fcc92482a9248a192c1338133224203fc10a90c090e704cc89087f3249203fc860854105524914325826704291fce32b82a9248a04cc89080ff2182000403f80291e1e3c44a71856f246e10e421e96230dda53e43288f1b0eba094c92191e70c660c3461b464b82664484000807f00524f4c923864b249e115c2289249248615bca81464b805204cc89093d3248e016413380ff2182041c8aa800100ee016c07b802104b2097c132920f23ce48dc186837b24920cac08e88171006210ca42820705025834b27844f200a490c25680ba86f704cca6042a982664484084810b1e1e3c44154844908964924a80924e8553011c000807700420aa483580c904ce04cc89080ff218200c402d8141232a0dec767919501ca491c099912101fe430430a92490656335a1bdc1332242041cb2042a982664484023826701fe4304018805b232a035c76742678266448407f90c11e1e3c440ae815b2492598c91b41339e1e3c44099815102aa055c86092370c924922099c00105524924099864b0f06493c91b812901ee574cb29864b00020aa492481330f061dd43b8802703f608ec13341338c9648dc00082a9249204a402d80f71e1e3c44099825904be1e2475291e726aa4304186837b29de21ca099c1330a92000403f8029249e50bc2c3825323ce3d040998549249e50bc000802900fe1fcc02c843d0c76016c33088a31066076c8ca47f38052000403f81330a9250bc92787f308aa1144923950324851fce000802900fe04cc2a4942f0b0e094c8f38033087a18ec927804300b61fcc47886611e8318cc7a0542fa48a04cc2ac924d000201fc154924900b600a421086132486465492380e52c35192e0998549000201fc154924900523c3c788825704ca1e1c3c6864909d2161c9228559249a183c0d945878872587421e44e9821e5312154c1330a92000403f80290aaa154c922924d087213a421e82a904ae0994b118650826b021409a42a9a46e04cc2a9924d0aaa4914014800100fe152421c84df248e114c02d80430552161c8aa8101218200c49e28823102e04a407b812b1d4a094c8f3830d285e3c6c92145878266154c9268555248a00a4000807f0a9210e426f924708a657cc83584c30552010c094805b01ee523440588210fea04ac01991e704ba094c752432b800201fc01485410a7e595ca619242826b03540544133a32a010c02d802902a604cc8aa8101218200c409a924701ca4f4c9e28823125904d60999155020243040a980f72b1e207c6d68813105e046c2c39243000201fc014841d095a075c802413382a603dcac78823114a04d4835832b248e04cc02c95ed09861394271953d249a4914921842b0c960024415924aabdb000403b95cd80420332a9ec4e52c764932325c00100fe00a4af6432b81ee03942d0429b806a11349e2413581ae04ce07b85a0800303dc09980ff224246540009247026a41ac06b829b24920cac92285a10ab2184c926432ba32a04cc000924705364924195813520d603fc89080f70036004c014864b0a92587c21c464b81ae168214dc32b232a04d4835813301fe448408091550536192c9224eeb898610e2325c0d702a603dc01481d90b4220bc2a493f10872130ca46429ba32a04d483580d70002491c09980ff2242054c021805b01ee58042248823278a57bc0179243200a03c414d432ba32a04d483580d70002491c09980ff2242054c021805b01ee116c2338461248a492492196012bde208a09ac001248e04cc076829b24861fa4924844f06564014775881f112e54f492283f90c9611a40d4924f249614f409a553d88b6192a775c1330002491c07687e9249203fc890919502a603dc014812d2c0215242a99245249a116caf9432b826603fc890919502a6037419581d88fd3006c009816d08ce0202195c29b248600d409980ff224246540a9804300b620cc41a87f52bde110c924816d2c590a6e000924702661184090962c8003465409980ff2242016c07b802901ca4f4cae690052a7a00d4921800101d20a6c92485a10a920caa14dc01b002605b4b244001aa7a00043f4924f005204cc9e9919501ca03fc89081530202455407b802720d63bac92295150992202c4468821085a) (q (ReplayFast.packedGroup 6 0x23e2b76c76d15495bae026804f0ca92136111884d10455a6629596989247088449145059ec21412b74c3cf2c455b9e0f68234adcb0f2cb1156e38e824fde9fb81d89bcf054c6f354ed810e0374a76565f81f60462a3ed47d025523be07d81592cbd22e601880350a8d17a62f488ef11715b8679693a4ad5b1894b5647e7909e1f9ab6fc4830bda16ea4f8c029005627c2b6ec4fd0c955b6e98e8638adb3151ca368113014606bab6bc4130eaa188c23985c30d6214ec45788f923ae1bcc24f54498eba5122b6ad3db127553ae2a091cea76f0f4c05c94eb276d1c563728714aa47548ca3656d38a8a1cae465872aada317c40e756cf830617c42dc56cd8c4a1b6c47c56cb8a5e1d2aa9cc5eb2a7151b62e1946cad9317dc0a281d085f30be401656c78d120e82b62c42109715b0e80b849520295b062f895492cc60642b5fc5f12d7b060caa456bba7c65a42b59d6b32d215ab63b49408aa9f176405c96ad2a9d59b62ec966c908b21143f355c98a561b5c13987a30d625a44ae487210e4e5acab5cc6eb0eee1942b5bc26911f15ad60808126ad671e8c47288eb28124f7c34383a2ad63118c20e56918b865a42b57c15d2cb15ab61e9812527d95a6623a85a8ab93170c2399698aa9f1b2c34e94d52a9e57241079316927324e40cc56ab807600dc15556a9833204040db45198a321082b53c6b10d5a34cab52c02903315a8e2748198ad434a1424b901aad1b170cb46569f80f601d416c569d88e2128ab4dc0ef01755a669bc9690ad2f1afc47c569584c20b629f6c5d9017206da25ac3c927d912a625484b50d5152c6312876b044252c2b46c75508265a34b48c52b2d215a4e29d88af20b95a4623985a8ad1f224c47a568daa4e18e2b45c46308415a2645784a2ad0f1dc43285685836e03bc73b568382da049ab40c257046959fe9bc85a8acfb19646d2567b82d20522b3cc26305c559de29585a89b27012c02481d49b0b03cc1714d57880e14e24a2cd931b0a17846ab4939804a14e20cbc1970be2251449c83b8aceb49b4865854124b159ce17a83e5077159c63628716aa231cb4a88566f81fe0522b36c0b9036959ae2f896698ba2598caad96678b7216ec29b9665891200b2b31c535090e16dab30c02b080a54f2b2bc3f507de594e0c0964985de4dfa98bc51d262d590609181b2ac771ba42f684f2ac671b1413c82acac6309cc36e95a38f46568ab17c26b1c9158a63b787cca67709e4362933aac4f117c21c56258a1a11e49f456238ba24e52a99c52f2a65526e365954f29360ac29b3c4730b8e4d9a394c79f0dc209cc1f088f91106239c1d187290b514fee29093faa8471dac11094232c43196443e551785d20ef4a8b561b8c4a589ab0bc1592c2d541e3389506aa5f118c21254398f5650e23ccc4070f313bc63128ef08d471a8ca97413381c204ca18dc16b06354d6e0ac935aa9eb056ca7a53b98e7a4ee2a63c467298d3ae63d58eb89d87013c7614e0788e6381a924c44924911fce3a887f2ac2b1eacb1745a181fa168290dc52b24354e763aa939c9c6b1a3c71a535d80624d72a9ec6eb2a7957fe0ad95feaa2b036ca8a560d81b65852b05c4512c1558060ab9600ac0b036cb0255d1847e5742af9c1532b3555d63629574abdb056408d54a581aa5292a78c24529e153f612494fca70b17ec9c247f98c4e1fe20f5c62903d50fee31383fa8ff7189c3fd483b8c4e20eaa60c0ef29814c4e27293128c9b117c326492f87aa24baae9c25d2c410d760b2835cab5b118cb125485847e5212abdc68f2af553960b594e4a99b0e14a66493b8db624eaa59c45b2965030e06a80c2a907096ca41548f81b6523a9ffc0e727fd522e0b3948a973f1abc5cf46458ec61912496c151125924ae3b1892a883f1de420f491988022462480c2611201245e3bd8916813303ac04c557d81d256b2735c4632af91a4622d8e6a80bb1a4402e4f7f83da3dfa7b9c4591ee53d1601d8f44aa7b1ddcaa8552f89d2027c0cc53e587ce54ba775c2f31dd54e469c893e5030a0eda78fc15d1e3d54a61eb87bcaa071dbc7c953e3a7c60e82a71d2e10f8953163bf8654a987066c07a53f584c24fd2a60c25b053e0b8aa5fc25b042152c677b886d069952be22d84df087d4c4e0e39312a93f010c0ab87f4a85f01fc03c82d8a80f091431981e504093ba607580cd01323ba29f7c6070af11936326843a838303b427281c126854f4e34984f2a61f16342bc47158d8a1c52926c53d1ca949262a78588a48703ac9cc520f803e10828aac68d0d3a0ab2802c0ed01993d06131930e813b027c04e86a89e3712ac0db4f1181e6098c38782dc9dd70bc40164c3b8d7611cc2e3849e986f1eac9f74b458d121a0c45b93db09a61be4321492f8bba129a439d37f266e20560c4818527191fce2e494068c9711c424f458b8eb64c1a2c3c7330e761e522c2c5790ee624bc2bb44b38c5a18ac3a287390aee119622d843a87ff2d5c5a285e116bd0b1636b82c486f70f94a0e432b8eb61eea15ac73b0e661e42154c4290cb2234a133c0f9295d08560a894be826758642639632823b059c1ad814680b710741fe83ff09d9000610a9249026644847878f112a0a493c0009245089604cc890810701fe43048ca8001248a011c10a924904ce00c402d8ecf01ca491c30a81b282171bb4aa84001842a) (ReplayFast.packedGroup 6 0x4e42a94c2731801548638586a8a723553c9c854e38e661cb42f795292a4124a62f194e31251600e1f485fd0f9d60062fe97ec97e71b5436b8bf2afff3cd437f8fa2affb1b9cbfdc76f2a410a1614284a2aaf355e433157f99236549ca2157f789da5fd622e843c9e9f1b147a757f3813a5a8abf8c51b09715936234964cafdf182c8a957ed87d612c2bf5c5fd2a055fa61f19734afcf1b043ad92ac83ef07dc17f54cf8ef2163485d94cea9b709540f9936491ab08fc46a48219042212ca6d57e5810a02fabf1c14d028e1dcca7c57e18d825f7e3ad87b6afbb0bf41dc57dba3ae104ca9157d98a361882bd9c5830a825eca82fd05f10f94b8e1108d06926b24d42ea92e2afaf1f944168178aee70634b6f571ba8420f0c10097731279518ea31971b26fd5f5629685e1251d5f4e43b95c6afa3178438d57bb8d865eeabe7c0f929595f3623988f8af972e741008c26af6f0efc613515585aa455220bc451082d58ee289963aad9f1744b67578b8eca5e2aa21c7552885191e3b18646ae3b1a84b8e51d78eaa475ab53c6af2d4d18de35c8636aba707c4ae949358baa0f440c683b70e6a5edc49a44f586ea13d23f9c4130fe55f26b9980eb03a955d62f785cf2f921edcaba872d0d365482be4c5ef0d1a1a4ca90873b0b6d5f1e2f0921aaf8b507c44757c38bfa3e4a695c5c50b9234aabe0c3dd15bd54a62e8869b0b6d16e62ed81830be216e2342c3ef03a119e636495288cef14ac2e286850f6a19dc33c940911ca4baab91c7772e455efe2e28cf8af7b146c25e84b929aa11ecb098736af77146c38b57b987da1f3a363ccf90b8a170c68686c719895ed603e97b48ebf0f543af4d7b8a5614a46bd419588e20652bdbc6930f7d5ed603a8524af67127cbd8c4f90c3d27be17589ee87330e64a9557af8306073abd6c5f52a5951ee07c947aaf5705ccb3654cf8c3e1de42bc845b299d16ae97b93970b55516637484f097431ac45d053af8dd24eba422c033108a081a2d5d4590b555ea635a8638ade71aecb7957a78c461adcbd157a58d3612fabd1c7a30dc209cc47c57a18f4609bc35988f8af3f144cbcec5fb0c395e6e0e181b2a6a34d443e25735a65e1794b9a4485a9265a6c24284f2af334e5c2d357978be6185a3afc75f26895e56bca8c24929f4f7c4a788850fda14b42f187c50d0216aabcac3d317355e262e89788af271b0454257918f6e1b0467e578f8bce3392287c6e90a1d5e3624b94eca65f1b7c2f287c48b7316e42dd8733265d5e2e36f85e70f895e262f6861c97e31b845f857878d261a6c38947ef8fde0a42bc2c0f30c392fc636f8bf0af070404b4157818a361c62bbfc625299221f23bed3db10f910ce334877d0dca10cc327577d8bb2146c30e56d38c46104cb69414182fa05040e8577b816611fc25e577982ca052abbbc27307355dd698485acaaeb55d43db577180365dc20eec6270c52077475d53d98d8a1c4a1cdc39b27b21ed2bb9c86906255dc60338126aedf09849a3576d809601240e6576b807a00dc25f576982ea05dc0ee5767851a51b2abac7330b6d455612e91552ae95d964a487c483bb1f940ee4685927a24dca0493b50d09077641a81db83b601540ee450f8a1e4efaa25d2f70fd6512c1cd576382ce052aac3d58707455a5e2389696aec3096411c575f8d722242baecf4506dd5d6e35682cb0c6e5d664c98e48ae1f1dfcb87575785d20c52acac2e904de08041d0959506295cf61e8973c894f0f542535755a81223942d15753ae9a23d2ba8d30911e95d3e3af83d50f714c7620991d7263a1fcaba6c6e308e24e92b77c4752ddd5d2e34e82b0890f1d2417c84870b7d5d26abe81d2accb598cb3285b6ae8f062c24485beae8b1b1415846478db2191aba1d55304695d067bd81aeac6306cc0db809103313dbe312963085f30bdc17c45ff830617fa300c4830c0216ea2ffc5ff1edd4b962dc85bb0e764b929cfc6250db64e7a18ec31d0e955cfe2db81a50b7d5cf62ea87bb0e661cd40c685d5076e1a9c2de56b7807600e419c566f82ca59ba085c4370efa042a9d1c6250dba08849d1505d915e14ec31186b72d6e4172230d51d084a1184388573b8bca4a42b9cc3d127751a1e3d192f70d0d5cde3bf8506ae6b4b84947573383aa074404b80cc86f706041bd5731810a035405554cf8af615e4298843a925f01e4a6746c78d8e24bab97c7310f714b8e0c692e2ae5b1dec1f5872e8d0f1a1c77b572b8c065af29c8c3d305de09e4439891d041a4e42b94c461084951f607c815128f95c9e094855cae4b0bb4092838306695c8e375864e832b065432556b38a565aca9cec52b27395c86032802cae3f189436d847511f15c7639c82f507ca59cc0c98dc1031e4e32b8dc18107e95c660c0941cae2f038c1278ece9a5f17242e28d2eae2b12f428cc519097d5c4e34f874aaddb0bac3a896ec832f0f940cb57118ee61d741778eb926e55b062e696c0ae1f1bb4327570d9dd61d2ab85c7510f3a5c2629496ac8d0f1a1c393839aaddb14a4b7657078fbe1ff2b82c55128115c0e2f0859c882f18cc20b5701806e00e40d845a58b8a1692b7fc4551d9d5bf62cb858d029559de2e29676a6e70bbc9b956fb88264a92b7cc4130c95567eacf8f70adef1dc432756f581720b6ab6cc4132db15bce23888f8ade3212c11356ef8dc6))))) (q (q (q (ReplayFast.packedGroup 6 0x627e124824d1d916276ba88634b137626c2e687390e6262743c945918b2212ec98e589d8076578c39c86970d1e18bc39886710ce6615cabf87170102382ca50589bb1361ce43988794b137173401d95e30e62374c4ac42d3849a038c16958938e721cc432b98930f256266350868f055a309c470c8e117395006317803b04b6500410958978c5618b42b7843cb12b3b1c3198ef2b0c7578c39c874705aa0a84795986306d5624e32b85cd0d2e1a3cc49871291c30f0c47058938b9a1a3c51c80630b9a195cc48c6970d1e1c4468d80f31be15286315862f2aca5282c47c1c507e55646ac88e94b0c71ce435087470d1e0abcc4682d506de0fccc31813f038a3ab2c46c6a10d1e0abc16a8f2aacfb59f46d0572f8d1e5cbac41c03304923b3a393c69f0d1e1c9a812c25f204a130623584c0ab2f18bc3169882aaf7071cafe52ad8d1e1cc495645cd8b9a0e142e68d0b2b2e57a41c38d67147228d434f868f311a398c2c18d630b1a55ec735931d2a9a55b2c46cd0b0b9a565caf48d0d1a02309c3ab86ad1ace1a7c315938308d2623464f83bf27d23314c068ce2b11b17346859597311728e451a86970d3e1d1c3478872b1130ba41df8312ab2f309cab48d671a0218ac5ce82011dc64e0c132988708d20b8cacb8eda9da73b4c61357ff9c4a150478b4ed384023b8a2e6cd0b067a61dcc3e862b0e721cc43ca85830d2e1a7c347862d0b1a596c2e697df260e183c30a85cf09da33e46808ce319de331466a85e127391736315862d0e721cc43ca858d2cb6584c2c186570d2e1a7cbff8ed33112183c2768d0719de4c7466a85cd085233e42f08f94b113160c34f868f096e4c766808d0d19c633bc662874f26393b4e31587390e621e54235867504be18b4b0995bd047a1a7c3a286150c2616dc6808a371a1a338c67c85c51e8e3af47c080e302be3b4abffc62d2c261a7c3a297ff0c2a184c79797bf8b6e3434bdf8ce2afff3c5c34f868f1e465ffc25b8f2f092a3312bffcf230c5618b42c6965b1e3a1a5c34f860f2ffe13b42638cd4b10f18acc42c07900ee19d222fc62b0c5a117ac3ec62b30ee1ce4398987cb107556c7984d678c56340432c8d069abf2f941658b9c9a8b357c6a285e11acd618e39c87470c5618bc11a836b30c60fcac40c62f053a61fe12d8212afa73aac6e48e8501ba0564be9587d8f2a11ac8ec55e7820e579ac3dc7390c561cc412c9392b0f311ac33a5393a72619d2c3bc7390e621e4abadc26b2eb551ae2c6946aad6f1a5434e8712a87b1d74b5b943cb0eb09fc0c99672a7fb60d467f53d388e611d465a536d88ce4ff2541cbdb05962e4a326c0c503a9181e34693d28aff15fc1f2936d04ae181c17a8a830c9961ce0c096728c9b05143c085f7261e163449987330a621e4499593850c99181e0c08606b0e31f54513460787ca051403680110c0e03340e6586f864a0e3a9e7c6710ce6020223cc6e9009e012423c93ce8eef1bac3bb96ea89b71ba434984db0e21599e22e846709d90646b3181912ccd60a633396f6ac6f1af4c145025807658da534cfff204a405c1ac825726c918062e8860094cf29a4533802cb0db1744b6f534d940e282c04044d988b64d3429284d90d51181e30381d0b0d70d14113542781fe509ab07c04f2c1d5dae35386952ed561a6493937cac07059cb0156ad8a5a5ab2c33c62325dd6196317823b1e050b0e36e82c2929f1d944a756cbad96252ab76c3df2dd9618e1b581bb06dd1f3e2fa87ce8b570eecb3643a38bc614b44a785ab0746251c34187c4b0c360dc4a5570d88b610f29bec76926f912263ae87a90d3e1224b8657138f525c4c2df585f8ec61f129f3c52b27cd1c9e05984be8e3b1c9438e87210e4e2a92c2ec93f30b714ec31b575f8d6e1d3c2e387b4ac4f188c3d1826f2ebd260632a86510806589a161c3dd13de08844c082c2b0b31d747bf936504ae0ccac2bc25f0425615617d827d07714df636d937cad9714eca215541812200b29c0c7a92d95191e9ed8646a5db1b6c2148625111e4bb49c088b32a8224eac29c75d007600e419b585183024dca982c75d2a1a048ca4c930491ab011446a53bf8dce4efac27cca52faa329ac26c77d11cd612e1e08b9c88bf117c21d58358c4660d22e9c4b7035a12ea23ec47d0ba5612635384b68b1f17dc399872d0b1e04ec2bd584788fa1b0c28d85d2a3d317448f4584581d64e6ac21c125036d61061f083e3189160fe5a485e3168d60f6213983b8dd213b2c1cc29301be0a3ac1bc53b23ad60d635c907eb0674e3c3e2563b890658eac18c1a3096d60beba688aab05b09a41d8505d88e61b7cb9d905d11cd60ae289861e850b1a24142582984d64bb2c13c413303e5ecc2a2419588260652b77c2732ddd60962ce85c526954d2628d9348b0471d9c3e2582188e654aac0fc52b0826170c2a3485d90ba47e22e9c5d3096d607623985c30a561adc209879f0c465fe448d939d11ce239429d88af11f2231c8eb84a3093e1b642a3824b08aa03840ae9578aa47104ca919442a6ef1e7c175891326ed606e2e8861cb0331d9cb9a58178cb24b12c0ac92f302703cc29258118ba24beac07d69111ce14ec4579804b01b17248eb84cf0f69602e30590bab0135b5447356d98a565b62c03c4352aa1601620991d70df230eaaa7c5fb0a1a176430e53918d96) (ReplayFast.packedGroup 6 0xeec3dc80c70d3e18ac317862d046e0e3c1a3806502462a5c057845f01da3ab40b9819f2ab612fc6808d0b19c6343467c980f1989117e1dd803900ca1a3c3508a97015e0acc22f8ead0b9b0b6ca61445f8776031c31580eb08be16469718be4868f031c39c834729ba28e49a34347843e031c39883bb1cc6160c0b5838f0d1e1ee434f862b1a0228e46838d0b1a1a4d1c32c98630b21087e063862b04ca1e3c1a3956f2abe4e0cc4393cb088611a41c785cd043e0c9c4ae83010d421a3cc2982b305c623547948ec91f35235631580c70c5e08dc350868f05660b8c22f88d51db63c8c1438b9c91ab56f446a8ec98dfe342a46acec91b7e3a74070828d02c223524aec2650f1e0d1cab798872abe4f2c315938308d2031c1c785cd043e0c9c67187310d1e1ee432b86a11eae3d6c7a8853d1ebe17640d4980d05661bfc1718f0e843f173413280c7068e557c1c783010c564e0c23484432ade621c9e5878f0c5e08dc3a393230426338c140862f293e36a4a41869f0d1e12ecad980c70c5631846808d07146e342c66284131ef23df47798e2f1b92140c10f895ca93f342c37f949e92bb0574adb45cd84ca031c1a3955f071e0c04315938308d2110cab7988727961e3c31782370cae1a7c34783bb064a0c8c4ae82e312020a04af484bb19c66034b5395a92ffe173469f580d9b3e369c69e971d8eaa5c72ad4d6a72ffe368469f84131efa56a47bc57ff8ea23404c068cc4ab5356cc6d08d3f0a06104c7798e2f02ba23524aec3472ade621c132955f2796031c1c783250c564e0c234878f12ba527c37f8da919c5527e7cd8f792b5238da6d4d7ff1e5125761a38d0a92a73894ad38e7e8a9b1a843a398a288bf1a3c35082ad1dce3be47638eed0dfe0a1c5da43478f1e18ac063862f04ca08dc32b86f108be541cc3780c70e721a5c34f87450c56012c024804f12ba279455a8ac109e215f45378a99085236a47c48ef51c023e347308453043e036c2a6949f068e254c3a787d6b0df117ca8386710f1e18ac063862f04ca08dc34b97511dfa623c0b59347280261bcabf80ef1d8e3bb4c468dbab11f18b471096132b523bcaba8cbe5018e5d42aa2c6a10e8e55141f756ad83860edaaaecd71044231ca971d2e318c1117e338878f0c56031c3178265046e1a5c347862d0e2e5eec5428523083a117caae93472d5a2f94ba8d75104423182ba8c62b1a0d5ab677e8ef31c4256a62a08ce2aabb031c315804b13ca2b044e1958b04422a6477e8e4d0aaa3bd2a83c62b08d256a208ec1672c5a0472769cc9f07ba31826e3c8570525265631b97512a2d238634787310f7206b43db48738c5e61fa2e6cedb1b72125c76a41439b9212647bc40c7a55a21cc1dd8d0d1a021ad451a8a39018e050cc4985cd0d2e1a3c1c28389279e309c6e382c905ae2e745f282010c6e09ac4ca4873946a343451c8d01018e050c2e695e5070a0e249e78c2710e60b5c47048738286031c51a8a390b9a0e24a8393ce818f34340638143312634045ce88732ad23b4a439c3850285031e34b869f0e8e1a3c51c8a3510e6050c1c28c9f1472050cc4985cd0d421a3cab497b71ece031c74981a12d59031ec498c9f2f6e3b14c49988f1c8603ec0b98f67028655a4680874f0d6a28d451c8281067a056459480c71ce62afc133812b2e7e603440f8ddd1eba511a063ca350c56341c51c98930d3e1a84317862d028a04fc677802d0162028406384412aba3352c47c1433126623c19295691dc634046138201173a050cc4783252ad21734350868f1472069cb56d6ad055d623ec4986a10e8e3d9cc48988f03360edcc4dcd0d31335edc64f588fb126050cab48ee31ece1a84347988eb123624c7b381430d421a3c1938d0d1dc6618cc47cddd056662361468b9cb0c728e401c86a10e8e18bc3169561076e327c1e08b9d024602c4016585383521882b9fc0ef05425a52b90cdc31ea2125c7ab571d8d6a6032b56c68f00c66242ab8c78f0c41541e34b868f1b8d23ce479893aa90f0e24a834ac99b6a3a741448e94952f18bc316806d2e4127d67208f49061a3b82363c2bb1d2d050ec4d89f5152e578c3a38731146a050c19b83d30356069c5ce8ce32b2e1b1cc504aa784b208d20a1ca35313627d454b95e302862a9c55fc7450d421d1c347862f0c5a0abc0d380b10342521a0a1cc271a1a1e74680874f146a18ac683989b13ea2a5c1dd95e30d421a3c317862d157e0abc05c83cf035a02c46628c9f2b2e00b41748cf902865d7c67796ad12792afe51a989b13ea2a5c553c3d92e3a2ca254bc7470e620ccc68098991a1927d6c4d95e30d421d1c3478731294227d41998d011a1a28d461395c101fe4e3454b8ecd04022e7405882b2952f309c51a86970d3e1d1c34797b70786327c4398b9c93eb55c41e787470e721734ab8989b054262341b583db29421a7c3a2862b30c60fccc298ac913ae2afc4df89f51d5205143ce875328ae0ba4b9f8a9711025ab45535571a942626caf187390e8e1cc4ab883d930a60cdc0ce8123034e3ab4c22988f06d5629612a8f2aaae3629ca50989b2bc6624c39c869f0d1e1cc41e598a52ae20b64a4080ef1d5a050c3ca85831cd6553498e557184c63decab88c26b14f01c403682d8b14b578c39c8747075220541b5806d2735628e40a83b6b1433cbc76f82891bb1)) (q (ReplayFast.packedGroup 6 0x20240b384eb1ed211041118f17018604746e485731bfa07140648021028d047640484eb1ed211041118f17023a110c03980c304c2059c067804b1de60114424811300621d1c31794831daa4c8c0f2823f120208949e78f870c823ddc22e845b1efa3de40ae82270fe115ce404844101aa5f9208ec0c304c2059c025811d0102071401b8eab1bfa3724b3c97e4818718ac316807901d603cc0778dfd1ef2372406184c309922a62111c22301c63aaa111cef304821104022885f006215cc11187f08ae718ac22196470ae63e1a220c4eb1ed2059c0678ef3008a00c42208f1704820aec6fe81c5028e008406480d301da3aac7bc81590fe215ae22995bf0f1e3df2220c4eb1ed2033c130833b060215ac22087390d2e1f2a2b5c3f503763aac742967911dd13ae0b380cf1de60f6c275955d057237f478b80eb0ad6031c13083db2d2a0e3c25a98408ad71ce434b87cc89d73bcc42f84eb1e2e09042b58f791213039c37f82d08ad73bcc2758f1704821a5c1ed80cf10be1ce431587cd018e1f0c7c293130ad637f47c380d908d215cead282d08ad72124404862d29664c4c7bb8dfd29e20364003957289d70f6c39c869709d61f3406344eb8f863e14220c0cf1de60114484803108823de411384eb1efa057422997bf0fe113ae7bc85670f1e3ddc7c395bf0c82091437c86628883059c13087392a0e53740798e632c5a15ac0a5422781ca3aaa067cef30e721a5cc06835b1ed25644067822382b23aaa067c35b1ed20cf442480310c5e618cbdf82231f0e591cbe580cf03ca3b5401d956904ba084c19184b51ea2089c6fe80d901aa61ba113c04b0c5618b4af38e85072a32643208f7709d615cc22040cfa9fe089c6fe8641038e033c2758f768447618c1ad8f6902ce0cf4022884904ca579476a81e529fe088c6fe82b9038e032478b8011011e0ca46e484432e9e1fc2c37cdc929063c5abdfc0572f7d618e0b3804b0c5601e4c31823f0482091476a8f171f0e50049c1586381a60d6c7b4833d008a21243f896471f0e57943c78ed51efa079422994ff1ef203b46fe580d867a207caea8e5cafff1524315862d0aa615647be97f51eed5f2e02282450fe15f1e02280431de60d7c72e57bf90625d460f08eaaab772a5cadd844b01e6583c7bb574f81c203547bc8dfd00923d02b3cc0d701ba37f46e481c5011e034c064564788862a5c225960db12e3ddaaf5c7470e62620419a95c2abd3056408c55bd90e60a0405355b7810a18ac316960d2c8e3de426184d108ca3ddaad9cec31eed56a60258eaca90b0a34a42417f82fe4e32ac8cf850fa656063e180c6aabb18ac31782c12ab955ce315862f2c22557611d8ef29be7035c0718df283271ce4398987b0f25063e72980ff1c49031e5f280c703260f6c350874707ba2ca464f8a39146a063c1dc40c7818e31820c9c0c703263182aadc69f0d1e174aa61c62b0c5e095411b421f843e3a7aa4fc0390c5e18b404b810100594fde17593cb84de0e6a483d309120d4c760e28110a5c7621cb3c4faf8c5618bc7afc259046d3c1e9fb80be9dcf09643c948f781ae4fdcaf5419383262f922c8ce4d1ce61904730421faae63a5a0c9c0c70c5618bc11d819307de16447774193818e1a843a3821f03260edcc40862b0c5e08ec68092e31d8e0f2c9bf97ca843f18ac31780c7047628e451a92e3031e0fd47774193aea228d451c862b0c5e031c11d8ee703261ce434b87470d1e18b43988d01043e00b4c458b9d15821c4c38b879508d6615c3398ec704020a246138dbb066e03c40b68328843f031c3158d071a0218bc11d8ee703261ce434b87470d1e1cc43c987950cae21f448188f731162e7456098570c6e1c5c3398ec7184e0a2419b8dbb01e21fa20c9c21f03261ce43988e6b0f213b262fb94269d8b01f403f838e9583357c6854ab39d5e3a5c3208ec4952f114422b8f7c93cb18ac31795568327064c10f80c70d2e1a3c3898261152e5d3c10f87390e6227943c84a9988763dda4f2c62b018e18bc10f868f03261a5c3898261046e2a64c40871101e61ce4a6e89e502de58b41948ab300c64e34c4a960f158219046c2cf770c663b626b3cdc91baa15046d74a999532087c7314a998326087c06387390d2e1a7c3a2868f0c5e18b4398858302de1c4438987b90e6e0e4ca6e85230c26185413085b72c5a0ca455980630b1a00b45668a891532295c5378aa90ea2104cbe349e5843e064c06386970d1e1c4c1308a972e9e087c31580c70c5e1a3c0c986970e26098411b8f070e721c44a6e80f31f0e27949a38e431ace3ebc2a0955d17f1359e10f868f0d2e1c4c06387390e225374079806327e927964f28ac10442270a54bc7390e6237fa0c9c62f0326097410995e92ad20c9c10f8a971f0e390c6718e630a82150c2c68fb70bb24c7254bcd671a1525761308d8491ab560470d419392ba064c10f869f0d1e18ac6808d071a1619647c38f671202235467184bb082633124aec21f0c5634046838d0b0cb255b446ace630c56341c6858d010cb21a7c3a2868f0e62185430987b72f7e3eda1a3d5911d89064e10f80c70e721a843a3868f0e620eec3dc8347067237fc034807104c20ab42a6845e831f063c0c9938c868f1a3c1dd86a1068e0984156806900721cc43dc854d0716117e6a48d0c868f05ac01c87310d1e) (q (ReplayFast.packedGroup 6 0x397407c80430ad63de40618f3d02b6044c018862f01c2002c08c8301061a3b54af59585042e3c5c7c395bf05021bf4904400b81f2010c7bc80c31e7a056c018862b0c5a204440b8dad278a110cadf84471eee10f42a4812f067a0d147d78ef2800715ac7bc80c31e7a056c018804b0ae6206440b8227000637f402087f11eba20fc0dc8ed5061a57fc08c8e8501ee002c10183351b9204d41468143103e3d4219ac62f0c5a00dcaa041b98ad63de411380310ae6030c79e815b000637f402087f11eba206440b804b02261d1c317862d0e6200ec0dc8301066a046407b80fb005a3a140488dc9109204d20dcc0c3022657ac78b80411e7a056c018862f26c2561410b8ef31f0e0a0443240038ad63de41138819102e15cc02580c31e7a056c018862f03723c5c0018ed50076579c74280fb02320c0418593612b0a085c7a88ef31f0e0a0415297cb1b923d7448440039032205c0dc8f170ad63de411385730096030c79e815b00620c34aff81191d0a000c00595e70fe200dc41f8dc90512080a0dcc0c31e7a044caf58ed52bfe3a140dc9242903315ac27580310ad63de42b980c31e7a056c9e280451de6000c0618f3d02b620649b08ed505a25d4240cc1130e8e18ac3988301066e53d419e931a8ae7110c22984472c1a3df22b5ceab0ad63a1407d80c31e7a15cc18081130e8e1cc419b815b0232204c41895eb1e963c5a2b9c0c30ad63a1407d8f3d02b6218c08c881910f615cc1bf4909810e037c05348638ad63a140618f3d0ae6056c08980310e721d143a3873f0c5618bc3168731061a0c2c76a8f51007657ac79b95851b9e085c9b082a51e2e01fc7c382811de6372406f80452b8a20043fa94d12c8e3ddcac98ebe8ad73aac0618f3d02b6044c2b580e301ba035c78b8dc91bfa57ac01b81a100920704af395c11f0a3974bff947a8ae718ac11e8251049a3e1c78b870f08d219d22b5c0c31e7a056c0f080c31e7a056c0898833106a4f0443182d11daa57ac78b824d0ad60c041bf456b81863cf408995eb1e2e09340ad80310c5618bc3169585042e4d8479b8f8705023bcc03f94d1059a3ddc15d843b09c637f2168c8332782056c124963c8447184c2db40cf898610aa061c0c31eba033c1688f171d56038c2b98223121215aa2b9c0f101da37246fe8573010a029a484ceab05a24ab40ac8223019e030c40986a10d1e18443098f811efa14fc08d811f140e338450580f706021ecc40a938d2ad23d4404888bd855e0f622b5ceab1e2e4ab439c86970d1e3e143e580c70f863da42b58dc9034606847c0861b1ea21e3c3d98f870e261bec684456b81c615cc05380852c1237f2168c2230186204c31782d11b9200dc048948303423b547a8830f1d56056408c80f701f24e340258e5c85a322f40618f5d0ad637f404280a705020b44067456b917a15ac11180c31026012404b8eab02b252ec08c828101ee629c9c6456b8ad622f606e8eaa8ad7033c079822301863d7439c86970ad6029c0428dfd03823e143e580c70f8658247b4456b860255a476a80cf2a0e3e1c125856b00620a04100895d0de222f40a7816f152e522245ec3012ad23b5406782610502541c4ae86f104023e1c125856b00621a3c7558159291256ec956806284473aac74282231b92033c0618f5d2b8e0a042b98f1705a30984a9842239d0a03ec2b580cf0186204c755815902320c04ab48ed504460b44123824b1e2e541c7c34223819e18ac316844300b222f43c78f872c8e112c1118f77104610ec40684c309c652346fe48bd81e200dc7be8a97023a11247c381671eee0994995456b808a5f1c4f28ef285a33a1407d80c310263aac0ac8119060255a476a830f1ea20b44b9f8f1685a300c475581592be1033e08980310e8a1d1c317862d1ef2033c2208ef3008a13ac2b58f1704823aac0ac89091ed20b4415d8dfd009222f477d803701d2023c016931d01913bee45e84411de615ac78b8241008a033c0188dc90ae65f4a45ec56b1e2e11047798031008a13ac1208eab02b23de406789091ed20b4415d8dfd0dfe1fd445e81bf1df64d5a168cf790dfe033c3fa886105a1242612080450fea218415c89088ae718bc140828929323b522b5ceab0ad637f42b98dc9010a030c2208ef309d601140678f5d00620564ade8ed5047e3b3a2b9c26101de15cc15082d88ae718bca418ed508823bcc061883f10263d4418795d10502511c0488572a88f1a7c347969b096e068c2b9ce851d5603ecaf4456b818613ac40980490ae63b5475581590ad600dc047938d01ee20247a8885f861e0462404c69f0d1e0a840d684b7292515ae01884411de6030c41f84eb0ae63b5411f80cf008a3aac7ae8dc90ad63d4440482812fa6511c424c143103f06947c0480981d65a522b9c04904c2030c7ae862f007655a4109948306020a046e494bb2b8a054474295e71cb915ae14695d08187030c220c2571e55030e40f80311de601140618e5d02a25efc11187f1088213ae1138f788883030c72e80f90882207c233845b09d63df2220c0c31cba207c07c87390e8e1cfc315873108823df4ac58ec309d758047bb44418186397440f892d2ffe184c7c242239cba18ac3168443019e04743c78f8708963ddc21e85491259047622187390e8e1cfc31587311efa1124ac595b2819f15ac7bc40c3819e) (ReplayFast.packedGroup 6 0x116c2c884df02fa063c411845b312e398a0bec0370e721d146f1857b27ea52846fa94c31bde0d1458381cf02fa0cd208ec11d0837138c2c8411d8d1e063c27281a10e62068c3df8003009255843a2869f038216dc08e8173006e023c9c680f7314a208c317948301ae015439c862b0b021f0c26187e10fd2106c70a8e411c3e388471986330c8215646be47e9909239b220dc05500b2000c2a1811b1022205c44f88990fd235846b585c708351fa600184091b0a582cc4a47e19ce63b8c7498e431ece3e642ac830f28f51f0e0c78049006e023c9c6817d1fe5139604780d309ca03322c8c62b0c5a1192272c7e9009200dc047938d01ee063c411862f2906034c39c8697098613942718a970b2239cc2cd87d32b023dd22c8c62f031e520c04787e90986139427180d30b22629400187390d2e1a843a3862b1cf639e47228e872c1607942cd8641114e1f4c1dc8e831932213c06383e129e11646317818f2906208c0478049006e4e3407b87e9098613942718a970e8e1cc439c87452e26629406985910b361f0c064459b838a03222c8c0030e8a1d1c31581111c9616440d486330b3636323e1c62f031e520c411808f009200dc9c680f70fd2130c27284e3152e1d1c39887390e8a5c4c34b86a10fa607441dc80c7027e1f843e18f6a8fc3012401b808f271a03dc0c798a50c5e520c02887e10f863bba3f0c00307f218ac320960b193222843f08ed107c20f7c5e547e1800600d431581e50c661f840bb8d8c952f1d1c39887390e8a5c4c0c798a500a2000c01a86a10c563c0c7708e911cde3e547dc81e507f218cc320960b16c2363445081c50fc20ee40bb8caa904711a454b47e9831e023c0248037271a03dcc52805500b2034c00180cd0986139427187e91e063bd41fc8559104604b23f4c7450e8e04a408880f7031e015406984a72b1e04ac0a183450fd209847a485591e7d10560048414909b213409548498252015402c800309861394271854f1f2204b41fc882390462294215418f81c639846f980e51e46034c0c78049006e023c9c680f710923cd427280cc9093076c4178dad2b1e15242ac812f1e39063e0248037011e4e340c78e53023a39fc79e94b51026212279ec049006e023c9c6818f0226000c20485431b5218547974e939d26384c0e08fb89e2f111c9e24efba6025752779c0eb2c113b567178a072b193aae07d94ac9d0b093c123824d1dc656c47a64573809615ca734d3590159398607180dd1b7d39760b081531cd11fde2aa87f69c5f011c0228ef490e721cc7c84dfd81ca577a276c6970d3e55f406481cb09d9373e13293469b931be4ab64c1187be031a5a4c15128f505fe0be817e95330544be74a978c561c3c8ec4a0786be2792001c0031cd6398c316961290e73ea42aa8e6c90cb0f043da48638a52151a413cc11185e0f045bb480f8f663a8a2a7cfb31f221564736422787c2031a005c00b1f4613247ca41439f56050c2a785531cc1050e7c685591cd1047602581070669002e26684d11f11000e75581431f0a047474282271bfa000c71780d7033a066c7a88dc900160214adb81b9a94e029a0a1c0031c5e0474742819b028504761138dfd023a06e430985671d563de47bb80d7088e5454264880f27e2230c417850903b21be40af8f870f1e3cf20dcc2271bfa0474315862d1f0a3aac41384670372130c2688a988373035ca4693f10371209e431861c828737241138dfd023a218c7c086130ace3de40a18f770ad71324a52422790c63e040018e2f0092527c74288270ad639747558153044e37240a194ec844f209c1138f850092000c717949f0d1e218c39887b70d3e12dc3a285bd1f0221ec2fd957c844f209c7bc82270ad63974bff8049000638bca4f8e850b423aaa2b5c8271ef201240018e2f023a218c7c0803901fe15ac9c68f850106023c6e4814301c202a440288c32c323ddc22e9896904f000c717811d0e721a5c30987cb1f0a031c3e18f69104e39742c6835c904f04747558049000638bca4f8e850c263e1407e97ff2b1e129e6d681b9905e076a08ecf7d1d5605844398a071d0a06e472e811d01fa21941e3c12d104e237c2c441b9940e000c71784a7034e5cbc7a88eab1d0a218c3a2869f0b7a3df40b08f810072012c07f8f7b271a0c04059808f10f637f406b81d9106222240dc81c91ed21ecc1ca83c683733aac06b8a071d0a3df40b081d9105e4fc4a4684c310e63e1425984d10371129e5038eab000638bc01c8dc901ba2d2472e80ff2b52000c7178a0710c61d147558dc901ba2d2472e8f7b0d3e1a3c25f85bd094e3e0454b861a9693281c74288731d563df443285a0952f071c43d4a079efa3aac0b080031c5e13ac0ce819b1bfa3d446e480d700160214acc487b90f625745a685c7169125762e185c916b921ee59b8b2f0b8a2cb2439c8630c4121962a485550371218e0018e2f033e06ac0d48e851ea23aac6e4800b2b8e3d74424c83103b5207e39c87451033012c027857c8dfb0124a18457381fe4e322b5c0ff2af513ae024949e83733ddc097c62b0c5a5c32061cf5d2b89002e140828d05163b544398f168007000c0618f3d022609341248f172bd63b52001c56b01863cf40ad80031cba03e40978dc903720464275800a8373030c79e862f06020c341858ed51ea20a9410b412f8006)))) (q (q (ReplayFast.packedGroup 6 0x33e35b9524811f023c96184c92579023e26884cd256d01560078e47011e003c069800308121a7c35087470d1e18bc39880cf033606a40d38e751d7a1efc75183b70236520c02a8eb3096e036c24a8de9101e32846998395068e04b47534055801e023c067862f0236520c0cd8e75034e3a8c347873103521efc75e80030812208c1a3812b1bd2022c02a87b30c5618bc6cd9565156501560078055025e164426f854910563b02095c62f2906000c2048823068e1d1c0cd86a1034e0edc751868f0e6206a43df862b314a047420d8ab30246326461f83bf1b35046e04780cf001e069c0d48e9d01b237a408e8123023656c4ac2987682371a3c00184090d420ab4a4993cd2af9033e0478037001e015402c800302f606840d18e1b1d7a03e42a1811b1022227c0958e9d01b2039c6f48eb30092106c0e0817f1d5e3b04a5183f90ab2033a095c00f1d46386c047800308121d1c3178731290604ac74a833902ca37a20bdc17b011e00dc007805501a6000c20487450e8e18bc088811d1c3637a407c80db01b23acc74e84672906208c19a8e95068e3a5c0c781ad1d460c3c08c94ab040d063e069808f006e0cd40078e1b00063af42a18a7904ce4fd410f417b8256003c02a80031d6e386c6f4854101f2036c08d8eb3102201440978dad2c023aba0b2c30f01b630cc7598823068d04ae047803701a61d143a38049023a04440bf9398823b00dc317862d0df9014639c874500a215f2047c08f01be0354070800f0006102434f868f0c5604ac0b2811d025e18543098e471d3a3abc75e8ec1104662942ac849b156612fc69141659d661ce43a286131bd2106c2c0412b811e037c007812b02fa3a72095c08f023b03840078eb2811f003c6da405188b6562a007c0590006037406b818f011e56e46d58823314a37746dd841b1b9a0fe4320800f1b6201446d980fd023a10bca70958e823b106c6e685590aaa376c3098dd480a3000c20d8dcd07f213ac0e08daf1bb61564a65892c801f0374047818f2b72208c6ee80d71b5662946dd841b1b9a190402880492bce003a028c0030c5600ec08e8aaa801f023c06e818f01ae36acc528dbb2b72208c6ee841b1b9a190402480030e721d1435087470c5636cc007803902ca01446e183b719320e546e281c506ba4c4c2bb936d04b62d8408ec6331b71014604780dd031e035c6d598a51b7656e44118ddd0836373432080030c5662046dc863300a207145b040518e721a5c35087470c5637141dc8c9916c2071c3e9822717fd003e06e808f1b66063c06b8dab314a36ecadc88231bba106c6e686410092034c00187390d2e1a843a3862b035e62046dc8633001e2aac2cd938d1b8a0ee464c8b61038e04fc3e98c111901003e04780dd031e035c6d598a51b7636e40f280032b72208c6ee86331b5e03ec20d8dcd0c820fe40288059006a18ac041800f0fca2d84454882d038e582c217817b0bc2376a047c18f01ca034c00184090c5e00dca41811d1bfa202476d8049011e62947ab8ef906ee0814744812b0ae638dc187935c840b18bca418edb0006102434f868f2ac238dcae88281306202ea095c0e5023a3994253812a825b098c04780370e721d14315862d019213b40e5965b265605b42bd412b81ca0474001862f031e520c76d82050c663e9c6fe8049006e023c9c680f7314a3be402a80d30c5618b4096812b0a920d24b2d84ed1ed90dde072811d000618bc0c794831db637f4c528ef9009200dc047938d01ee1024404805501a61ce43508747107a210c40b83771cca53bc20c833d1eda582406480cd30160edc1f743779eae00dc272420581ca18bc0c79483023a3b6c6fe98a51df2012401b808f271a03dc001840910123d5c02a86a10e8e0ddc7b683b1040a20f4421881708323994272c57310be38da20cc055069253ba102c1e500ae034c3988207040a0a041e183bd01764c346564377831e0ddc13080e50c5e520c08e8edb1bfa629477c81e5009200dc047938d01ee015402b80d30e8a1d1c2cd94812c1203242768e6502220a040e59347040a3e8c22e883d1f3636b42a9812c86ef0474072818f1bfa629477c8003081220247ab862f29063b6c02a80570e8e18ac3988f4306660c2461f8207107e21d41bb82211785047608e818f02fb208c731411d81ae04740be8e010006063c4118e130c5e520c6f68633006e034c31584670832378c19a8def0c822ab49fa94a11bea0d14640441988ce106400180d7023a05f470083f9031e208c709862f290637b4319803700b2034c39c862b009605a404082551bde19046a884e51136105c24685250c263e4c4538e0f018e179c21744e580b2015c4788660883304740be86970d3e13dc3098037023a18bc0c7948301ae37b40be84e50096130c70080031046384c319805901a61d1c3988e090a2210646f78255140e02046fa816509ea377a20cc00307f218ccb0588a1107e225c1038419060215047bd8dde89cb130c06b8e010a22035c6f1800307f2063c4118e130c660164069862b09ca3824ac58555085635f454688a10c82225c6f78419298609542a094a1010205ac6ef44e581ae378c0018633031e015c069862b066a37bcb058641114e2ab442793f5295237d219ac04d29864fd4a50417d8006063c41180d7023a384c31794831bda18cc069804f025e) (q (ReplayFast.packedGroup 6 0x44025839680c715bcaac8029087900ee9579027092e4a9201cd089058248c201bc7510b8a4d2cb3b4017804a11fc28c977a802b09bc3f789ee802719a438840119436018c008823310b6005c0098a351352276c3b782eb07ba00dc1ba942314421bac3e683ed3016005201bc0171352004442d89db07ba0bac1398233146a004c01b8a1b0e9e1ad4037806d007200ec038807306620eec4f7839b11064f6cb10934d1442171437597fb1429004e00b801110b600dc50d874f00c608cc51a8a27100e540c009859b07da177c362841f0c0626345078a1507821c6a00bc06313d1005600a801700e654f424993ea80c727b400840138026018a01bc013145900460098a2d002227ec01b898d1352271c1e18037066a195c03680710dfa0b844208013002a00ec24e82cb14361964100876f1442479c37596b90f9a0f641f39364893b1bf451343358022271c37e8013145a27ec01b898d07860cd201bc06d00e21bf4170803700761b2c15785d92ed500f63a9803c86230efca2b82c311061bec3be403d877e5dda008c82b140226a4304898d062201b437e80710c120b74039882b091a14944208011019a005c01e826b27d610ec047849d09aa21d493484d124b9135601b803b1f7e4184144906c893b1afc23889c70dfa004c27e849515862adc3ce875307864e7c3da43118c120c4442089c70dfa004c27e8ac313361d4c1e185f50bde2a44be88aa08623177c03686fd00e2182416e86e300e620ac2468525138e00ec01e84d51092217c13588751e4a47b47909697127e495c146803b00da01cc37e882b091a14948f689c70072432418888410026127424d87b50d3121d637e82cb144d217e42085fd12bd212601c8037002a00ec7e58ff720160c3415e82bb14d1135603686fd00e2182416e86e308e201cc415848d0a4a004406689c7002600e401b803b007a420c7df9061206e212483684d5093a0a241878311116650ec4ce460990be21043b787cb0d1a182242fc96b0bfa2102424c037007a420c24d8fbe908f0b2cb174841846628d2415c2331e0a28d23d2c30d22e91bf611987a5002628b450d859b0026018c362806f00da01c403986fd2699166e009859b13f5203ea8b8201120d1e964eb89632a0518260368037007601c434e86e71055124e3048438858709cc16143359352286c4e3898d2eb6289a154c7572889004ebf38012811f023c8419085098e4202113c5df0c1e246c3c888e70cae60da009ca1b0b161d6c119806d002e01c40398013150e28fc53f95750ede3bfc4208a590a4a29ec21d867509fa1964a3592d1085229c2009c5db0466004c4df8ac50dae286c2c58a530d6e203c3ad806d006e00f403887b70f761b241dd89a305ba09ac1659259200e3c6424983350ebe275a009ca1b0b161d6c009801700e201ccaba876f1dfe210433a879128d6160c29c87a50bbe0aa411389ad273a26d2154ca3b273a297a113c07100e61d6caba876f108219d4036858b1dfe149450d803d0dc60aa45228aa1153a104c11348419dfe004c00a801700e61bac9f593e10bea14e421c93252aa20d8c32a42a98a561dbcaba8a1b0b161d6c009801700e201cc33a879128d6160c29c87a50bbe4e745248a410552291a3d2c76f25621d6c3d287cb28661a3434b87b906a61d2c18b8e0290570b84157480f8466294c2098a8689231ae419a4233892208cc51648098dd2144c2f6953684672024513880f046627ea407c80914364c0c4c686b9135209acc538623144e1b043cf806f00da01c40399793269a280420984712e9a23d445591d725e6195c4e387190eba13e43db85c1093d175e1eb8f968467175c119480993521244516880f0ebe2022407c6f100da01c41704809901226341eb96aa90130b2c037806d007600f403880731436271c2c58201269a27ec20991ea8fd31d6c9a2468b8932495a2a9c75b0f7112463ea855300de01b403880732699123e1e186bb0c4608043f492f3091e508449f86a5092223e2247c48f0936371c34547e987861aec47a88ff113a4e9442b893d0526124ca10449189220a4a3f0c6e530511f4e3a885e53049154ec38855313b6216c4e387ad00c6286c36186c513f61bf6267898c8aa71f4c2a985d10dfa25f23e9c55300e2005419e93650f5a00dc01d803d1352611c42a806313f6286c51086c508260884c53898d23b63ff414492108aa7154c3b387ad0f3e61c450a89c700c614ac2e282e714361b1420d898d127a50822a9c5530ea21eb4c388063142a1aac36285c50a0a26323e1c2e708351efe2e287510d764d2c48d46fd83065c02330c4d12949133e20985c9099d13d63b384f48b371b0c03145818a565cd22bbc75b07764d122a9c9ed13d114161ef83c127ed133ea1084cf25e513d6137937689db1d54c0e44e58e9e1c6a271c0431531137e3b886670f21129e3b39376885f178c38d441b8c46502a20cc28b23e1105e35d9366872b45dc18791a486ef46f4a7590aa86bb38448e943398d7a4f2a0dcc08501aa06e4bf243358c464e944288e48859b1d5499342678c6e0ef4bac422789fa605a10fc41325e5081e4ba85e712e1081609a84c90a0902ae06f8289280e211c420888b1002105c00480aa831f03b422d84e30a4905eea7e94ab2bfd059615d82cc825b1dec77f412b8ed65dfa08dc4f90c2d) (ReplayFast.packedGroup 6 0x38861268ece9c3f00ac013853880eb01d41c74e1385da0e1419b4e0d9c1a4d92708c6d72749383612b8ee69c13104c98f94429c031e84b3f4dfd8f761ef46fac73528ed37ce2f68c369be31dbc39793e127261e4a424c8490e2d37be1ee803c9bdb0ba420d4de39bc633642e38cb69bc717142e48cba98071b643698c029bbf10042104ddd8b7a04140934dbb817e0ccc17893649b7303e4aeb43c782ae0f1a656c3b729ee1d1c17e8cac8d0313e49d4467d8d0219f4baa4dabb0822f241ef8bce909b594424b94de873f09bcbd08883073d208666082cb17a5202e3f793d7273902fe1768332800f0904410880b017e0014003884c9b1b0f84a3c4a7584b60cca515c75d0f2528963ad866714ea514cb7592b10f22119c0b7807094271dc43f08667084e1e442c1855a941b1b64c2f43058c460c3c182968f0c7128162e28475006e5a6433d93e293ff1a343e549f98d821c424f3c2ed070a0f541b78333138b094cb7345178a2e5622335c095017508be117866b2e6d141e13182550a0d262e3d097cc92d30d14afa44898b9e122450287511b76232429d8a19006600d435a8d8c92b71dbc3ca493581e2149247fc25d071d215e45b847e8a5f148c31044898b9e24d44ad8a0514261d4424489c50a5e279c4d18bc313fe0eec42b88fe8a5f1d441df8db910d224f43a18a18891317444ad8969141a1dcc29785eb23d2598c24449698ea200cc01a803110c6232429d97a9143124d65028a130b9223fe4fc96bf12d1215e35d8dab27161ed23e8c3e90dce17f43e845cf9456173c981898a8b9f2814bf3858b0eb600bc019895b144a27e43598ddd1426173c3dd8a190776510c47f8857126a0a4c13789e69bbb00bc01989b51431375629182d70e312ae63628ab91ac60e4a6e6d3552d052076289881c9b931e7429593a10b39371e1ba879694930f8c5244dc58ee654e26ddc5c5117136e60198031077e5d5a6d9c02f006a00c481581a721c936be01980350eae18e245cc52b11711e6e18a879b052536ae01780352d3936363a786389b0b32341df8c14916b0d14a3e487781be090443b890889a757441878843102e225a0bfc76908521b6c2f084750a5a22d42694011802205fa2b9c0110ae535f6008936c902b004440a454d8022153255fc011157d35ae00895969ac700449e74489802212226b0c0112c1d064600881909aa300449ca4d3380225b92691c011272124d60088934995b00449d742f980220be2655c0112cc9121e008848699430044b604c8180225ba261fc0112e2130de0089668832f00440cb4c1180225a125f9c011262d2f2e008966a97870044b114b6180224fea562c0111dd52b0e00893f4956f0044b0f4aab80225782550c01128712a760088eb49533004475c4a97802238d2548c0111ced2a1e0088ebe94ff00447564a7b8022383253cc0111be129c60088d6292b300444ac4a6b80224e32534c0112665297e008932a805b00440164081802202023fbc1570fed1a2e52f868b24ce125c92c468b89361a2a52fd00d201612548034a59892e3f6a529c73d0f2929261108a3a948f0904126921c948b0a2c1438ff69483491c92284c920d528fe37383f4813f027c24547438e9e475217dc0110e860bf417d8279275d28ee9be938f2f1528d611c941304b21e5a516c6230eae0b9c77b4a278dd608d233bc79d0ced21d6023887494431e849f3416581b20592282c6bd0a09123e3ce848e807b0ba401e4a1b85de50f250ac79d2c6d0e8e3b283a2941f1adcb7c42858cf60a12503c027260924a63b28928940317d4a6749fb8f425bba4f6c7532e3527a63a89824908b01144224643808e190a23fc4fd08fd099e137826693b713e46e448658d7a21924c0c69b1301275e3159864938f1d54c0f49bf8d6e5f6a4dac6b72a45229e1de88a6935b1adcb46489782a2225a1cbc2ef072d018e22e80628f9f1dbcc0147798ef21f3a4d4c6d317e5268e2e89772933b1d74b92499b8eba50424c6c75d186d25f63ae95f892d71d74a8649638eba546a199c75d0665257e0b5816d0f2d241e3aa96d2908b079442248f18d865ef2459c79d2de5229e3ab9594914b1e84b6b46a38d3e1a8a450c6b12db9226e12695f0912f03e408c488b86be4e1a43ac0e51e2d135624b84d48857054407c8559085656aa42fcb2710b72c3c1e08ad487af019400c83d701752126346869309e1210639687330af920ae7f791c9092e46f2412c04f009614bc3b9857c901b3f5424c913c8fdf246ca9391d686cb0d943a547e7867e2f220bdc1e502f515d60e48148866f1d7419b414d82ce15c4a5c8147029a15d4a7c47418cd629aa37ec28b12111a66008964c8cd315642d04643889608ca304c0450fce0892215c80d114a1d04004842a8c0703e4b00459b88c61e1c21084010635030632180c109a515be1b4944f06d914662f38b5089ab0374b27449d889a115495f4493806200bc7e1447f88e21b54269437d8eba2bca098c243068a0df44128130857b0af415d922a883f41bc83482b920f90f268fd951f252d0a3e1de826f05d208043ab86b9127e24f449b853b0d4a21a498492f3051e60e4c44831507421144126815b1d550e5e3ae83c906650cd60b397e30eba0e3a119c03328e101ce008808127ea098c3c94071802203cc7a093f50f2501beab2836e80db))) (q (ReplayFast.packedGroup 6 0x99e5778b0915fe2b44583865904cd3bfe8e090a72372441c77f91c8908b211493d9139068a48a2422c84522560cfc88c484586820d2490e43f9a27e4534319911281fb46e482a9107235245448d891cd22fa47048c5808b01fa0c2431983f91089182eae5860b2af9134e0138198850f134c8cd917d050e46c285cd147250e45b44b49232a1331a54c24509782a6057c89549f1822229aa4c3c62d13e10e560d0819b07290a6e072804302a60a6c4c342158086425c10a90991136439c22290e2a14b431485f90b904860a6a0bdd18b235245440bd917c8ddf1bbc240c4f309de120421e504581ca5bfa43ac0e503b220cc41a87f510ea12727ffc03501ca3ffa81fc043214919a68af9299226619a494e503781c640fa79ec0e51e792c0e07280d7206e2c0c8395027a04e40fa1cac3952089426684c90d70cd2434284bd0f3212e433486390c901ca19a2879c21501f220449ad8dad01ca24b492e855924d1411e0ac9046a04f039c8134f07816a0202269d107214e46c48be84d32315075e04281d71e0e20c41659576a1d33f848cb91012346467c7ba904d005e055422890e8a19f43cc867513d88a2112c92a51178c5e1d2a87cc025087943ce226845524b53ffe2268ece89c3092418684e096db2db40cc4fdd983e1964610483d82be40a47ee8fff280e03f41a294ef107943a63fa8085100258aa852c047008a445a851d1f704964a2a7bac0431ee9427602682550101426e18690fc872b0e54185830d22f1411685190a10612426a14ec29d05b53e16020904491330a8416d44e389c622647bac04120713d46125824523bd226601895b48927025c0df8198882b3eec2498f75082a423485390a1214a42740aa8345089a090cafd441582a2047c40b8899082a462c88391a904863e1244cd105234e22d48c344159132200c226829b082a3d420a8c15b02b205448815011a0224322773c0491dcd105624b84152ca1439619480baa19f49ac2289256a02348ec89188b52425403e12d82610661402683686f920e13f4680886f920153be67e8900f2012156477c50c3a1860374072900aa1873f84070919a9f7b3ef482680d51fc13eee7df90c301c2036c7dd50c39fd6035482a4fbf81ba039406b8fbea16f1434bce45038a0614045954e458eea3912847c6f105b5420685386f92159411e0af8153211d03a602480e9010140fea4793ff20d940ee8cd86f9234540d686786f92191190e81d90470c8640fa7dec0dd01ae3ef2330d0cd1f8e40d433090c68fcf42e485f90c321021f9a84aca310faa28e2848cc99191e24ec64950858e9e5f42840d0b9058240d2835cc090f8941a656f906185962b52824ceb90bf600640cc502b93560b2c4c84fc382b23f0a270c15b09c1242687c89091fad409e06c90549043208480fcb8b09fa2e32410c6f105962084803c4fd17a93e161a28f849ff345bc47790ec9feb010481f4fef81b2037c7dd4fcd8df642547e690e9216e43cc2ac828917211fde02187f69f972e541658bdc9f8705740a891089f67054c0b090909f03416c06c8f80820f041c0a54fab90664f041bf4fa782b2597408f4f219e421f2a270c4e1023d3e5e37f90309f2b1bfc8764f879b562f927c2c15b29e6047a7c0d0ad09c644327bec44d2c7d3de6347869f09753dde145887686cb3dec3ae83649eeb0114020904a9edb3db491e824723ed3db6124824d23dd3da67b48f6d049e090490f4f6d9ed2483412292409ed3090c128824d242d3d9e1ad97629ea33f7c1218fe286e30dc405d4f4d82be620a581c301061a418414f94be909b2c0c1f18ae0800f0aec00343658aca0d92215c4d1085504c60438085209100360aa8130800b3ac42a08005001a21327a1d02d25a6126c95c4f1d89a23c727a0c54309c538461398e109e7b035c83a4f258a5a4da4bea49058b1a2412790c1c307d928963b88a24863b1d7418e4f1f82ae15542c44d7d809235f278ec0d508553c6622b82512cb13c5e223963889e31a7c34b84f09e072c7459485e3163d3bfe0a894d29153010caf8442d888a0fe42649605085a22a4402446981e61c3c23485249df303e4ac74ef58aaa03e478f4eef9efe09646dd4993840239244c99442968b2d149764eeb8bc6246a768c2e9055131d6174889326c52db60118ed087bb0f745b6423783ea08da607d1b909363faa605c2e905d6302a604c7670ec61d9463a4b8998120bac6074b6d96da2e22773c0eb01013b6e76d8fcb01ca3f0a76dc0e101ba429a1b4c04b009a0da2768c02105fd3afe026825901012fbe2b2836e96df0b9c095489b82be226a00ac2cb00291cae294872b10c529160f88216901f0ba41de880e8dab29145b746d18dae1b543688bee975314b42958ba89d731454288808098831a4c3468049009e13da47dc7550eb2310220cd1ff08320a1c146900e883310647fc42a9855223ec9794eb5851a18cc5ca4ead9d5a1bfc37d916e9d5b455c37c915a96df47f4144901e95bb2bbc1f18adc96db2dbc1f18b7e87bb2db41ee4eab806a00cc0178ff4869b1d9c1a64e938cae371a744c24910f13a1e06681ce989b18cc2289488982731341738c1287bb2e141ee8b7296db0f841ef8b6c9cf711ccbd34e79b0ae0cca73bd1f924e60c3486c4e65a99a3d147094e6185e2084a722c75d070a1e4a71ac3e70961) (q (ReplayFast.packedGroup 6 0x43ac37f90caa08341040d95067816e06d2820c1b101720f6281bc68d2f49409e81b90269d13419c917921323be48b490e90bd088a03647444fd1a4ce3f4406c90888a074104839834520cd00e601c85df0de217f42f785f90c26183c3f485950b2e06cc0da966f0146528c8b580ef213a47fcb5c82a70a0647f643d92d924624b3c3208b228a071bc42f785f90072183c0da85df0bfa184c3f481b32cde028ca51916b23fe530407785970b2a427437c887b0a0647f28ffc5970b2a1dbc3c491c0a3fb5ae48e9914d246a482c24482a7047e4b542239418a2d721ec364903723fa499c8b591450dee168458d8b1f162e14a470351fd8dfe449c8ac906f02a6022cb7191fb89fa2c5a8fcc79326aa0c6a838d39d171d081637c86ff24b649941029070a38303bc9bd806900e54696039806905c140be3e486a89fa346949334f9781de01ca7cacfd10df63e5a364c6c923912cbe43d91b8861b40d437d8f9480731e9c3b7830d23820c3437881ab205e00e41e982da852f2cbc58b4039861a1e9c0b681ab205e069c2ca84250bfa59bc30985f90bde177c093802900423a84b218ff300721f247fa8fbb0de2581c16d829d05020a5c75586a90c5662948ec842d910e56fc216887b1d9e01be0a98e6c80731e9c0b681270ede040cb5380211fe6009c1dd962927c21a5c324806f263200e4597cb1b164e1efc58f403990f62cbc5708039255d47c660a8cbd191a26545c5502f8c2640ba8edcf2f0df63eda817c30d0bfa59bc3b785df0f4e17bc2fc91db2382069c0b691f1024e0cb443d902ea3ef378c6708cc30b8633da817d02f24ce47248a2916b240a47d614495f2a3e30414081887b23723e7ca8051db8b2a1dbc3d391db23834ab48e051db834e10948e591daa3d7378c66151db87765a9c597d1eb16562cdc4f48b2ea3ab1d741928792a3971bfc34551b9a3b646e28e0c75b07aa3732364c6ff233d0c362fe860f061a5f7c34686c90d561d6c3af83d10ede1f341ed91d492bb40ec3c7951f0dfe1e92186c60f0de20c3444c81b0840b125c102430d8c1e184c2fc85ef0bfa0c34afe87a710f625748dc8f9f2a0925763d3895d0dfe3cbca8591c092bb1e9cb1486972a0a476a186c1b129460c3443d91b924ce4724875916b228a1e3c81b88ef2bea4a148d2833d23950c368f5895d0dfe4ffc8e090cb224e467c8ac878f11de57d491e833d068a0c348f3d2151efe47ba4aec95d23ce2cba8f5cb3b09fa2cb28f3c95d0b8a2cda8f2c44724a9476e37f91c09bff1d2c3c983171bfd47565798b2115aa203c5874f7d84863df28e5cf7f061a48128e0c6f924e146e693386fb25b1107e075807285f329e417c87931d7e0dba160c66f01010af615e841f0582494a4edd56d13b61bec791503ba65240ea7e3cef91f8d46be3a4836ea34b451494292312112001e0aa8006a34706ec9855017a196405c893517d812202ea8bcc3cb07da384c176975ca2ef39ac8ad5175897200942104b498ab22d223f3cbc10fcd45b69aa832104261d2c0158538a2bf456c0d48f789ccb39941ec51438086450a8adc68f0d3e12da899c68f0d3e12fa730d3411cc20cc2160c2c1242927c63a3874513e1436e07f9778a00f30546068bb91832572460e4aff95a22bfc8034bc197820c3c18591e4a0eb41d494e9299226610ac86d5017a47a22d490a4877a142405c8c59151233621dc7f54007868a001a7fac0431fe9451e43a90c71d9d44e67b4903f0fe9377e2318ddea253598c1b1511982d2041a88bd0c725b1289e0f68a26a02f1224767483d907a405a879c2a3154505260b48148a193098c773506d84b63b9a15ec2bd083d159e2b384f0a0172c8c32c8b209e3b433c93490c920da402c92e8f1d2245430612a8dbaa10b1a3c35082b2a08f1a3c35082b082931e9c0a494150ef653e27f8c68d2e950546823815088bb3fc40dc905a854f117421f429985320a9a216c003156637a47598eaf085a36d25becc1f210a30525bdc26f2b452de631186251b392dde5bc8b7d16f605fc5bb4329ac5a0ca40cc4bc59a920ef45cd4bc1a3ce48dc18690c0977f0f9ca394bbb978a2f045dd817f177d43a689492730692486262dcc5b18ae31540bf8c50a1cf4324185923aa10b309460b8c1b210a3072871d1fd253e18cc94950d78d5e1ab467f4ad98eae18d4bba88f495a72b4c1df8ad8a1a333ec6738ccd02fe33c2866c1591d9d431e228844b256d42d60ac815f21a537ae6f58cd28157126c0554fc9a16a3f2486d830d23f943169449207061a43b2861c1b1054206ca82ad0c3214d1e9684f87a5232513468e5905509a2470285acfc906160c2485a4ba18d5e1acc5d050c3a3520c348be417b82f6429a832cc2f188630f40bf8c389f9347d4869830f24e90106023804500824192269c02309a53cde0188035005e3f22795cf37297a445a1aac3551e561d2a850d0c3218940c6968844525893fde0a9815f225d3fd60238ff482a305448468155214120f67eb8ff7107a40c2861c0e32185431686180e701be3faa7e2c031006600bc7e24363804a5a9217fc3ad0e9507d60fa836305fd428e8d7834523211bbe277845d0ddd2c261a38ac917292c1e874919295ff2b4427e8c51199e334c60b8311191d2b465e98cc3189e323460a8311197d1276223849c84a3428c12482512415) (ReplayFast.packedGroup 6 0x17bc3b781a1052d0c264b78979130625dcc078972852f0cac37891c1165d0a1e30985f90bfa022ca5186f10ede165c18487890b2a47048138039037a0a5c2f7860f22ee1e9c05b8ebf03424fb44cd858b02a2177c3e083ab0f920ebc20284a9054e2b7ca8f8675047a0a1c0f08831106e204c48a87d917821ecc8399061082d0a1e81382870dfe138a1d5c99b0b161dbc5df858327c2554c18f8adf057a560c37f87e7183230942e28c1c861300e404582970342162c9f6860f0c261bc416d91b9207617e42fe808b2946409c01c81bd02a217bc2ef87c103c220dc48a87d90f662f0214bc297007217bc2fe808b0c26183c0d083ab0de217e48ff81bd0b061a7437587c907623e0c20a42978c261bc41d585ef0bf2022c2cb8595007217f430781a123fe160c2ef832b052e1b24a519027037a05440f0883111122f041c8962906122a44c43840531090c263788281016a0f1475f90251f921bfc1844417a47a36e4893441593360cac3b78bbf2c52554c18f868d0d3a560ca5182ad15be208415e87e71bc630921d5c0390bde17f4309860f011606844cd832b037a05442fc94a30b2e16542ef85830de2109414c937b298208f4077909d21665ae41538353852e0d4c072c3ab01ca035c84443ab9fea40c21a9c39506ba307a14cd1b9052f47ac6f18ce119ee07d69ce8cfe8117165430786130bfa17bc3b780390f4e07d43c68297011645dc8ba96a2811717e42fe80390bde0a5c1b196430c1e06dc0fa878d0f1e1dbc3d3808b05324ab41f684e90f6e0d4a14cc597007206f4309860f0b2a07d43c7878d052e17bc2fe81b70bf20d8cb2196b101161dbc35184890f920a6218bcf411c8d0a660db87a70de24d5c1f68fbb1fea0e141ac838707b20ca414080f5053a10b4879408bae460eec2fe85f90bde1dbc0b985df0f4e58a434686972fbe13a4b5387b70e960b9418b8b7d164e022c6f187530f6a105c49e8cd919ca5c2c679429783ea183c0db861300721e343c7860f0bde1dbc3d386f107520eacb14868d0d2e5354bef874b12320f3c16d91b905b647ac6f18ed70d1507d630781b70776184c2fe81f50c1e1a34bef94d50bde177c14b41f58c1e06dc01c85f90bde17f4b1483a906c6183c30981f52d1612e404f87890eb61d7439881730bbe1e9c1ec829909720eec1ed86f116fa105424996071545124e8e5868b0df6431220ad1eb191a32ec66182e90e3d07d630781b70ede1e4cb148039037a05442cb85950c1e184c2fe85f90bde1e9c37883a906c6590c43a8fc503ea1d1c0018e6b2b1a0154c43987d032655bc55f84c1066e4d0c11e82a30d923acc70d895d0a861052151c0031d9e3ffc2228f8883eb17f401c85ef2c520ea43b787a709d21e4cbf986f103ea0b6c2fe80390bde0d8c2ca86130c1e06648ba96b12c52124c00c85f90cae0f6c3b781bd0bbe160c37880f514e219bc79086cd13ce0a8a271c1510d921e948db9197213e150c27142a3a3e22b7c8e5868b21a22a0c165907083eb1e9c3b78793007217f4b1483a909d21edca8082e50bde0d8c2ca86130c1e06648ba96b1037a17e4b2184931fea5fcc35586f10b2e21d41dd815102e6160c33c83d305462db40fa833d0caa130411e8fbb1f8a2df456f808b23961a2c3d290d11d120aec767840f2105022e0458c8c90eb1a8c12f8329310e0a647a284c0908b35245e28c248f6f16cc49c460b88262b62281cb7117362e1c01e8b74880b1dbc3c487a709d20eb41f395010767598429c431f908a316a16ec4e91f2e276a07ec75b0f7206943db408b997632fc5e993d31edd00e62ef80390bde17e42fe86130c1e022c1d987c70f4e16548bb80fd2946379c3c4831f1b9903f607e87a722ee16540b6877704ce1e243378dcd14e202dc18f42678f4e5c8c21c8029080a049c3ae91f881fb1e9c8bb86f1054e2bec07e878904c6373418f80ef0c1503f6164966f1fea12243d391770b2a05b43788de701de069c05c909d14820b743c9823d04b61cd43ae897d06de42641db826701fa3fdc43a903101ae140a7fbcff70df2425a818c8751d9e451c81840fd81fa1be4851910c9bcf12e40da842123aa00a4b414afb8f4e45dc2c58afb0f1e1e246e693b7063e069c05b896d14e2097c19982ef10be2f0686b9008863f4d5425c81b5063e1d2c200853895f7162c8dc8b1b163e17145934a418f1a192418d8dcd0a720e2c00f8a70876717f4045966f0bf200e49f082a70765182e05c82dc8767183c30985fd091a1bc42c5962929aa182c0d380b907660b6c4b1d06910be491c9229195224229042238de68f4b1e9437f90548ae341a47678159206912960a886ff15f63ffc8f28ece8117165c2ca80390b1617f43078613011657f4a0a8571005210848ad89631781022e01c84a50de202e416d860f0bbe17bc2fc85fd0c26129401c94a3204e06cc1dd80b70172165c2ca858b20d2022c3c78ebf217a1bd4804cb1b163e2c9c4f48b188117409c8048ead207640d407d808b11de056418081d9208220bc6dbc3911b6d12a673584a895f71e9485f4af1a3e61be48f64acf95f62b3c1e08af0a17f44048c99185116a427a33bc7510ced42f68ab9213233648ec4b49122a1631bfc8a74bc1acde5054a2f904086132f0485f830921612a1e39887470e8a2a1a363c6c71bd13fbe0718feea0e7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa640ec8837122a2bfc04587d90f62401c1df829d9932323c649817f19290a667dd8aff011613448d490a70616305a14bc03901fa454c3788215925e604c30e40fd80720024996868d01fa1e2410a8297034a1ee214bc21501fa00e4a19800923464cb434e868d27d6454c15381a505620a5c5d085d107562c7458c85e1163d0a5e996869d0d1a50cc8a981a505621e243c7846b07b61dbc9f586f12fda0fa40df92fd0b2e185485080f51d7e0a5c76b8d491042022a14bcaff248e439c8084215836e00e4996868d2fbe50cc00483a907b21a7415793eb01fa11ac378951282f7432c930926f224e156449640fd801200e4996868d01fa00e4a198009234605cc996869d0d1a4fac8a982a702f60694158952f1e6e08549ab8ff50ba21854850903b01ea41a418490cf14e208f42b84215a86654bc79b93eb2fda06fc7fa85970c2a428481d830d02b240c40ec823d00be20cc1c78239227105ee01c943300124fac1ed81b707760ea40bd96a716362c845798adf161e2c5c805860a8317471c0c593350df63e048df91d30a8642b20c5d1a12332413484f842b220105ee01c94330012468c9f59153054e187437885950a4a03b47fa932d0d3a1a340db83a907b20abc03b8a2701a613e4244859705020f6c2c197ed030608540a88f692a5e05ec0c58ecf15a247dc868840f2599062e7b4845d23222c1c15d905a82f73fd437d913d1d9e2c1a08cc18b031a16dc29a8298801300e49f59153054e50cc37880090eb61e343c4952f023216542cb98130c3a17040d786f105b60f3c14e82970de20b6c14098131e6e4facbf6931905ba05ec17c81c51f76010417f8f51216a40c217fd0c51ff10be60bd8f3702a2073c81f883d1dce037411e903085bb0f6c57f411980121d6c3c481b1035e1854850903b1f2a3ab4186815901f6021cacd81d9050220bc6db83d8801300e4a1983db0de206c40d785c10bb6002408c82db079e0a1a14bc3db050f2c9c3578286801306c430a90a10bb600e49f584890b2e06bc996869722a60a9c004878f2a5e40ec7ca8ead042a052414b828107b241a4a2f9035071e504c0ac823d207e40c214bd59b02b20c3210ad32d0d3a1a34bf687cf121622f2004c1b10c2a42842ed803927d6165c2ca85c1035e4cb434b876f0de21e4c00481492a3a085414b98851d7e41a485e4297a1424cb434e868d28660f6c1e782af04be289c85e86f7050f2c9c5878af3007a2b7a10ad0a100724fac24485970b2a454c15386f1310a3afc81f896d14e208f412f84a480131dbc3c981b10c2a42842ed803927d612242cb81af265a1a5c34e868d22a60a9ca1983db0f4e5fb43e794fb07b20a04157951d04be289c00490bd148e40fc0a890a115a221dc8db81d910623d744098909042a103481495c522c904662cb876f023203ac06d4009a07e054413381d9105e20c444f8dad1eba0a1cacd80a72bb602b4004916321ee459c27e8f16850f1bfc7e34267a1621bfc8c291931fc23df48cb4119a65a1a5c3b787a72fda53ec0e740db8b2e16548d2408ba53241d42229292807300e4045819b01b600e4045819f020205b4093876f0bde17f43098595097245d48bb8919131a0662072d24b23de3ad492c40db8072022c0cd803901b617e408c862f011600e4080816d024e1dbc0ce80e50e8e099c3c786f10c260b6c4ed42678eba39e43c9411981ca00e4045876f0f4e1bc42f78613023217345204119811600e43d3876f052e070c2f780e50f9204040b681270eba067414386f10f26099c19987490d9a046214dc499092a3f9a133c75d04be45b2072c08b0072067437880e5210a411cad8987c81cb00e414b81c3011604040b687a70ede0a1c0cf81bd0de217bc309859501ca1e3c18d94e50b36099c2b0947f23fa1be443d91d324164b348a69235047e0a6a072c7a70ede070c2ca85ef0f9204040b681270eba06743c982dd0f6e0d8c3a5964301ca0aac860865523b10b763b7875d0f261014a898396852f022c01c810102da049c3ae819d0f4e1dbc143819f037a160c37893e10f9a4d3c153869d0d2e3d5414b85ef0bfa184c2ca84d306c61edc16d8e0d083a0c6c18f91cb12c50a5e3b787cd0d3a1a343ae8ff10566096c1938df0850f067c0ce832a82331d2c1d697f281cb0c8412f94bc81b717f42fc935681231f1c17f408b807206f42ef87a70f821dbc2f785f90bfa184c30785950b2e022c04894a3050e0d8c0cc81a12c86009c07b810f021a0cac7fa968b05ba05444b58297091a45dc05b93ed2a020ca410b823d2166036c07282f90f661f64486883903b5036e85981511fea068499c9081072a3bfc08c8817278a140406d882720a10be679e8ecf093a431c94f42978f4e1dbc2ca85970122066414b82dd80361e3c3c682dc852f0d8c3d3876f01220664086810f2d160684195801b0b2e16542c186f1052e1e24a808697310e58a414cc2f907d90a5e0488199034225ac0a894a30de20a6424480ef29820ca411e8352850f17e414385970b2a022c14b80390bde17f43b7878d0f4e183c309917709d202dc0d093ed0b16177c20a87c9075a0ebc3a58d570a721aa400f86ab01020e2c1d54417882e438c86844178df21bfc9274415ac521a747aa90d707572bcc56a900907862c9a14bc2870f1a1e3c2fe808b0072165c2ca860f0c26) (ReplayFast.packedGroup 6 0xbfc0d182b685ff002408c86f1011e119c01c91530b2e0a5c27c876f002a4fac2c191c10e664ba40bf42b78b2e03bc16d82e10542098417f41198de20adc01c9153001203c423385970a4a185427c80150b06454c9f5830922a64fac4b6817f265a1a6ca19876f29c60462184d54902fd0ade01c9153001255f4996868d27d60a9c00a80a30c3a06b42a98b190b8217648fd8adf16462c745938b170c4a10a43ce86af08e2497484384a1056e60ba0bfcb19163e2c8c0bf8b1c85ff1dbc996859501b61a7484e82cb8e6a0dbc1db97b8802b0bfc00486f12dea00e400491532afa073c9f5943307d20f6c3b782ff2fda028c2c1831909f2119c25780f10b2e162c165878f0f123afc05c972b03420054180833104be29c49a6902b142e28c42e29016802b0a7442290d706222ddc5dd8015180d0b2e17f80090072454c18c858b01e212b425784f92afa073c0b9943307d20f6c3b797ed27d6160c05c972b03420c243c682cb071629c418eca03142e288c0bf8a1085970c445bb90651776269c1658fdd249d0c4686b829d21a2203c5cd8b7117020c445cb43098f261d7414e90d1108a0c2493c92a306124a5c86e831d0a86138218ec309079246cc86e924f226e038c1b04319801200e48a9957d039e068c04742ff80120bfcbf7957c85ff0c6414cc03900120bfc01c86f122a6165414c4319807200240d181ce85ff03c430e42998a4a187214bc4673025099e0ac9030840b47dc819417b8c2a1bba07ec0ed0a49023e01c861c801300e43d3876f265a1a7434b80090eba05eca32808f2f72263417783b709d203f417f8401040903f63b780090eba00e499686970f4e05eca328267011e5ee434e82ef076e13a42d7898d071603f4109802b040b063429c40fd80724cb4346876f0d2e00243ae817b28ca023cbdc869d05de0edc0b99153131a1ee437882b1042a16c45938b1b163e2c84c078b16811f00e4996817b011e0bfc78d80fc811f05ec0478615036d023e3b78039265a1a5c00482672a5e3cdc3c786f1011e0b6ca19875d03164fac8a982a702f65194a09903f07160c04850903b1f2a0c340ac88ef1d5a0a6407a8a71206240ac02f82051e39023e01c943307d21dbc996869700121d740c593eb22a60a9c0bd946504ce0e2c3c7816f06ea1a343dc83010d3a1b441ed87a70b061bc415882b3125e604c77383192a5e18740e785270b6217040b9831d052e023c18f90ed25b64b445a49148863f434432c8cce811f023c868829d0826314c66e8bd705d6508a18ec6d1052e13f46698ccd198e603c6654297ad4e323465e8bd31976188c13993d31c01099e01c80090eba05ec3b793eb0de20cc43c9825f30f105ee3b7803928664cb434b80090eba062c3d3817b05fe0a5c1338e12852f1dbc01c9433265a1a5c004875d031605ec2ec94d50a3a165c1e582ff08c61e9c1f6831d0f263afc14b431d8eba1e3c1c58ddf1bfd0a5e3b7803928664cb434b80090eba062c0bd972b0de2454c1e982db0bb206c414c82dd02e6535427c83cb0b160bfc204848d07760c049f582a707b61e9c2c1879302a2195c133833705ca0c740ec882f106236b47ae8813052e0c7a190c8f526120e7218fc6611df2225c09a903c863b0b9437882db217e0a5e37b8ed7053a43441ce874f3139099e6ef831c83171e9c0b4829682f700241e983d50de200e416d83cb0602454c9f582a72866160c133878f070a0c8ca0983ed2a5e0c7c0d282990306187427c818b23ee43440ed83f9105e20c46d6881302f6225c7e6418b85ba062a18fc1b10c2a428481d8ead11de0c32133c00907a60f54378803907960eec3ae830127d6454ca1983db0ede160c3c9846b063e5fb41338173034a060c30e84f90a4a01dc11c8ba10de20b6c36891f7053a405c5418ed727a61c7401b839f171d099e24481b10c2a099a18fc3d328661dbc8bc42678de200e416d90a10ede00243ae879306024fac8a982a72fda099cbb081512022291c18f81d910664f041bf915d11de434a18fd1a9220e462c45a90a684cf05441808267066e0bc411d835303b220cc9e0882f113e40fc37882db10420cacb5883f7064248fc91c831f223d0d4e37882db0dfe42fa133c1510de20b6ca8e8f7f207e099c195c1d91062204c41a86f105b62084852935d112e43d2190c37f0492090c8f091dd221e0c7e2638f16852f53e4a844009852e1bc400482db27da0024378803922a64cb417f82970b160b6c16484090d364fac368876f0b060eec1e793e90bb213e407981b101b605cc3a694e3053a435c86883092a1e1c02184cfdd0cb20ba466e8ccf19e628146824299837e4d5a14bc039265a0a6400482ff1e360a5a14cc039265a002414c82ff8d361a3481b82f98c2a12ea14cc039265a1a340048297095650cc34d81b107520a648949714853300e4996869d0d1a002414b84ab2fbe50cc2c193eb22a6102427c81b107520f6415781fb02e60eec1ed876f0f4e5fb4b5f968b0802261c3a6829885bb3fbc7de4299a1ae434431c88f526120a741ce941705d2301a14bc03900124cb407ec5d929a9002601c8009052e4fac8a985d10b062c8c58e8b19163e47ec0bf408b88e600da004c6f10072454c14b86152866002407e8ef3234605cc9f582a707b61f042c197ed07d251bc7dd936f02a206942ed85d12a5e)) (q (ReplayFast.packedGroup 6 0xe2c3cb44a587de0732250c24b18991276078866a893311d4471932e86c319c41b0432b8ce20caa169c2d301c63c52249c003093612546e844878006102405c913286e303c41b8447b8896114495d4447888e113495d44638dd213da22ec2512aaa3da2216c49d222d10ae0018451088a3e6220fccdf19fa104c6604417866235f438b44158092013c2774231846200b2207c2d505ae0202206c3df18b91016349869b0e2d100668884131a950cae3618d630a3e02dc19543f98e861ad44fd893e87ef0e2c04043c999360f845f043ad96222bd45968ae307571aec01e439f8f7e2cac59883978d6a27a21cad2f91b190dfe3a1894314190d8e35a8b94851f24fc147985a86c3483c6b143538d6a00f2195c32b09790cc6024841e865711ecb6243219b563b4c7c3431fa0720aec87f431d9e8a0f4c9b042fbae8e121a059c74705f5005e059801686370f4c69140fda82603f218cc7a12e3d0c462248f1e8613302c60942cb8dd2145a163c6c114490ade2f2851882cb09040b2429d8796281a0dfc567037d0a6e0ac8fb2853316346e242878ee651aa129c253144d099e35b96d8842b14fcbd942058f3e4172038c46700e1030636d80c083af011c8a141bf8d3e1a5c279418ba13642320bfcfcf051243f20bdc0d701c641ba0a4c62d0c561a7c34b97f6823304644154133ad86126424d927e82330a6c60740fd9efe08ec178833281db056486a4031806221e2072c6ad0d662e5201cce610431000601c91530001036e5878ad515e62654590408f9a92525200ac7bb0f7a1cb44ff400988ce03f2000c0390de2002400a966f0002023c0cd82b6811f00e400a8001001259bc378808f265a1a5c3d381ab0d3a1a3416d82b301b61924a7240dba65a096c513892f0ede06ac0cf869d27d60b2c8ec8792811f1bc401c800900024cb434d868d0ede085425e90370a3a0b844be80da8003002400081a9001200e49968001002a1a6c9f585830336023c2dd81188003005401c932d0d3a1a3400480e503560ac40048039265a1a5c3d3876f0356067cb37869d00021e3c3c48dcd26e65ee4176975d28910006996868d0aa61a5c3d3876f0d3a41a400093731c8a5ee2000cdcd2d061cd400083b710bd039600480152cde00e499686970d361dbc9f5816d0f4e160c0998101024e1d7404780e509f2119c81b851d0b361e4c75f817f031a03b42db40e5801204cc01c93eb002a1bc404784670a4a6214080816d024e1d74996869d0d1a1dbc0ce82b12fbe50cc3c98e452a5e53941f6818d20d221ec072413380724cb434d85bb002a4fac2c1861d023313e40bf40eda35e5ee200ac039265a1a74346800902da1bc4bf690db002a0b6c49780ed033e06ac0d482b320da073a076c2db265a1a7407688992982247410a40ed81da098cbc282e081db0b6c996869d0d1a1dbc0b680ed0202067409382b329ca28aa076d32d2fda436c07694d50429005600480392fda436ca1983e9265a1a5c34683db0ede4fac15387a70f82160c3788015033e06ac2a981a91fe2073c05e85d90c2a046485086570f1e1e246e684890ba20c04777817b02663b5c5418821053a052433490b907822e342f08b90829340fc8db91511fd646a488391b1231605547bb4133a14242f480f814922023f848cb91992342156424b813282f700542ec952e8293076c4198837278224543ec81490782326462482c7179d052691b8ea506f104660048015033e00e4bf690db265a1a5c3d3876f039e01240d581a91fe21a342a9943307d21a6c34e83db27d60a9c2c18615214240ec75681190c92166ca0994e506361d240fc8bcb1f2a076c4188f5d2b8a105c145828d15e1046681d87930e661d7457f85bf053a21143344015801200e4bf690db002a55f40cd81ce802b00e4996868d2fbe0024bf690db28660fa434b869b27d61b441ed876f02da1e9c2c186f1011e13e408c86570f1e1e249aa801502e606747f88149206e10240c18127053a0c745f9825f0666434486b82e502f61c0476b8a8303161d3c31a88f5276a4c24ac389251751062e3d787b3064218d20bdc921123e227497b863523021d545eb414980721bc4047811908ce4facc428524802b119c00a4119811e002401c97ed21b64cb434b876f02da1e9c37880ed0202046481b859b1456049a08cc039265a1e9c34b80090ede1bc4bf690db011e03b40ce8ff1286606fc16e81010d1a5f7c0b6812703061d743c9859b29ca47dc0728fcb0df60fe41ae908b040a054c0eb40e5a4e2039480640ed88ce4cb434d868d002b073c0768e870a4a0094b8a400980724fac00a8119001242ecb1a872d0e7205240e2817a80130464004801500720a641ed85c10ede4cb434b818b0eba1d6c13394151c6a0a1a133c0390012005414c876f265a1a5c0c5878d0eb61d740b495090f4e54148d1802702320f6c378861527d65fb41f48267035a520c16d80b906122bfc8e68fc922de4d7487643098df23f247ee426780720054004957d27d60a9c0b482992a12009cbf6823b00821dbc996869703161e343d39505023200a4ad68615061a409c81d8f690062099a14cc4b105310bfe861969a8533505488c974882330a6400a816900721e9c3b79433265a54248d1868d0d2e53e4bef875d0232505471a904082331f3c82040158072005408c86f10012) (q (ReplayFast.packedGroup 6 0x174e0018035204e0894ad795cf1d9d0b8631081ab0c42187c0d285d30bfa031c170944d07960fc61f78dab157d0b8631081ad0c3e174c2fe80c70bb61a3c0d287310e721e541f886970d421d1c170956b150e5db41dc8abf07b228ac53c8daa950f000c20487390d421cfc0e481cb05362a1c033936f30e60f641408a0b1ace2354acd8e8b0a8238622e9c621035a176c2e8800308121a7c34785d3034a1cc439c879507e2187c2ef879104ca0eec34b8ac9289a0e341e983cb25c655ac7738aa32a7617d41f68a96959318840d685db0ba2000c204869f0d1e174c0d287310e721e541f8861f0bbe1e4413283bb0d2e1a843a3862b0c5e0b84ab58ac92c520ee455f83d9145601b41b686a2959309943a3833b15465204864937f07120fb2551c7390e7e2a1c4b9898312ee1efc4b742e18e721cc43c8879504ca0b8254bc6a3157d2356001840911a90fc6310861f0e621ce43ca800308121a5c34f868f0e2e2a5ca268325064606942e985d10bb60f4c0d683cb07e217f406383ef15450fc639c87310f223ebc3ca862b0d2e1a3c38b9383274e3b54310861f07e217d4a9d829b163642840018035081236a4268824105462b221f8c0c707e22a8e11383c9157d2a5e39887390f2a1e4434b868f0e2e1884132861f0006102434f85d3035a2a5c5514abf80063dc471695a71d052a8e2ed85d10e721cc43c887952abe000cab183d9286e031c20f82278e721cc43ea8cff19c233dc1138cc2948f000c204862b1d7a3a8c55983470f66366a520c25f066528ae39c86970e621e44abf9886944f627c785400b80160adc70741579d6e055c7234a25808a010c72649e59e72093c12389e52bca3b8a170d88705c1090612382411d8d0a7e14f9534894b55f42524155944a3a7c0aa8e46944b054c0af8e56940f1c14a9041f38d2a07cc11d4a0596025f0458748618f524cc21b9c7ab075e40ba1b6c37306d9166e56f8b23161e0b0c5804535888a113c7c6416382c6166c29a91aa8d8f1dcc2c6945087635ab41d846178a26185a19fc33f21d244c41a29220844b1b1c74e416584820aec0b28225109621824c4c7730b0e15f211dc23b26c91d0634a898886831ba4303871684771d0411d433fa1d20d0419f911481db28140af80ec940b46b40ad90aa8e2b4ef438a823a8ddf15ec396874915410a6e14d86ee93ff115c22891ba93cf4a3473b959c8e5b1cb4399857a93af43c496e85412599269e0018e3f1d1e569c7d44995888a1124963413b828a04ec1c7456da39e0f1c88545638ada158a003d059231e442c8d68007233d1bbe7e186ef02ae42324c3c995130e4b5c22892c0932b114c4ca416382c2058a4cac44d08aa4b224c6c2c12d0d261e2278457258919b660b8c270bca3072160c66d058111fe988847e927324e45ce497d88a6162203ac07700e9152e2a59704858f1b9416349639492310a4afc9251a19257683b913524ee492c0039222928714b42958cd6924324845e9493997020f8c5b8492f925e17942f18d46925f35342f38d76925b24b42f285e3199124b6bc78cca924333141f18c4e90db300c6048ced10da178cc19486d9a12317c67f8d052c422f8a2acc22107c61b6431282e70eca248477b961b10da15641a8477f8ed21db464344358eda1f0a118c77f2e1e587421a82308e4b10a45a2472387c609ac23a87a1125a1c8c39292ef265d24b623a87a1251e5cd4473872120fd24965f183e318bd248637083e305ce507cbb2491f8a361b0c25e49198d762e2a485c6e111c5242636988e2908b329c6528bd118962114c2748efa89a4d3c2c19726832b188c0ca48e38eca178c9a848bda78e3432083c1d5020e074a337c75d117908b63b8866f045a5872460c5e30f7d22f61fb8794913f059ca7d489994e21e4244bc7d519d521e63b287691a0d21de1ef8c56827308bc333945316c225641c4813912be05c243ac6572e3921161109868907b170430d482b8faa33d2413c62307f12086296812a901f09ac3ec47e7a5c228323ecc47526f25f521b9d68106e51f363aa80ce8f9310a406047c79d2652c23dbc529299119963b682eb281116b622a86651182142a1cac3e1072a16b23d8c0cd09491ebe0e9833b039d12860ac84a08f4b1a9c0fc44f58c461d5427a474f8056590a38fcf491c1e3cd473789d7000f036400344f78d2e04bc27b47018d261a6c38846ff8e7a1e4a37ec7330e761e4a26dc4db28b11bdea8194d88ddf0a6c7e190a88dd7000c2048f78821f043c3db46d599da324c1df8c1a8d9b2b5459383c315e500e612f803883df07bcc3f428b851639c437e45cd8b9a2b3a364c667154d1a8e6d58b288cd31dd42b046618e6a0dba32ac6d524cd0cbe3c5832e8c9308240fc460b95e62c9c1df8b0e8b9b2b4c1de83c3162916c6a8e879681ab413c06a8fe282c7055c0b191028b37057c0a9912c81af037406b8fc08ae347448e1456f8ee226022b3c7750add15863ae95188a7f03c48be453582aa442228fc7510e9e1d4c61945199a8614645fb451d84160cca1b1c6bd06c514666ae8c71149235ba28bc0b501e914061e18adc89c7188c3d182e92d1e4bca270c1811bf9134e5c784d1972a104c5c544c1a21647142aa91ce89771e8c6f644af85da0e14a2487752eb912b60938a9089572e3c1e08c9087ef0e341fb44a98ce6) (ReplayFast.packedGroup 6 0x276c0ad80030812456c34b868f0e2e107a113c0031502292c2098aae82fb056c34b868f0e2e5f7c002878f159255bc6b580030812456c8fb80ed9d7a3d1c71f8edf01da003c16881e082b706ac002861502fa1ce4398815b0f2507260ac815f1c51056e0be8005032606940ad41938d2e1a3c31595eb04be1c5cc3c415b82b605f4002987d08d6000c20487390d2e1a7c3a2862b0c5a1cc42c685970c1e3d94bfa83312ab616fc23180c70e8e0cdc001959d125a27d20adc17d0d2e1a3c38b824701b605f40c980050e721a5c34f87450c5618b42c6860f1eca5fd42df8149018e38bc0e48003006a3b047a48e4102b60a8a0bec1a5000a1854002878f0d2e1a3c388813f0e721a7c3a2862b0c5a16343078f652fea05242df80c71daa05f40e4c92f0bb61f545e6417d800600d47608fa31f723904770800f0df212820abd8a51c5d050e0018ebd1f3e3a3cbc68dd8827f1ce43a2873f0e6209741918f2a825f121cc2b4111868e2acc6b440df801e3a7406f8db481cf18bca4c40db801e3acc0738e9c80a30724a4540058e721cc43ca800502fa044406d86a10d1e0674ad8819b0006102434f8005033e12fc27582dd0c5618bc0b596b5070a555c5558051025e08fc0ab87bd2b5e0e2c39c87470e621e4468d861b27062d8408e8873027e21ec2fe83b1048104fe0c685ef0be20fbc3518f711cb615547b541118d42001439c87310f22208c3478143022206dc56482af04ca346c31593830a4601b402a8a850b2208fc76a861b255a2a8c06d822707b20e341c283f71d7e04fc19485fd0483070c56780c7048236ac789422787520e3a0a1c0050e721cc43c882651a3618ac9c1852300da014402a88230d1e2a142c8851b01b6044430d92ad0d4214fc0d082ad2b0a579418083f7023a04fc0a185fd10f621ca0a1c00308121d1c063954528c636acacf8e2d1f4e3a9a09fc003081206342f785f107de1a8cacf8a0a8223036c00287390d1e18ac39886110bb2176c0d181a50f22346c411826527062a142918591096601b40a18111023b000c5218a7308262a32088c0550e721cc43c8862f208e615c0018815027e3a8c46c8f5a81b71ce43988795000a036c0b587390d1e18ac39887911a36208c1329383150a148c5b0859100da044408e8611036a0c94bb8411d8092207c0a181cf12e9044639c87310f22099441195b102d61a8434781a7055a047206dc7390e621e5400286970d4204441c280db03624dcc308932d07e1036e088838b071a001406d81b307a6047607887390c561cc43c88d1b2706146c87240db8d424dcc34b87470c2206b499680db264104463a280050e721d1c347862b0c5e1cc4ab4811d036218442ed87911a36208c1329383150a148c2c884b300da3b5411f80550222050c1708049290e555c11385d285c329fc3d78974823b001407895690e8a1ce435087470d1e18ac39887911a36208c132938300da2a1428d81110b22047476a88e1047e0b8430881ad039e0edc46a82ad0b990b864d38f3110f60734188822706b23eba11fc5350005001639c8731000a1e5208fc00308123acc6da81191d5e15ac6f440b180061024b908f571b8637e42b58f52800b0014058819f0c4102c617084f12e5e0014001840922be56c40b587390c5618bc39887910c3e099451383850246555c26a81570e721cc43c886a10e8e0edc8428abf00061a5c3478055144a154c515823f023e078405884d1106e4b8c48a86f12ad61f7477383c113d629fa515c055157e28aa513d5b11ef6055c5134a2b800600d43f88ecf1eba3acc73a96551b69289e3508747076e421404785538006102475197211b8653b474044f1b0a6001226acec921b50c4602a8157159d08fe74a823f1d2d047e001803503c23b3c41993f91caa3b7411f8efc8163000c01a81e11d9e20c41208f5d1b7e3c8c26a8e7e800b398c17080b1150e2afc54b8aa30c5e099430f8621035e17440f0883110664fe400295852bca615c180838d15560a045158a5f023e38ec71983111c29047e4098003081252ec6b3811e800b001434785530e8e4c8484284f1011d001655f80031eb63d5c6e180051c5513c634b86a10d1e06042a68049009e019c40f956f09e21c5c30693e526dd02c60588e6293e30fd4a01413f8e8e4c84350868f055a023a06dd5e507e102c631081a305c223543a3862f01b6520c99086a1076e1a3c2a9808f0162254c39c873113e229ac705936f027e182a4a9c9eb13960efc51848d580063d6c71595a71d01036e35082e10e8e0edc30f869701b657941f885fd07da58a22e9caa3000600d49e28ecf11b63adc46a8e54844f174c00140db8d421a3c17082ad0e8e4c8434b83b70c3e195c11380c70bfa58a41ed80da844f1a5c34787172abe09943a382e126461a8415686210e8a000c39c873f0e6217642e8949306aa089c2e9c24112a63ca2113c2650d2e1a3c38b955f310e297c76a8697204e1a3c38b82e10aa6188430f8aa300062afc01a82270ba63b3c46a8bf4848f289cc4f82471d95055e72e8156959f000c01a8ecf278a3adc75e88db24992a1e55f80031d6e3acc5438e1a959318bcac283d330ad2afe001844d089e3e6a1f8c3f1018d0e3e1e5881500d2019c1c743a98e721d1c40a83a91b812a8eae795dc952f000c0078edb1d6e3acc543c0051b69)))) (q (q (ReplayFast.packedGroup 6 0x4c84a41800500de000c204869f0d1e0be2037c0050c2a00143c786970d1e1c4400880550c560e1439887b900061ce42c68f65018e174420f87d512be21b467b405580221a3c39880050f72003c130878f02de000c204869f2b860154037954d22b6358423384411daa10ac055406f80aa003c0088c1100aa003cae180110d1e1cc400287b904c21e3c0b7908501de358476a842b00de119c22080ab80da221c0be8a4680df003c00895c300de4212050c0ef21c901560028615014200143c78055001d002e002800f04c205bc6b087390d3e1d14398858d0b2a183c538833100da05242df81cf001625c2050c00f0022570c84280050c2a01be007868f000a09843c786970e224dea02ac68f0d2e1c4416d400f80221ce43a38731001e01bc050805506661e4c317812e80ab0044050800f00061024037915b226603c400284670d1e1ef439c86a10e8e1cc43c99585055a091c055816d03363afc1db8727011e15cc7518f3b1d023bb402a89691cb102ae00195c1139627246128c1f183215346a484111d4608fc71540a1801e000c204806f22b644cc078800508ce1a5c347862b02de1e3c220871301420e2c1fb8a29143e288c6be86592b4226aa050c005001e000c204806f0882028489986a10d1e0044ab482ad0e4e15cc51280550e8e066c1db878f1e721ef401a862b0c5a1634bfa842b148e3b3c04781531cb10286ab480050f1e003c001840900de456c2208f3900221a3c3de86970d3e1d14315862d0b1a143430997f50b6e4cb476a842b148e031c11f82e080df1764007404780063edc76f8eb51bb1003e0238731001e1a3c00280110f721a7c3a2858d00de028430985b70d1e1a5c3898003083e47dc8ed40a1801e1a3c34b87130006276c20f406f8d1e1a5c38987390d3e1d140cf860f0c2a3d940a485bf01b6276c063892f03523d8c79a8e911bb63a14145400f800a004434787310f72011c3c7806f0d3e1d14315862d0b1a5fd405086130b6e47dc75e800f1e5d028634b868f0c56036c38b80ed30f255bcc3d825f1ad638bc8fb80a080df000c35087470d1e18bc0cf83b703520ac4c2b8333011e3b347878dc30512134a023c0ab000a1ce439880470f2605bc34786970e2601bc23380110d3e1a842c68613036606dc29f8935055a13dc12e8d7c8157001430a806e808f004400280030e8e1e3c9a09585008d01be00880ab0d2e1a3c38b806f13b606dc11387390e621e4c002862b0c5a1634bfa8ed501be097407380b514f5037e315862d2fea1a5c347871713b6089c6b58003081256fc06d87310f721a8431782ad152201dc11a8f39148e090409f84951c6e150cb0b40ab80de276c39c87310f261a5c3478717000a000c01a862b0c5e18b42c6860f1eca5fd41138c370292031c76a892f05c23e8c79a8fb91d8205644f2904480df004400280030e8e1e3c9a08193008f5704ace4011800610240ad8011008e01ba050cebd1dbe3d347a3406f800a00440b680ab0e721cc4037882300e24754bb8406f802200140ce816d0e721cc4055859506621a8406f869f014215cc0ad8f310d1e5f7c315862d0b1a5fd408f91f700de050a076c003088a11347c440118156056c002800308121ce4398801122ee44cc41187930a362402008c15b0c5618b4002858d2fea02ac0ab988100061ce434b868f0e62165c2ca801101da10ac388879301e601c4309844104c201b408e888700aa153c0be83171c3505f602a8003006a3b3c0ac81531c2903b600886f1000a02ac06f815b0b2e1ce43988595066218ac316858d2fea055cc408003006a1e3c411811f1f7607240f082a3106220d402f8f5d117e03b4249850b1ba204d47024011800a02ac2cb87390e621654198858d00221a7c30984f7052d004605580050b2a18ac8ec80df02b606c42cb87390e620cc434797df0c5a1634bfa81573102187408f81bf1f760044088c22700024252008cd6b00221834000817d000600d476f8e3f09423eda06fc5950b2e1ce439882a11f2e0064b4d4047834e44ca007c0030c5618b4bfa8f91088a011c00780350f1e3d1c0af8e208157056c315862d000a1634bfa8003006a102439c86a10d1e1cc4088822508561e4c8ea8ed5034e1104ad88f7b01be0abc79c8b091d9e054c7368db11ce6394c72580ab1c990896002815b0d1e5f7c088819d1e6218ac316858d2fea000c204869f0f1e08940d384bf23ed089600180351d7a3d1c7c88f2f008e111444d417d892604fe68f8d2b1a750446002815b0c5618b42c697f50006102439c86970d3e1d14398817d0c2616dc99680c7044a1e4c09f842b1daa110479c824105a214341708543022208fe0018035047d0b8634786970e2638947218e410df624ba168c15b0c5618b4002858d2fea089421587390e621e4c76a817d08823ce4120868f0c261a7c3a285b72fbe47da120c003006a3af471f823f801e4332112c697000a05f4309932d018e056c34797df0d3e1d142db85950b2e163439c87310f1e2b2407682252f7619cc20b8a8512b2012caf1811d0e3e179c2f18a60844b2b241238747066e184c315862d2fea000c204862f2ade61ec71782410a1a1c9c016900501ee08fc70d9567044a150c5de423f801e072411f42418d3e1d142db91f6847f000c01a8ecf03c211144188e331026150caf6417d82fa) (q (ReplayFast.packedGroup 6 0x11cc33442c58bbe17ec1cd425997ca1b5c0c098512c9209a434e86a715820b149d8862c828704b42ec85c1028609646858cdf18ba36ac66086bb0a561d9cb9a8be119a2326c3708def0bf64e144718c230c3e225c288832884b3050c2e885db1c7a04b42ec85c11a16072466087510a5606045f08c5d0dc20f8c3b3973511c64d4466888970bbe30fc611867d1a064eb4a2d843704b2139e9f7813b0b0906e629587bf1c0e4b7c1e081b887371abc67187bf13d2345a0a1c5d10bb638f409685d90b82050c3ea8ce3198a31841cd8be513521abc66a8c9f09fa09cc273439b8ea20fbc35785fb270a187c2888be50642327c17582731bde57241cd8c2702e60eec337832907ee074427bc73d21b64d020a1c7d50bb233140a185c10bb617642e8812d09ee38f43478be50bd2177c30f98150ba2176c71e85e90bbe26a40c086af19aa309c27e85e119de1dcc33f83cf28c61bbc39a81f30276099410e45e98bd2246a347c9a90d5e6144134862d99aa13f4273c1951a01050e09684f70bf64e1430f862d18c217ec30f84f9270a53643a8852b03021abc2e885db1c7a17645f286d7184e19fc7ce946307b61cd439e81f30cfa1e4413287af1a0e063c27381428cff11cc2e08ac1173a09aca1085bf127e06ac457898b18763c9c2a08e228c5b144417783cb07ee4d041998797024a097c75c44f78faa338a249c6250fb104b6096835b8ba22c7a096c12d028f176c593412d8c5a2c942ec85db028e50dc09685f51f1e1a74346861f27d61de43d38a0106b61e5c2c29885092504b658d8751289a04b430584f6828f051c58d8b170cfe4fac2ef891b11ce14ec4579805164119fe78284f1964613c458c8b1d26fa249cb814533908a32620a3cf050ede17d49f5861f14025ed40a385330052119233ec2e70f8e2dba335c771101519a627c8cd50a2a144453c87970cae033c680462f8fde3682316c5db052918ae5078da08bd3239c457853b300a34022e9c3e326a116fea1083c3127e3c3447c4591a8ea15341358b84816314ac05893508ae71b64471456b8d6e1afc5ca45698d621afc5cc4563a89a307a2b0c5df2f61154e2fc861e8a9f177c2f2861f0a262cea2a6c6250dba224229ac5290869025e04b90048a1703cc37b44f796322c74be88b1689e32c8c580822115bd13ae62b822117b513a63b487c889cb0adc59f44e38c4a09cc82f4003800621821b9c00306e5137600194e889b7000c50344d98006158a26ac003113d0cbe001832e89a7000c334449d80061272268c0030ac10dc60018370897f000cb2244b3800653ea1b2c00306c91286001866a892f000c6e6433580060cd2249c00309b1121e001938088c7000c9c4409d80060272226c0031dd111260019614812b000c04a444580061372220c00309d110ae001954a882f000ca2e4411800654121f8c0032a010ea60018a4c871f000c9aa437f800615a21aac003266d0d36001933c868f000c354433980061d2a194c7730cdd0c8e35e86bb17450c5e670973b19a50c465a6973b16850c1643e82210cae371c1a642fb99e20dfc67942f996762b5c5828ae30dbe1af439142e18d86514a168c3bf07290a8e2f4850885431a5434e8710852f2f6c1f18c56852b2ca4145cb250faa2c9a133d8092fa9056600186c5266e26040ac802b0046122a048c0030f4e0242131cb1d16422c7c2728b1684930efcb8e42478dc241aa063c6c504f2031a120cb550bc62d7211fcd6f23ae366a11dc743197908d6506906b0dc22fea113c94708e65e62112c72511cd08165af8b57161a2ce45b48aed309a4bd20f9c73514a506fe59c81bf169d07be67181c999c21f5466f41bf96ca5c745b5414d80061e2c0a64193998a05f666187d51981003e226800e82b74d7c11d4159a6be1c520abc4db09dd05563ab84e282931d2417d4143a7725bda09fd4db03e502ce36280b2825f1d943bf4123852a07ba08fc75504cd047612b835482232c0c7df40ed8bda4122073c1531151037e3ab830481b7170c10240c78f5632b2058c67f0cf902ae3a88dc880df11243fb40478bc23c9201fc4491de900463aa8e08801f125c07096511ec2142a005c0f308ce2b0a002c3c10671000e008800f0c5e002c3a3803f0666520c39c87310f26208c375804700ce0194131800508d6000caec934c80ab073c4b6403f808e001400d9683001e570c00580112b82011c00787390e62002c3c98823000a01240df89cd0c562744ae1804b02aa013c01f80030b1a273c2148f3f1f123b6475782491ffd011e00787390e62002c3c9826310460014235987d00221a3c3dc86970e8e18ac316858d0b2e5fd420b9401081e3e5c19980b10a9a023a005c0050f1e0154ad8816f008e1cc439c800f00e20984008800b0d1e1ee46be800308121a5c34f87450b1a184c2db932d09ee031c5058a1f1462285c49685c51c2d011e002878f0d2e1a3c388800b000610248ad80552b62004439887b902de003c39c862b0c5a16342ca97f50662011c0888f96808f000c204915b0d1e1cc43dc90850162011c3d984931985002e00286150d4200443a3800500aa067c1db95b10d1e1cc43dc816f001e1ce434b862b0c5a16342ca8f652fea0cc4063800b0352019484280b114fe048c04740558022003c3a3862f00aa4c84a4181b7001e18bc008874700aa) (ReplayFast.packedGroup 6 0x10de2e0839999ae14b43b28c53198e5fa45eb4247825a02cc40e85d10bb638f42ec85c119c6091c27c8323032b33145ce8be519aa340413586e30329091e30f82058bbe1402059c5d1163e02cc09685d90b82081430f8513165214cc58d42058ba217642e085df0c221a8c12386c528a6081458d852b0732138c48d87ed129a283459143998bbe17cc1c98c090cae2c5c9a887ef0dc22f72102c6c528a6177c5a782050c1a2ce4362945308e6246c3df834f11ce0eec32b8711043a1a743ae96932f6e32ba102c5df0be60e4c32b8204869f246c3f788e71b3a30043be8c84848f18441cc85c10bb21744351834f048e14ac21b84e30bbe176c42f87be886f122435185df0de217cc58b8c090d761efc9a886e1086d091e2ef82470be616ba1a7c5df06462d3c59c834f0f7d0d6e2498bec856732ec5c98c1d099e33c2059c35b025a02cc159462d8b2216bc2b9cc090a565cd46678cc90ae6138a2d7d83f076a32da2c8cb4f07fe14061e28cc485670fd4159861f0a2617642e08b290a0214ce29985e5163114ce29593d325d6239c45785330a9b2484271453389f2142e61d8413164114062a78246816702cc1ad439989be199c42a875d0e320e643cb44e7ad3e4dba271cc4f303232d2247c75d10150f163df86bb069f246c47388af173a0d3c68043b5928633743f392f08167184409680b309be199ca2988550eba1c643cb86c507335a7cb2540b387ea18442ef812d0ba2176c71e85d90b8202cc1598247162e0be61fa83910de21efc1cc83bb078a138c24742b38d8a09e41e79463076a07ccae981a30565091e17c8ce2816712241fa86110bbe0e4409685d10bb638f437885d90be602cc58d824707960f12123c52b048e2b8459c8c09109a1b848358947189e32f45168c14848f1efc1cc824709c7140449c43c5aaa65104a1f819f0e8261fc2d743998f7e1aec3a883c5073102ce0599462892731ac69c867d1859123e3a884730d76246c3df88e70fda253424783c50dc228349a887210ece23e41358b82891f246c3f6894d0732283457342478ea21aec48d87bf0fda253421b8247078b246c47388af0fda2394239852b0fb6254444483c517660d3c6ce43c58a9a164413583c4886f246c3f6894d073241ac5068683137213b45ff43999236239c4578c0116e60d3e20997672ff10c5e135848e844b1cd439e8790825b04b40859801028717442ed814319ee050c2ec85d10bfa3c143e793eb265a50cc36783db0f3a32ec67a8c9518ae2f6c6658cf30d7609cc23893a30df6138a0a1c1430bb2176c2e08d090bfa4cb436793eb1e0a1f3c3d08ce11986327462f8be319a64f4c682852b0d6209cc175862509c61f6421b865719da1d3410e41438bb2050c2fe8f050f9e4fac9968d130d9e06e666086bb0f42326c62e8cdf17c2340c175852b0ea2139a0a1c5d90bfa17043e78143196e14ac3a886af1e0a4fac36887a1189e32345e98cbf27a614ca0a1c5fd028617f49f5861f140213e4094943307b64fac78286d108e61abc3d081b90a561d44112834f04e60c5c0ca8c5905d610dc67d434f8ea214ac23987a117922f7c17586250ed65acc1cc8aa4844b2f3c6248c9904421dac33e8c0d0eba256c10e83750cae0d3c9ee887c8373331c6488c5317ae3374175827304421dacb66887106a1050e0a186af1e0a4fac3688cb90f4232345e98cbf196a09cc24941439e0a4fac30f8a3509f2142c0a187510a561b4423986af0f4208940dc8c5517b233a4299c2eb09cf09cc21bc6252f8906e63a8852b0da211cc35787a1037209cc18b85e12fa21f6496f8f3325da0f0431481651e010c5e3d08ccf18a218943b582eb304106e65ea85e10371089623986af0f42323c64c8c9318925c0c2f0876b0449050e239853319ae1abc3d08bd719ba331c13985e125d9042e0a1810b058b17440c7c5db19ed042e0a185db1a12139c2ed85d902fa17042ed85d9025a050c162810b09ce063c0e4420d841a0cca0c7c6b108e632745f1940d121233b42fb81450af2109c0c78d05086e0c5c66988e70bca215a0c7c6250e5205cc0c7861e89cf050c2ed8d0c8217176c0a185d91a1a05f42ed8143058a170468681c90a564f1c085822d98be6064669410b8bb6050c162812d0ba238f468681c9045a4f1c29585f71bc24e1462f8be30a220ca4612810b0eb219f4682422da78e08b2162c1430ba2176c67b81430bb6342409681810286176c2ec82c530e60dec9d9826904f20eec76b84e702fa072476b8b9b184a264c67f44e79aea34fc6238bb713263682162c5db0bb2050c686817d0b82176c09681430ba238f468681c9058a17dc295818112be317c5f18c3f0ece3094b9a87590cfa334c0858d04858b257c116c90919d9042e0858437045a139a0a1c5d102860b144158d968bd3174441543c987c22f6a162c1430ba21f5467c41438bb2176c2e08143058a17a4685817d0d7607243a8944d1936308c17483bf17c20f24bbb418f831e073a2f4c7d50bb233140a182c50b82338c3a886af193e2f94a2682732f6e0e6e3da893f114a3402162c143025a17642ed818130e60dec2bf93b304d209e41dd82c5073605f444b85858a3e10ba1cdcd731a7a31145608bb51326367a162c7d5028604b42ec818127660eecc3a83e50b820b140e9861f200a130c6718751198a))) (q (ReplayFast.packedGroup 6 0x5c72191c5d90ba20c5c30f84f90b820c8c194c5e5125a24cc58c43238a564f4c2d188e70fda22bc4a085af0776361435d835b093e0efcace43179a920d8c15987d3196a19a460b423b864633e2113c5d1289a08ec66c8ce30bbe17642e082d105ea0c241e7937f280605cc1ed8cdd196e089c506430999b6306466e8cb7171e2f5c36c831685a3306466e8c9117ae1d8c168428f99b630645048c91051e2e3a11dd44d0a3e18442ef85d10bb638f42ec85c1061208ec17a83290a021b141e7937f1bae05cc0fd8cc5135a3402194c2f50a3e18442ef85d10bb2170419486c5079e4dfc6eb940302e607ec1ed85a50fda25345068cbf135a33ea194c2f50bbe0d8c194834f87760d3c5c583c318290d3e1b1847312361fb44a6834f0c4a1b64506889107b660b21a7cc2119f6133c5cb423b8bbe08ecc4c83238f7e331211dc34f0bbe0e643df832304750e666c2860b0bbe246c3f6894d07761b1440e85f70daa21e41ad83bf1b1a2ee21adcc8f01b6325a1a7c5df06c63524194c7b5064724dc9da92eb0bbe4f4c48285fb04c50c26a2685df0ba217642e0832306120bd415986c5079e375ca0181fb07b633e46798cf119765b2c506430986122d7a191d44d0bbe17442ec85c1064661cc13c82b2864733e4184cc95058a0f2417d42c5877e307208fc12d01660b140a3811f016617442ec85db0c3e17f45a685df0eba1dbc5ae8305966e202c5b14147823e1d7409684df025a02cc0a382c58c22540a11ac6c506a9051e059812d0c3e17f411697ad0ba22c6c2788b1e823f047c09680b30ede5f0c0a3422d8a26154a102c53316e9056660e83c3172504fe2e6839e823f04b405997ad0ba217643b78f052a065f0c308851f1636047c403876f0dce0fb409f84f0823f315c40383db0ede1b9c1f6811f027f199c0ac879709ce1c6208fc79d16a22bdc5ac8ae50a5219f2059c5db016604fc5b585db0ba202cc09f8d990bb238f409685c1045a1d7469f8d7509be20746ad811f12365f542ef8d8b040a187a08fc75d09be36946ba852b191634fc47388e5115e231c11a8cb303020f2c08f8da0846b2394175941f0eaa3682116c5db016604fc6ba8c470eb217446cc852b0bb234fc71e812d0b8220746ad822d115a239448d85df0c3e13e4315422d988e322ca3a8da50cce215426f87972c96163c6d084351b1504fe05985db027e3382102c21d0a46164c6b1413f8bb602cc59385c10bb604b4059813f103a2494295822c827f02cc162412f8ece1b842e940b3860a338c09f83210bb204b40598205027e0fbc1828235103a1704097861f09f2148c290973306120eecc4c83290cde0fdc27b43098612328c68b8bed1a6a1c741fc43098d7650ac49f88af1876104c6578c011aaa1c744fd412f8d8a17442ed8e3d0bb217042ef86110bee514c09783d3198a2de436284730d76246c1a788e70cae1c4434e86cf2d2623e4a948cae825f0c24c4c86770f7e04bc6924305846a176409680b3027e17442e08dab060a32dc35d832317ae324401e8c18860b04fc2ec812d016608146d583ef046a1b1440e85d10b820d6c30f85230a425ccc182866f07ee0f4c19484f6860b20741f7861f0a465ccc6d597291ef60c142f28c8f199a1ad4336803d17a90d6e2e0861128a60d6a11ac5d119f2176409680b3040a04fc2e883990eba137c66c8cf1048e0fbc64a8a3518ae0bac65d8cf3046a104c275972924490e662e085d1027e17641238c9506761aec35a8d2686772f6c01e8c1c860b4ad4953854121c108d612386c50c3e3784a2985df046a252c4a48c5727b621bc5ed830519e50c8e3ae84df103a124c30f85230a420ca449683b4848f21dc64a4205827e02cc09685d10bb617642e082470676338c2ec85c10bb604b4059813f0ba2091c19d8323103a38f4102861f09f2065219dc81d1b560cec65b84370eba137c249861f0a4614841cc44938bbe17dc1da443799222e3c629851f0a090cee6d5881d06761d7426f835b0c3e148c29083290ae50d6e2fb857286771d442958dab1a92138c35d87d30a0631442828c8e848f33e466c8c950ea2315c2828b92827f04b4059881d0ba2060409f82471f3a1b141e7965726fe0f6c39a873d03e6137c3c891550cae527419d957d039e177c2fb8cf9046a252c9ed829798ae2f6c43e8cf2848f04fc09680b3103a17442ed8e3d0bb233e40c0829719b232ec5c98bdb199633c423884cf306a30744a58c3f2f16339209fc12d0166060440e85d10bb638f42ec85c1027e3e7436283cf2cae4dfc1ed873505ca1cf40f984df0f220dd48aa8657293a147c19d957d039e177c2fb82470ae60ed45f38c631a1e34645248d1c848f091c295834f06b5091e6398bf9284a35c209fc12d016620742e885d90b82091c21b84f90c22148c29083990a5615341cc852b03021aec249892d027e381c3df83db01460eecb8c974103a1124e3b98329092617943368669971a133c66644938d7614ac70387bf01460eecba086ee827f24b42b987bf09be21541dd8735027e0eda1ccc3990652336c65b8b8f198e2f5c60c86df062d10de123812d016620742e885db1c7a17642e0861f1bc2177c24984368b5f1efc11d449383024f4c97588e70fda250424983db12725c64a108533982e2ee4c1a8c1e892714ac27185730f7e137ca2983bb1be9) (q (ReplayFast.packedGroup 6 0x165c77380a10c0e1744c398227052e003c3d686cc801f41e4810929d252a0214007413f8072199c06480f528a61b1435587190dca2154722851f0e6e17042e881470f2e187ca48835f1a9261143da813f103a17dc11b81cc827f177c1478159056617cc09f41599a92098a0a3c5d10072199c06480f50e32514c36286e51c8a08bc39b87e10f5a1704307858d0b2a165c77380a10c0e0564b218029024e08dc0d740f58c2a148c2908a790f2d032601c88550fc2199c3b881470c1e18542c694530e321b14283984526ca181c3a740398bb206542ca85970072018c064840f034a183c07a83e50302074a07ac1950b2a00e40648597081e183c30a858d00c6069411685d101e906963ba80eb066261140df81c514f2198207ac40f0f5a17040ac80f5034a06fc0e9823782e60d8c6a4851f0f6a24dc9da828f0566250c9e985a8834b03d4a8183db06c6352428f87b5126e4c249da893f0f3a1eb4281828f05664f4c9758205125a545c64f40f580ba391426980f52891056602e81ab07b20bb41c28e4509a60cdc07ac7050e163a6409183468193065403180390c2a1d042ec9873032a183c30a85970072018c38c8673080a358c165878f0cae1d043ba95030ba2032436280b50a2e5d1415783d3063a52f41b781c5292d03263d685c106c6032404c80f51a92147c3da8159051d03d6a6689c5289103263ba87ad0b820f6c06480f51a920b140acc31705a103d62579465038a06a407a40c983560f640d682ed066e03d418e81c506dd018e01c81950c1e540c2cb85950b1a185402e85d90ba2018c2078237034a0f6c0ac86e9045a0ea40758693019243e4c1d41a585ea1dd414e81a512ae0954ba1429d85ea1dd402e985507720db434a869d097e1e243884159844e170414b829d054e05643ce894327a6168c47387ed040a25341e18b9d141a2e5a153c22704c50a763ba875d097e12ba14bc2270776098a11bc40f2a0601743d683f301d235240df83d9045a0a9c113929d253641e42648b18845b1ba424041bf8eea03ac198984514f21cd41b540e98eea1d7425f934e813306ac73240638eea017438c87890f1e12fc03182f5082e0dbc70f86c880c71dd402e87190f1212fc3c786732a060fcc2b34039832a183ca8185970b2a163430a85830b8200e42ec85d101d2103c0df818106c60264374848509024324380839330761a5421e806330a200a40e8851f024e0f6c0d783bb0f6a24fc49e853b045a0a5c1b1851f0f6a24dc97393b518120bec18494690f8908b61168d0119c633145ce821f184d08b6463851f0f3a0c24159852b0a8a178cace8c5528ea33a204cc1810b2e163411683db2f92041cb7e80992fb908b60c085970b1a0d8c11b81cf2dfa436c010829d2d36147c116423786c6060404c957d01d66144066851f0042049c116c1af07761ed449e822d046e0a5e11d8ce2846f0bec2b98308845b147c3ce892d0cda25146a28c611af651d20dfc1bf0dd2120407590c901921c0401297f5307506fea8182270f3a170458f862d0b222c6c17c884c81d317442ec8039032a183ca8185970b2a163430a805d0b821c643a084050cae19cc3c487831ac612cc0df818130a20b2c0e881cf092e147c07481af07760e941e783f106c6149c3da893f126e4f6c9da829727a6168c49682d11a8906fe0ca86150e321e2402e85970b1a1e0c2e885d92a3a1e3c20280390c1e540c2ca822d15720d04c1d94931d860bbc5228497037e069411b89391e06106211bc3f50f5a1b344f341bf835e0eec0df422daa06075658c8adf16022c8c58e8a491651011e214804680b712cc0e74039832a183ca8185970b2a163430a85d90ba200e420783ef03aa1c0411686e900b660ec2798485087a018c0758ee7004a00a412d80c9056e5a543428073033e0694a888236856f0fbc3d6875d0f1a049c1ec82379a920c8442e8e77203a30aa116c3ef0b2e1634153822d07de42bc35182271b962c62113c22707fd0756a8183ef059201743c48783219212cc0ea885b0b3500e62e885d9032a183ca8185970b1a185402e8719080a19cc3c4878f0f06358c259823700722ae4165885b037f3c0c13140398e820fbc38c8657037e0c847a7951d056e07440cf80391cc235244f342b78f5a2c0442f833e837f1eb41dd81a503a2098c0df8227844e139211bcf5f046e00ac013853907e108b608397c901d65734b7e422787fe0adc2f18b3c832b170408f944d0bb2174428f81952f5a5cb448b822d2a06201c30883db044e0eb2162ccdb183232441a98bd6827f1eb409f4227900e0f6c48b944d044e325467886b50675089ea8185df122e1b9ca26852b27a6168c47388eb0fda4f6c9ef8941044e195c38886ab0d8a35243da4227900e0f6ca8185df122e5cb4a26909115be515c2b187ef1829065608f85d9289a089c30f84f90a26148c2908a7903e61e5c2c3870f058a068c1918ce306c61e742e081948647187c38781a30bb20c2430f870f0a26068c2e885d905660ca419141a384f20f3c0d143238f3a170429593d30b461fb44a085af07760d3c13c81a3a6fe068cba242c5844e1e5c2ec944d058a6264671865705a33404b8e8cc4858b187c3cb87090b0e144c2e8944d058a336430f85870a26513416885e30bca153c4998d40858b195c2e885d9064633c465d8c95058a) (ReplayFast.packedGroup 6 0x1742c5851b05c2044432b86730ce20a7c153829d01564d242cb85830d8602e42ec80b72d7e0cacbcf962d06c25df400f8539096e177c1f8846f05ca38f40c581a50256298c4ef8a6514c2296c52e8755104104ae1b186e302562a3c53e8aad153e26642e28623101d04ae1138a8b151a278453987550a5604aa113c6250dc624ec214890311a628542948996834b26dc4dd89af136626c43aa81a481571764bec82a70222146c3618597015611f405b836081570a9c0888673015602dc53840ab853a162c088858d0a360b8402e801f003611e44c18539044e0fc4172897112f625cc4bb89750c4a1da4055429d8dce5eec15381110ce603bc14e429f853e0a9e2ec88f0853f1dd4088851b0d86162c02e829f0096007c00d804d017217649a4977d0f1e1e24b45836906de12dc17a82ed092e0f64bcd8254853f0444339851b016e176453d429d81720b62148c0ef053d044628d87010bb21b0c25b86210222007cb45418b952a26f45668a6d157a29244f14111af02146c38085d9123e03bc31085970b2a42742c6861d0d8612dc5388ac3084200a408887751ba61cd4a4b857506dd0446bc0851b0bb218842cb8595081e1c0448f86c3096e03bc538825b084200ac0148ac30dfa08f484e858d0c3a0b842878f7308121c44367869d277e12242c586f12dfa0a9c65081110eba61447cb84a503425442088d57d0082177c051812702a20ac41ed83ef05660a741dd8111058a0d8c0c58291056e30746138c170fa6306215bc2e7055208041a291df23c641148b9429197262e3c5c687d31739062e6808cfb17ba339c5248ccc8223054471e82b7058a0d8c0888c1d182e27a460c411182a20b24173818b03b6044441a88370c8624543ed8c0920d6252c4a486a510de0d441488bd917ba14d45eb4291857e08841488b96858b38f41628cff19da33845f18d051a1a1d546b28558858b30e46238bc712c630ba15bd103225e411489542b1839a0ac40c081a10642023c89842b38bbe0fbc14e83bb18be0d8c1598c5318a21f4c62b42b398e631b44f48c7e856307340c081a10642023c9398e77244222d486c42a784b618341fa93d527e60c840cd81a1201e023c19f8e7715dd0a769ea860d30a2060409381b2852f0d2477d9610851f13441768bee84c7094c12cc11f0c350956b1885b50365056612a815884a7163400042379c1612fa118c04b1c7108be3b98486835706ac19b420da5224dc4507414583a6073c0a283ee8393436c0d840e59972039465b8c4f0eb614a42ed87e9281e0eec1e88cbd171613d464640e5997206fc07297e71981039665b8c8d0eea1d943cf85290eb6176c3f4940f07760f5465e80e517163054311875518e90716b87804f046106fe1e887e880b70024bda805a8287050c98a41b98bfa50ca0d6c1830c01069631287690f6e24ea0cac2f1041905667bf8dba828f103c3628279079e58cc158825f1e0d04fe5f18be50faa2f82074cc9507822e4a064c6bd12310316c258c9e817b11ac380966681331704007812d0b06163405e8039300217642e8809905ea06041bd987327764dfc13483bb173e147c3da893f018a1eb43ea8cc503de340445282b2818b17042ec8b9f0f6a24f446380c51ae6362469e87f31b3d03162ec87ad0bd2225c217817c81331eb42c698010b0602643ea8cc503de327c67c8d7b018a0eecc4c944903f6004468040c597ca09cc3a886af073502665f08c9b19d6330466f8cf51a160f844854039817a003c096860f0f5a00e471a8294807302f4007812d0c1e16342cb85d90132170401c943300020f6c57c8ae916260eac59a40998f5a02640d5966f28924d3c06287a707e50266709946507a603143d383f3013103161c282ed0eba1dd407484bf07e60dbc129932c817b003c096858d027e00043ea8ce3001e04b42c6813f00021f5467785c1001e04b42c1858d028e04fc00085d10192183c2ca85d90faa18540ac8c610eda35ec3a881810d5e1eac1c8879d198a11cc05e96fd21b603dc17e841128c62f945ce8ac105b61b5c135903b061a3ab40ed935d105e0b9c2df88292a5606b40bc80871b7902f666284730eda06043ce81cf017a2f9436b81a519aa03140dc8c2705ce06520dcc18103a22f9436b83db039e3314357879d0796594c177825907ee53dc5ce949315820b6c42c9859142a428473e8e9b1e123b944b48e50834b178427e92de82b3000467c413f828e003c09687ad0ba204fc3e78159028e003c09685d1027e16343e781a5112e36220d2c00f025a17440a3813f0f9e317468585d90f5a17a42f1817d025e2f8209fc58d0c1e160c2e08b0b00723c149f5813e82b307246b94147801e04b42c6860f0bb217440a38f0527d64cb400086cf19ea344c0dc41478ba21764007812d0b82051c0ac87d519c616343ea85831af6327c67782eb0f3a1db46628195920e34020acc7d518c1051e2c685831a16051c3b38cdf0ea233d46d58ceb193633042f182eb0161051e6448c6f18ee319c63d85e3273a320a064c5d1001e04b42c6860f0b0617040648f0527d60004585813f9b062d6c5a98b41008e2d9a064c00f00731eb414a400f8072199c06480f528a61a5409f82f5001e1e5ca489434801f032409f89170072199c07a94530d8a1a5438c86e51c8a08bc39b87e107fa1bc4307858d0b2a))))) (q (q (q (ReplayFast.packedGroup 6 0x4eac1b2405982da59bca1380ff1ef63e2c2b284d080af058422b8ece808b24b467c85e119dd0036022802304f20f3ca7b8181002a1b2c031834d08c63eb4921891d03da07c40f1825b0172123414085d927da3dec093816b2bee5a0c03e814f0972146c3cb86750b1615bc498863b0a92003402b80dd1cd1015e02b91ad234e413c06a91ab249a0214a7388d680af015c02c90572212463409a834504865bc440040598b12017c02c844f015a461c8828801068a5bc202bc8dd11ae213c7ae80ad2e62015c825986b20710036059800d1fca3f9c7e78fed1fbe3f8c3d9853d068a31c2006c0f5001a405480c80d1202503d68008ffd1ff6034629e87b3169900360ed800d10623f647ea8fd311da14f42e540b39fb6400c006901a80c7011401580b90d961a6c2ec9714808b0f3c05c82792935005617e818526fd003e00a8c230156003a00ac015184a272c3ea8c270bfa6004131400fafd6309cace8c1f182a005461289cb001e0094bcf8c1b182e1b7c2f3804500c654bcb94862080c7188c60c8015184a172435d851f0f3a4b3496591bd0be2076c60e88312fa21f64bfc883f03ce092c1418202808b567460f8c19002a309460a85c90cae54743f792cb0be2307200ac5db0f5a306403195750bfa00549f59801183e30745dc83bb008a308460386230eaa1e842958c0d0ed627bc175891280c716e42ed97e10eb6309c61186d31832307429585db0f5a503c5ba86b3260e1eec60a959d008a307c23985c3181a1d54b1387ed1162232c48d89c70a8a177c10a404587a20f2c61240418b9250aa01cc039008201140318afd0156540c78289170bbe1eb4305839e80c701140208039004a02ac57e876f0e5e540c78285df00c61efc61483971855018e1f68b170a561714a8185df25e2239c23986e70f3a08141dd86c506aa018c015809f29ed018e362815b10aa13c2022c0412fd6309a020c039008a5fac0558cc52fd617143a880250d7601043df942b127e24f44578063156a3604be88d55001e5e7a031c8c70bbe11cc295982680830eecc4c83c3147233bc6808b9d0082060406385e119a9011601c8b292a06177c08887bf1642010648d88e5118e5fe418789c6807333e43b797c3163d00962c680d10f2e1dcc10e873310325eb409b862101660e2438c80f50bee00e414385c100c617ac2ef822702421d743a6854901562d340128987008229e420780d301de551c5f88eab16c62d7420986b70c46246c3f7939d2ff2239c472824b115e262c4638285138e267cb574041930e1524219846d084e2d8c2098b5d123604ec47380450c8e2aea012c74d0a921024212842308b2110c012802910823fcc445804116ba04ee239852b1236486c47388e5115e231c2a3815d0b12236c5b186b70fde5fe424f84a301c208ca09bc0f50bee17ac2ef812109f204dc58f8b1b1236239c457850a826f034407a85f7050e2c9a07ac58d0ee6034410e87331032186c30f80f504b1018e2c6877301a208743998819050e5eb42fb8063026e148c310803916d5018e2fb858d0ee6034410e873310320a1cbd68521086618840318b6a826f17dc2f585df044e04842c6877301a2087439988190f2e1d7439a82872f5a29e408f862109f204dc6cc8d751b42356c2e1820c826f2d3c67c83c50f7e0eec4f89898824316343b980d1043a1ccc40c87970156048438c85210a4629e412c85f7162d04862c6877301a2087439988190eba1e5c14380ab00ba098409b813b02ce0cd41af8b6110aa048209bc0d1043a1ccc2c687730af617dc08841218c42018c59b40d181a20694088c0ab162d0346bf38673022219c40d286670cae5eb42c680d100c604dc30f8523024104de2c681112f5a034405981a50cce018c2e082310316195c3b980ab00ba177c2f9813d04aa08fc0a681f304f604dc188427b87b60dac10d864512064e5c188423f8cae1dcc11f87330e6a1e2c77883db285109566b787ef1b3508fe3b98305169904f63178d74826f239c29d823f0fda253415941218b1a02cc3b9808114f204f42c381f328520f6c6828ef11a19034633981110ce208c40c58473034a5eb43b9858d0156017414c829d0a5e1884040866f053e03440a68f7b026e04f40f98a9128c658c2068c7030e121c3c33986710102177c333865700ba03442508a91036a4d1c0908173038202744c4819923ee109c21d8e670b4e00ac26e88e70d920ebc59493db057a24ac57340d18e061c2438786730ce202043b9805d01a209e41aa97450f320ada068c70f0ce21dcc33786730cce095413d827701a24cfc54e857d087600a4b1893470c1621ec4ae42558e121c3c333805d09ba0ab43488ea104aa53944c442b7812a122a14fc3bb0bbe0a7a159c2a7141a18ba158c6bb0a3e1ed2153cd75141a35ba14fcb1b073e2c9a14ec58d0c3506962fb81a48533144cbcb42318ce2199c14c82271cce47a2113c5131209062e0c585f7163d062e08886730b1a062c396861f04b204f45b0418b82221dcc2c6805d0f2a186c0c58531022219cc333858d0c3e09642898b6108ca37da0d2c1110ce6199c2c6881d0c3e164c5b0418b8ee6163419c857b06ae047a088c6570b1a02ac11888250bbe17dc088412b95362a7c53b9861141904464b7897312ee1fbc4bc40b794ae2a2455487ef156902ae28d80ab1bc2) (q (ReplayFast.packedGroup 6 0xace295826f05d2229c1d08883110a14ec3f692f30a8616a2156cb152fd632c214fc60f023d0a662f896cf01da060cc0d861b0a6e008c29196fd1d0d08ae115864885071bb4c03427b8eaa5b6c2a2426386b202fa12cd6a90369030e06188d684ab0e0410780be847f1e042684233871e049a009c6e50a42004a118cdd500d64f62113c3ed100d088ec008253043b17f410a413d827a003207fc3e51f39006600c80fe810b00640424215803209620a3c019028d04b600c812c823f006408f410b8032042a04cc0190131031e00c80c680170064005420d80322632103c0190581081600c88988273006409c41f180325dba0f6c01907ed06ae00c840e829300640a441a580323e5a0cbc0191be5064600c8ab880e700640394071803201c20c5c0190d31056e00c8dce82af00646b1414f803206420a6c0191aa1050e00c8d32827b006418d413b803232aa09bc019190104d600c8c36824300640cb40ed80322f2a05bc0191785020600c8b6080d70064561406780322ada032c0191435015600c8aa0809f006454c404b803229e2024c01914e100b600c8958803f0064016401d8032020200dc6fd0445006600d80b7003207b402740198bb6162c00c401b803a02dc00d85e70dbe1d9400f80490096282c4b685290be2073450b83db26a25cd44fe85c50b1628c200dc01b003b007c00e404f94621f54514401d8092012c02a401b80ca00743088a030a1a17ec0278019803e0074033801b00321d7c33c812700d303c40d84065803e1744b6f89710092012cb68401f803a0194518801f00d628a428d806913f901ae03280b70f824252034c5c91415019600f85c102e602dc00e8067003601a4035875f0cf201944e58991143e03b44f583bd0c461ae450182e90dbe2dec238858b13f901ae00f85c100d50196033806500360f443af867925fe12b200fc01f02e602dc4b685fb030606042fb8a03142e27ac50886df03e224a2027c0b70f82007484a8a290a260094306401f92da06044f58d930302060c0b9801f0bb60f6c05b801d009e012c50b86150af204d450881210eca0e8c29689292e6a0bac3698a03289a144c62e401f9b260f6c00f80b7009e012c50b930f026b253c508406b80d6007200fcd9307b6285c05b801d009e006c00f804b00d64c3c0908a110bc60e8c7da82eb13ba14e4269412192a60e7447482e9139d03460cd9744816f28e40a6896d0bfa364c09582531451022e2e880d080d7019403597e12fbe162c6208524809b1adc045401d816e0074514909500ca01a42ed867905c642542ed8679003e01ac2c587e913fa0f5c20e902b0d15007605b804d02b6006c00c801d003e048409a8a67000204ac4b84135945201340908135000204ac3bb897b0852187c31085df0bde17042ec89772faa11fc4b74135952625d4000812b87d6050a090c04f009617d4987404d837225843bc815b026a04ac3bb804f00920134090897f12ce25944ba897b0f4609cc25884290bbe41ec95484c50dea4bb209ac12b0eee04d409b87cf02b62584026c971009a08844bd413787d225b209ac1350f9e259209ac77b07ce04ea095c96d07b606e2090c15b12e102de05b81210256201c027804914061ba4424813512da01940348f9d05b104d64f58a03082a07c409a412b816e201c090812b14de105409ac06700ca01a4035814e825704dc0908135082a177c02787e1034a0124a2c848302ae195c09585f3031504debf38a30826b29bc09a813c824302dc0d581212fce26f2090c205009a048411097e7009e1f8455e4121afce278c09089e3026e009454a4137840a0134032804f0092012c0348769085241ec95482bb099a260c928972d05b22b347ce934f13e6274c4a98394809b013c0268049026d08165188807147226ac1f183e113ba25b4b9c89ea835702dc01288070f3a019c032804f00d201ac50887e11446189436d81ab130a02ac52b976d0d76060c0c08aa913ee171c3ec8273138506ae4b681ab2eda06044f581f187c226aa0f6c025142102de05b814dafd625b205bc14d016e0f6c51c81ab804a02ac36f804f0fc2288c4fe8a110c4a28ec23885e72f1610a44a588b71166135c15f89aa829b053402787e1016e0f6cbf38abd159a1b6c0558025149e2a5423884290bce28ecbc5894b116e135c0558a4f159a1e7c02787e1157a18944de82bf11f21adc558414d8dce28c4360871700ca01a42eb82d8816f02dc501413d809e1f845328a0d1292251c4639397027a29b40558025147a297497a8a610ba2296c31085830fe6298a09ed7e1027a296a05bc4152fce17ec4c1814d0092013c0ab865728b2120c0ad8479016e00940a68049009e055c32b945909061f841ed81a5031604aa0d2c47913f9062e50892f50eca1fb44a687c5141a1b844dd415b8bf210520a7c5fb1309053602780490bbe13bc09ac5df2a0629bc0128a5d040e178c09a8a60827b17742ea8a3d12362982090c121157904ee17a8dc0826f418c91384c9245104d6024804b2f5d0486027804d0dca5312088c1b52f0606da078c0f1017503fe0118ac507ee147207ac6590f9903760d5833281ab1d64b8440d18bde4b92059c60b0ba20eec2f896cf030606cc29b96830c3502b6007860a811714ac23993d0810b04b430c407d8d76022a031c7013075017e0b690232616) (ReplayFast.packedGroup 6 0xb9c645408980a61964017807d079e4c0c66285c30a5601847ac876b009a31b4644969102e6031a042c3cf04f24c0c2e184130d6e11cc29582810cae1d5c31187a11192231429d88af2d264ed4a21946d093e1a34362969103f607fc051808701c205cc15580a726fe53dc40082e50e7a0bd4451889326be194404286590ed63222042c6b708e6170c209849f08aa3694c02866280fb00cc64f404d88261d5c47388e50fda14ec46389412886151c18782b0806700bc02980610eae166403e8631009a24dc0198d21260634fc69783bf0f6900ce0268937118a22ac029807d0c6601840ff863100660ba401782810eae11cc0428ce30a56170ca3689c7057e151424f80e1061e115c04187f11eba571405380892d75020e9818aca809b338c0308053005e01f46628473276a18cc0fe863100660ba414087570c461e8429585c312365a44449817502ee020c05485570aa21fe402685451192231c457893d28da021407095c515965c1a054c08300c2014c017807d198a4ed4b48817702ea0ba43ab86230f4214ac449891b0b8611cc31981fd0c6200cc14080a9009a151422a88c9118e22bc49e946d010a0384ae28acb100222343f187f9098e18f421840a980c2014c03e86310c6633149da891b0eae020c2ef85c308e6160c054849f115e24fc0428d8b004a042c15b40a98b061582041d303005d01f603e827317da020c03e86890cf60184174802f05021d5c67186230f4214ac20985c3135a510c4da97f9112609ec47e85511162232c24f82bf01c2030c4be407d80fa14ac671407d80c20ba43ab86230f42020c03e8892810700bc03088f50106510c67140858b8e0efc15840839a42020c9818d3e81070ba41df887e80fb331402986230f4211cc35b93a519c6104c2e19443136a5fe400888fd08ae1544458849f01c21bcc26582a2805f014c03087570c461e840418ce30a5600bc52a8a511746328c35c820105d20ef41378085019e3924c1c8293049e029403e80a9022e200418a88a7109621ac43381750a764c2444986392a2e102c3f181eb06960ae40bc40cf877a0ba410086b90a56195c3ab88530d4a227443484bb127e18e418a83130ec2150c1ba9421256234fa052c26f077a0ba410086b90a561d5c3fa8801014a033c149885310a221a425d93090626545c018c343006105e631f8228819f01f405440a584de0ef417482010d721d5c453879b02ee02a2042c52b08ae114432d865d04f634e469e85c5058e34fa03ec3bd010e11dc159402f8106338c295805300c21d5c23986b70826170c03e8201099e087c4da97f9002223f401780a50bbe160c45888cb093e0afc340845f19662b2c17481550552154478c407d8106338c2e184130d6e11cc02980610eae26844d2808508be01f45db408580c2014c67187570eb6176cbf38bb50cb20adc5d985df0cd5020e6628ce300c22e7426781bf1a1901f63da807d127e24f429d88af118e510c2518c3b057e07fc043845501c2393a029ccc519c6170c030875708e6033c27c80530de214ac16685830fde177c042405399c6014c6624069b0ba5082029c06123ae23f446589c7022a26fc47a93b52d22021c20985c30a561d5c15f889d127a1fbc1668473019e13e422985830bbe038401786b70c461e84029817928424ea456580691bca20b40414179a3ae23f446589c7022a26fc47a93b52d22021c2e1852b0eae0afc1668473019e114c070802f2b8a20043fe87f510522b1c4d285d7159609240bc405380c2475c47e88cb138e04544df88f5276a5a4404384130b8614ac3f782cd08e61d5c067845301c200bc35b86230f42014c034882d03ce571440088051186142426584c702f24e943fd82750fc5079e3d086230a5611cc20986b7137e1fbc03087570b86033c8eb88f511fa0b3422988cb276a5a4404389c7022a014c0348955113a24f4a1087d681074ed4b4884730f42079a034c0e1005e22fc4018509014e132c26393a50ff609b43f240618c461e846168c3508e6170c35b88fb0a5601842ef8069137e475c16680cf01c223d447e858308a613e49da88cb2d22271c15f808701f6597c4088817105222fc40180a7010614240f3c4cb02f209bc9d240838de20212034cc2d00c2177c61a852b11f61adc2e1841308e627544ec86230f42079c46488e7138e151415f9691022603ec2c1845702e6597c40888171036210c46f82c1093e22b444e944304960b1437885892492152c41d81e90fbe080c041810b010a0a0403442c5985a30d42e1841311f614ac0f388c90a8a160c03085df188a0b14c158c30858b30d40f388e72d2223244e388fb057e597c40d88df082614ac2e1854508ae5f542c442c189f230d4616841311f614ac2e181e7119215142c18e2700c1079e32b8c350d6e170c20984730a7622bca21849f28da092c07084550582022414294b703cd0b0661a84130d6e22bca3684730b86127c07084f90a76510c03088fb13aa2764311898b114a1b3c2658c450a1237944fc88bb188e3d7415f88c5118e4ed449e96770f6a0a34ae242bf8a56170c20989c702ba1512030c6b7186a170c209847313aa276448d87ef273a5fe447388e50496115c45788c7093e51b44e380e102ba1fc4030883f121e079c4528de50632198a0f3c1e7050a080a15bc5c30c3618742c184f90099))) (q (ReplayFast.packedGroup 6 0x7fc0188719005a170405597e1070e006c8fb40318b8207a40ff979f2fd616542cb97e100ba02ac01281ab0062148c309800b0e1a1c1c84e80a9093a113403587751c8a0dac1b783e51ef60f64548406b8b82041c1f781810392073a018c1ff0b2e16540d585c103d25e7cbf080250c3a0a8403580ef0406085c42a8030842f4c649af874f0fc1080e722987307b20442035c1ff0b2e16542e081e92f3e01ac84e80a910aa00c43ba8ea880371c64bc3801a83c7165402e80ab0f1e1c6429181e3152106962de8ddd0e661cec0d281b083ff170405597e123ee170441e80ab2fc217c40fe41c582d607c4b5a81c483fb2c9c2e48b1683f70f6460841e981562c5c2e097e10b922c9a018c5c12fc202ac01285f12fd600c465c81e90b8a34bc6328be91a52292468841eb8be247da0f4ccb91a2a34fc6348beb149234da018c5c30b9200c46bc8d9917fa353c5248c7c83cf165c0ab96b72f0e03742ca85b70e921bf412e8a6903f204d20f1c78703da1e3424b41c5af0e16f2094c1ab27b10376bf380638132183ca818583015603742e880631b3235d469f939d1b41018e01280ab0b06165c2ca85c10c1e185404c80dd0ba2078c0f495030b0635943b281c519b232dc97888e50fda23444a6855d0ab604a421387e11ade0a9c02383db1a8619340ab8062838b330c2c18d650eca07140f58063084e4dd44679397123633da0e2c7650b0654bc0e287710dca233467f41c5887e07140f3939d082624446a741e783ce363a0f5c6570cce08b40e290c90db2234c202983c83d335e465c8d5d273a35fa0f3c0471aa5078e06e80990b0602ac59b8b4d16ba4e745b140dd813200940f185d10482078c04c86150c1e17042ca85970b0602ac01285d1179a064406e8d791afe32e46ae8bab0a56188c3aa8413059a004435b85450cae080446482a1187222bcc288e4528da0a146548c79051a129a06ec79f0b82160c2f18d650eca33646968d8f175e241c166801105ca195c0fd82010e321c0461e82cb00d603720f1c0990c1e540c68641c59b22366c9ce8d368377188408b861e835f116c3388718831f17dc01941898c2a04b208bc5c10c1e0a7c2ec85db0ba204b404c811730025eb42fc8b5d166e1b9ca3086f1055a2d8c31186b715d62d0c13986e300fe2d520bcd66f28ce06ba08bc099022e183c2e885db053e0506a26807a822f02642e8818f0c1e04b401285d9022e4f4c3e085d10bb617042ef860d1286168c04c87ed129a239c9e987c10f3e33b4669978b07b62f8ca068c9d1f3a4ff45cd41178c1e04b42ed881d01322c9a08ac6c52d29042e373932d0bbe1dbc05587e1021610a45a58b33091e00e2085c09901564aec58b84131635037e64d840d1a15033ea8e97290e31031e32b806881870c7c88040a98e6a1bfa052c7a30cc90066015801881131e041474087872222f2042c02b0505017e0dd805e810709dc115407f8f421f6203ec15f05a501ee6d0800d1b3100fe95592b32276437c9528541007d0186222957c80a70c041928327226a5214889404d8042049a022c92d19a900de2618044806b559498c89c5004e098cb414033825a186a018c03119b217246c840318b86171c6b7400d801a02ac017400d801a00bc2ec858b184e2e74671852b0f420b6c56080310b8a3432018c58b040223ec8f79361042e551c10c951f242a00ac01381e308ba48f403f807b24e2108409392592cea432c01a840b0b1a045418583030062369cb3e91b90ee2531c32940318402188ca10887f127e224c352863f1c9209ac1388608801b00c4017800d193d00c66138d0b006600bc2c5802f0bb21ab4174839119c623ec22f8031176e17143da8adb126e4ed4984803702e601345d68053007a2dca029c39107b65b241ee404dae0642dc5d340318bb21ab4174852b091a188c3d0826f009a4ed498488932a2e0e841ed817300622dac0308d8b00a6167c7088c0480c317dcb64814103a25bf430d4053afaa42dc6ad40318d5a17143da8031127e1a9442389c0809b09bc10086ad05d223d4428886710fe36bc31b9839062a2b2c32e865f022e0292019d3031a1a309c67186b5077e23ec2e287b5127e00cc0174037ad8e00da019c6b50c462f944fd962519a900c635687b5127a21a449f86a505d20804137806913da0014c1c83150cba197c018402f99c600bc03e80610eae33142e1852b0826014c04285450b0600cc239930304f20f3c026891b0bbe5a440b9937f05ea0852026c41311ce0134457969311421b146d34033805e01f400a83cf04f24c0c66285c308e614ac029865700c200cc17a937f02e60624b4888e7009a5a4c6ad86c5038a59f46d34033811201842958cc50b861d5c2098053005e01f40428547022a22e498186b708e600cc32b86230f4202a40618d5b0106322c376945b05ce1dc43278d8b084e54fc21a876d11ea22ac4728895288651b4b4883fb03fa021cbeb40c3805e01f466280610a56170c026969102e64dfc39e87350eae104c029808527ae1512054c0610eae33142e1852b0826014c017807d010a15142c193030cae3694026969102e608949bf40898a5633142e180610eae104c029802f00fa02142a383cf04f24c0c35b84730c461e8432c808901be02a429d969328861b141838da7144224f4baf40a98eae188c49f88950562) (q (ReplayFast.packedGroup 6 0x2e400b8258813b02e4bf84097812a2c642c58b27163600f42ef808d165217bc58f859d11ce11d43ce8adf164260d409e8ad4807b0234594858b16362c9c3ce93eb1646025c580877b096238d456f8f9307b62c3c59286af04a6513457982e928ae00f444085c501aa2c7ca998b1c812f0cf40558b2504a6085204ac08d1e0a2ca2046c58b01560a2a037c0030f2d01b6214862508e21aec36f87650a521d4449f893d126e22bc45b93db1166231c46892e70c96128c26b937d011a218c2af978b01c20a5a02bcb1b0ea217bc2fc85f5163e2c6458e85c512865c0c47388e50fda14ec46389410a8a218c2c1876f16421ad431a86390e86195c187837d0f2100fe01f8cd080a306040da40438faa309a01fccd30faa3352018c12d0c4100be0178d34800706ec29185210096047c0558031008619cc03687030e12199c10a851300ba000c0d881b3093a02541e7803f2fd61ec201fc513004a00fc113860c807f144c01297fd03a9000e0dd85230a42012c05580430f161c0c3848785042a07b4289805d004a0274220803f00a206640878003065d01460c6860d0e5e0dcc74c8090807f06ec05585230a42012c08f803100865ca4339806d0cce144c01294d7042a006c01f40438376148c290804b042a047c0f685130062006c0558025008609840d7936f0e1a1c1c036843f08c2014402b803fafd6070c01f81810641015e0dd870d023e02ac38384610a260094290843f00365a7c02b83ed2c520c8401f4057823e380c0dd8513004a148421f870d01561c1c230818d28c61f04bf081bb0a262c8402b8039164d015e3e0801b004a2d345a38cd902162cea028c0310376148c290804b023e010c383870d00ba02ac861849d0361010e0dd85230a42012c10a811f0062009402881c10086071ca9d404380361224055829b00ae010c8e7910b01f23ac406791bc8087006c055804322964b74936824f01c6506406780968087006c055806f21f645c48ac804308ae5c5a037c0fb2b4e01bc8a69271259a038c1fe85a10aaa4b52037c45700de449c92c83c707fa1554930406f849e038c0679419227d015e87790ab21e2432c8498457049e039a028d6b7006206ec29185210096122402b81bb0a461484025811f042a00c400d80252c0654ec0b380512fd629a40a582bd02120ee419090df20fa46d48b092b302ba23da02bc11f003602ac14d805725ba45348e990f102f6077c41788331b5a4fe430192d507fa275c72a92cc80af047c00d8057049e092c12291e680af006c08f8079053608540dd80ab004a1bc402b817b019e01bca57863b2af2115c04bc451258d01e60218f8480df047c0bd829b03ae11ec9e2883500de50147a5967480df452c073926c80af0a6c8e78f75233e416422b80d92cb2501426083fd06ed00c600d805d01560094378816b0376148c2908513031602040f6804b03e229a415a823d04ba047c10a90db2d6e2154bf094af0912071409396b5019e008404b806f0c1a01e43e086e702520dc416e8057006200e41ae8b62812f05ac0dd85230a4207b4093810301ee00840f8808104ba02ac06796b50316012c08f8a6910aa12240128215295e5adc86d823d0a26006cbf580cd039a0fbc1db81a705ba01e401889ff098215b203cd2dd229a4b348e99271089e039a037c52f0196144c310405785ba00c402b80791f9e01bc7f6407985ba015c04b813100f1025e880806f233901e616e8079051205fc037917e80f3112c16780a70186200403788a30ae2198a02bcfe922f64664829918902620a2415d82ce806340fc0188057205a4504900925f23ea45a2018c44b1d9e054c0b0911b1fb2444482191250c820a240f28164803700c42e080ab004a32dc04b88550fc2199c0c385c719b25ff403c86fd0f2e4bec00d9643080602f410b40798b82025c01880ab196e061c2e38cd90fc221543b8805d004a06940d794530d8a6114b1d811500f23e9431082170f1a047208ac1af022a514a0d7c7e110aa017401285230a42144c025843929b6100c21541a5812e215412b86670fc2009438c81af0a46144c02593c8812f025c0c3c0310b825f846704003830e06340fb8002812f069427c80970b8200c40558cb70b8e336403597fd004a338c6638cd719ba11c42f384e8834b00c40558cb70b8e33642e081e70c3902f637e879701525b3c2de8597031a519c1f99428812f170401880ab196e171c66c8657017a1c0438c8097039239141c481e90b7a0ad42ca81a483d3391438c97e101560634b5a86210b2a06ac0fd41c98cae02f438c82c90b821c0401880ab196e171c66c81c90b76079e2f88b1a8393171c66c818d0f66314c66e8c9105862f5a04bc657006202ac65b85c719b21bf404b40bd8cae00c40558cb70b8e33642e085230a4202f42cb8613009204d40e486fd0152006c2db909d04b61e920e4c5230092184c00581e6817b00c40558cb70b8e336432b82b5012f5b3c58d406b804a144c37485ed1012185cb3180bd0879018631186251a6100c62e097e1015607a40ff80310ce600b40f5861c806307a40ff803103921c6430996b70b825e7cbf585970156009403097870e321704bf0806b012e17042dd91f680c3184c016859701560184a49853f01e2073c01096fc80c35fac02e80250d8a018408383ef28c60f3c8aa80a88393) (ReplayFast.packedGroup 6 0x46e0088cc2822f004451741158022317a087c01117c504360088d048217004464e41098022334a081c01119d904060088cb281f7004468640f98022342207bc011176d03d60088d4e81e700441ec40e780223092072c0111755038e0088ba481c300445d840d98022338206ac0111ab9034647f964b03f1032e008808d193503160088cf681070bdc041408b8306022a061c011018a343205ecebf0df902962948755014902761238cf8810b1dc404240718792325202fc2e90d0d0046008876f0bb65f7c34687cb0bfa005a017c00f002d00462c5809d0ebe004401797e701ca013c00b40118ebe02743d08473017200440df8c1919b632442bb93032fce2e3c66f826f0da6017a008c09d0ebe02e4239875b0f4214ac2e180111432287460f93030bb61fa4bf381bf0eb215a45ca97910776325c13786d305d25aec0bb8175002e013c673876503ba54aa008c09d0ebe02e40df84130d6e02742e184730eb61d7c00b800f00e2177c2f180bd115a127c27c80110b06187a008c09d0b8614ac16680110cae08041439303172102f620987550b8614ac3d0889d118e475ca2189c70a8a195c183858308361d843c840718a561d6c3d0891b10165fe447287610eea08043e184bb00e102e60068d00813b027400b40a782665a84940409faa8e547c37e409d8b7233e404e85db07a2138204ec75f001e16e42ed9303192a02746788b93199609bc1de979f0bf633d49a98cbb19b22a0c4c9409d8dbe16e42ed93030f3e33c45c9826f077a5f842c58cf5197611c402f40898bc602c2038d30316fd00c608b809d0c2a047c01885130ba2176c038806f004a199c04c814101122f346f59262813b06ec06e8031831201c42ec85db0062160c04e80990ffe027c0f7819319da178c0fa409f80e2176c04c8d0c813b176c2e88091812233e404bc7d519ed02466cb882b1b29023664f87d5193901c62ed85d1011a3c1403893eb0312170404c80310ffe160c0008d871b4636540238d58811b045ca814089a9ae10fc2908718808f1da402340718c1e04b2032d8010439018e1358273170d017e31186b30922223c37d889d0c6d01563a482f7021a04ea029c565047d013e2c6818e806b016401a874105de0edc38c875d0f56013cb3880970f061e3c1f884410666615c0c6802b004a14e2027c059006a0bbc3a083b71eaa013ca268181147d013e02c87411eaa0bbc1db86e70e3219c433987ab0f1e266c1998181024a051c02f8070806b0bbc02c8035076e0a8409183330f1e06ea01ac063006a01641778181024a067c0cd8179009e014c3388147095e0fd47aa81232ae20cca029c04f030201641508e450119013e0c08063024a066c01a8179031a067c08082ef00da0164378875d0f561f0405586e7122e4cb4403876f25fa490c04883af1f7614e420383b30056136c11a823930fe1bf400d804f0fb62544486883f107207840a98fdb00a64472027c1192392474c8c1835d0b5900d6177875d0f561dcc1178339009e01542988035015654b4302809f06fe136c3c840358ee601943ae82ef00aa1eac0c0809d09b21f841fa8035070a022204ed44d07e9018e1779321079a016404b809d00c6187204ec117052206da04bc05903750256289860c811b0fd47aa405980b201ce1c681251335016602c84a9010101c6257821307ea554a02cc2ef00b24d04990816f04ba0202035c2651481016602c87750ede01ac04683f480b305b43ae807105de01649bf827901a1016604687ab05de01643ae838f067201ac0399373033e063404a84492a0612bc1fa40959aae13740f1879280e709fc1d786150a3603c40da406b82da119c177875d096a3d54035852300e6055cb5b406b8f0e1e0c199806b2d6d0236b8c83e507d20bbc3d586150a3661440c09463036a1a5434e849c80db098453a406b81e654d202bc3810706007201ec1570e31005e00b8b1716362c8401e81fd011a009458e852900da2c6428980570cae0b342c181ba80af2c6c00b8b17007a2c9c0fe8b21011a009458e805716521d940368b19012a144c03785830132187403585df273a2c7a04ac5130dd21dc4333806f0b06026430e85df119901b60468025163a015c59487651642005c58d803d03fa2c5c2f3806d0dca1dc433388cd0b0601ba036c095022e02340128b1d00ae2ca42f384c3002e2c5c58d8b21082600f40fe8b271646075403684290082025c0378e450b2e165430986cd03561c6204bd51d29ae4aea04ac08d004a2c7402b8b290bce130c00b8b1716362c84209803d03fa2c9c04a800300de16c43388667087e24445914057811a005c58b8b1b1642104c01e8b2700ae540a046c017162e2c6c5908413007a07f45938b25011a2c6423884fd01ea0a54591805727d5023601e808c812b0264a9792ca811b3c1414a403d802e2c5c58d8b2108264c0c56a86bf0bb600f45949575163e1d7c2e1852b08e62bcc10f820111fa5fe400888b10bbe160c08d849e807b005c58b8b1b1642104c9818ad5007a2c7429487650ebe2bcc10f815511ea2c3c9da973d1dd62c7a01ec017162e2c6c590841326062b543af8af30d8e06fc3f48375161e0eec76840179636162c5938751011a2ca404a8b19007a177c08b85ef00ae2c7c20485c50b3a1fb44a08097161e219456a86cb013a2c9435789e90776)))) (q (q (ReplayFast.packedGroup 6 0x5242fd8dfb0321014e2f8801e806717ac00f402d840201ba011c01f0be2005a00fc01f0ba20a7200fc01f003204d4011981b200a5ebc00b401fb03600cc00c85d101c2186c011802702d240140a580552d7a060cb6780530b763d9c1b386fd0d4e07e412f8067005a007c19681950011019e0d881b3054a03c2019c5d1026a009cb3d861a803317b4bc4814900665e2428685150a2260443a481970ba261b44d1859700ce027c041801903da067419b4083813e1d24b5a80b104ee020c0fc80d10179027e104820b013d06b61038016815b0efc0564199991a0ba45c4418999ae32e4673971d0205050e62c8413189d03b60e281c703ae02dc0d2939a816303cc548409785fe06c2022c0370089023600a9682810b1f0c0914073adfa0852031c1d1002d00fe2c68032803f3dec0e740098256007c00b8085007e018c04b819901da5afc2e885f1035a009c10a861d2dfa00240e74063807e047409883db022a1b4c07181030bc6608c4a5936b02ce24240b285d90eca04fc1f7826b1c3a248cc2883cb00e6060410d810d0d3a419c106403f82ce038c08185290eca047435983db07ca1dd4a268e4505da0e1409f8131011a160c32b8063007e00442f18d8d1c3a252410d88d12e4e0dba01fc79f02ce5afc0d68165007e06240914085825603ec00fc7d502560c0400b801f067a0e146af908f0132338c042919f247a076c9e18378810b1f542e485c5198a5afc67c401f8faa1abc09f8d5f211e0fbc6308b9d0dae0bbc135985102860f2c071803104fa09fc6718cf919de02c4c2c801f0b8a4854796822100fe341c0428cd48257088c00b40478256011a075c0eb008d08663e88046833f067c023400d801a011a0c5c18b008d064e0c98046812b0254023417f82fe011a009c013008d05ee378817a806b00d402340118de20042019c6f10065006e00d804680b30164023403f8de200fa0bac6f102e9000e0018046807b00f4023406f80de011a06ec0dd008d033e0678046842f0a8402340ab8156011a012c025008d081ebf58046827f1bc409f41a38346011a101c81d008d059e37881668403137402341ff8682011a0fec741008d07eeba2804682cb1bc40b241f78e02011a09cc139008d07d62028046835706ac02340098de200220f7c52f008d07ae6ea804683d3284c02341918322011a0f3d787008d0796b5b804682af055c02341e3af3e011a0f0d155008d077e99d80468103020402341dd8856011a0ebd453008d0756aa1804683a70e4c02341318de204c20e4cdd3008d071e42a8046805b00b4023405d80ba011a0e2c667008d07063878046837f1c2402341b98e06011a0d7c6e9008d06963628046830f1b0c02341858ce6011a0bec671008d05de16b80468293144c02341418a46011a090c2d5008d03e62908046816f1c64023405b877602dc059400f821e03e40a0801b004a02ac0908bd917a6026401a8bdb0eca5e7c007852d17aa1d4cb9a97d107b6016c7ce8b70828303e43e88be482571d040dd9673077205a40a041218ba204840c240f982b604fa06fc5e50931032e25580d881630f2c0be401980ee0062039c3cb00e5015602a8148811708ec07d40898b8602c202dc3c3005d011e0238cde809f03dc1dc404781f21d4400b80471a16016c0d685fb19ea013c67585e3006602642c1861d0a1a330420f921a80b704ac6688d0b00b603e429487650bce022467a85c52e06037cb9a80cb11ca0f6c46888ef034a308a044ccd11a16179c3b2805b01f217442f881832d7e04842dd8cc1193611bc2e486bb1f62061c09f405b81121ea42e885f1035a060c2ff96bf2d9e1ccc39d803300b61872044c0111a1631743b3808901be3344045812b809e33aa06fc52b01f21714b9d97350fda0f6c4a08f9d2e322e64a108c22811703e404c85e30bf618745f0850d025e3302044cc5d1a161d9c008852b01f217143a88c9b01be0bac282973517323344b12804f198202246754047802e03e404580470b8a33d2023c08b02ee04ac2c185fd27d65fbc67a8cd11a0605ec0238cea834b0ba41df867680a717c4029414185fa052a03dc1410f89014e0c181d280731d74029400d99f200346b6803900f5014e3ba934f289a014c11b419f8a26184c80281d281ef1cd439e849703e503ae07b80eb0e81066600b8183018903960cc80e482c305840854199901a126c24a8fd68327037408f418f87e218820c5c78f00050626311975323ad061ebd1894b1b19057e0af8fab28590616bcf829882ff0b5c7a7417d830a5902009c6e50d8a1dc4333806f002608c43c940a58c4602920bdc58d0bea00ca0bcc771040e1e4a0bbc1b9002d056e3e78016829f1cd40f9879100ea3b140ad811f036503de3a082df054100d61e58034812b00940dd80950c3503968a28a59227d038e012804e81c317c40a74091970203dc07280e11492038a008c01101210236008808c812f004404b403f802200fa0bac011032505b60088e5e80f7004403d416b8022626a059c011016502b600880ac827f004409f4167802207ba0b2c01102f90586008940c82bb00444af40878022021a0aac0110da9054e0088518811f00440474147802247da0a0c01117e104ee0089794826700446b2413180223b5a096c0111c6104a60088e3c824f00449e34123802233fa08ec0111735) (q (ReplayFast.packedGroup 6 0x240d5800f003600dc306804304660e1419083ef0075010e0d881b70106070c079934f064200ea020c78f04c203bc3c3878d040900fe00080ab2a5d00b60a68006805303a4062402782463404678858519cd00860d79493090a07fa007c0dd0c39001e00b800380020864000803503020044055800707ca61ccc3a877505ea615434a81d506da3dec00180dd033e025c023400380de000c5539496800f0004055818100221eac0c9800721b606c4007806f037606fc0dc849c801f06c405596fd0042104404b80f1016d001e000819303c6006c0558035030200443d5800f00ee034c0f7814100ea00b400380f72d06009c082818f042d001e03c81b302a206c407780b7019e0714bb0951f1b66535c7e880071eda111ca0d40278c3a078c05580390012006c3d580f72d060ec40148027020a069c21c96b10422063c6d980e5023209442169418805b187400080ab006a06043d5949301d6072c02781b0801f00040c981e3015600d40c080110f56003ca4980cd0362008413f809b2d06005601681ba801f004400a8001032602ac01c801b006a06043d581cd039e01e41d3800f00de000c0dd81c502ae0614788816302e200b434882390912547c00380cf1eda069c06b8ecf03b2265441a8f432bde4aea007c5df07b6004400a83bb0002064c0f180ab0072006c01a800f0252184c076800d0dc241ac4a589470fd60ac4096810302a60244471826b2d2e03d200ac001032602ac01a818100a206cc05d802101260edc39e9683029d004600083cf002206b40c98035002e06040464011800203fc17a83cf02b609e40bf8009009600443cb81bb012a07040d1401184f20f3c0bf80090096009417a877501fe0054024967b03be0dba004c17d0b2a01ba000c02300c200440048001010a04ac64f4001807e0002002c04903750006000815b010a04f40028cd508ea1664022805f19c617142ce87ed008100de2fd801680632e340638ccc8013018402f87d50062017c002800119aa11d400483bb19c600dc47397ab2ced00de680862300be001466a86af13f62f92004c05f000a335435781670b320022018c00500be0e442cc86af010a030c66a8ce3001327a400b80e3006d0016000954f002d0006002800102f6001602f87d519c6008c02f87d50022001400482ef01710026002873d0e6a0324011801100be1f5401c80b905e63404405980f0bbe005c0b980730d090016002805f0faa03246308023002200e40188008800b001402f87d5004600441e980b88013017c3ea8c9f05d628dc51985c90ea21e740048173002e038c04c81b319de0194089876d0e56104c68040098012017a018c00500be1f54011801100724dfc0b98009b01e3402002c05f0072008c3ea8011019200145ce80310786010c00480168083017c3ea80a5027d00c602f87d5173a11cc2e486af0f3a010449b813f211e357c36b826b00625b82002cb9d18c217243a88c9f05d60c8400240c980460044295805f0faa00e42e480c91c8a513432b8583059a3402064c05f0faa008c05c8010814b1b5c02f86af0f3a423c5ce8d5f04d600c47968890810b1f5402fc05f0046031202fc01700be166409580fb007e040c03f80a50216060400480852ce64eec098908f04d20eec01880c90bf61874937850d028d0326073811d025603ec369879f021211d42488122810b04ac0ae805f014a042c004803f020614b409580fb00fe1d9436987c5010a2522004c0092e31029601f8103025603ec03f87650da60e44052805f023a00fc081852d025603ec03f87650da603243e28949128e234497b951701ce002447740c9872204ac0b0405f81b2032402f8108819300fc081812b01f6589401c80d11211017e064810b050200fc081852d025603ec03f87650da605849a880df00be00e40b9813b2cd9017e3ac87c526a2037c4a3803902e616ac02f40a5822a049c05287c4819300fc081812b019203ea052c123129200fc08180a501b103461ed8f9d02c1032609e8f9d00720f6c48480d8810b039c09580fb007e040c3b2879f010a045205ec0e3002d00fe01f801680ff177c2f1801f018900fe2fb803e80cb18a43138e8d2ed23aea000c00100ca005a030c0bd002d00e600b8039017a331201cc017007201841f28165032603244a387eb03021f0403f83cf2ca60236a3181b30e7a02340a7407f82ca00e401a807e819301841ed80c880c3018407080c981a20322070c0390302251c3f580391f42507403f40c98072003c37087c50eca038c65c407f82ca046c60a8b8b00365082030c11b007206047d08165001e1b843e0892117160324c39857f04d61a5465c80530272006c65d809900c201fc09a403981c2323408d87c102960fcc5e987d501a2009402e8cb900721d9405683951829052e08d814b19721f54012414b996e014c0b28765191a046c65d814717a60f842c08099026b078c65a40d182361f542ef801f1976009406840e182361f540128cb90036038409a8199191a313c65a83df2f16251c0568c150ea6512a070c7c101c2005a09acc4f02ca32341ef82eb0ece1d7408d879f196e1d44012801b197214142948b8b0026018465f8ef70db2251c3e285df0bc6007c65d40e182ea064c0f140d18bc632e205ec2230359027e0c384bc810718740de81ba80cf06940ee82ae80ab) (ReplayFast.packedGroup 6 0x5600883bb001a001c00782f10e7a024c000800303fa07ec05b80390eba006c0c5818525fa029c109868b0232093403e815f0ca9003e0008011077600340fe81fb016e07d4003806b004a01740c5801512d60ccc10983f1001e037401585390b6606d2009c0290021003600080110776001c006899d0026095405a800980120072009c00700220eec006899d05da024c009806d285e0282009c001000e00441dd800d133a004c057803d0002001c00883bb001a26743ae81c90101004e00b800d0026000404980f10376001c01a80b7292600441dd800d0352066c30e801900ee002c05f401985da3d1419387831d51004e008800707765192006c007012200bc010804b008600bc0098001021604741378025020601fc06c81170b9e024c01c8011001a048c00c84ed0051004e0008115000e03640048093007200441dd875d00261094091810d01fa009c087402f8002001c0048093007200441dd875d010e00dc0288013084a00ec02f806300ca03f40278027882608849124021804200bc0138070805f02140298a04804f000400380090036024c01c8011002e014c04c80e9084a33c403196fa8043000404980390036009423980270042335c2f1803119b62f5c73d88e680430004049803908e61aec00d802501461d440108c550bc600c447381432d11008600080250b32024c01c82eb0ece0f7c04480170bbe24b40a480550041009e0008093007200946248c931922178c0978bce803f015ca2a4011800202ac0118001002200dc020802500ea01cc01f804480230004003801b004a00e43ae801700a6024400880c50206019c23987650bc600c447287ed11a225340f4810d141a0f6c477804280230004003809100a6009404c81e3008a00446498c9111823252008c0010036009400884731286168c3df87ed19ae25343b28d8d17ad00460008007003600946728cd92dda315c722887519e100362b5879f0206042408e81232f1611c436f826f30cd001e01780038002006c00b805300060004180800c8007005c0298007002215fc00140118022005c029801f017a339200fc011003e005c02380270065011e000803f8132078a019c00100220094664402780020044019801700a60c0401f80bd17b202ac4138027007100fe0008025192500ce00b800707764eec023401f800200ca008c001002e014c003801106021d9400f83bb2776023c0d281d3007e14b4024808d2e6a0422024c001002e014c180800707764eec01f808f034a02b464780ab0072325c06d8c90807f025c04d401f802e014c00f803f00c2000400b805300220c04055806f0072160c06e8cd903c61d642948049056224f449b88c725ce1514bc584008093014c062403f8002007c3b28549002e001c008852d0bc602ac03787750072037400592f103c61e4c3f6874d129a1c6c046807a803f152400b80530005001e0008011004a01bc04a80dd007e001c00f818d0c2607dc2de403f800200fc012801100de002c2cb80dd0012006c18080f3050206ac025806524a646d403e927c807f005c000801100de0c0406e8111004a00b42cb800903c600fc0f581ab009655f401e8613020d00fe000801100de03740f1805306020444012802d0b2e02ac00d808f008a4a8430980b72d36013460840318a5a168a008c0010092004401f809d0cae0c04a8f80bd0316006c05581c5013200e4a6b805b00621d8c2388069131e2e4421485e701824a0c8e2920309f613fc7a64069a84201a449f96d519cd00c6000801b0092004404e803080b72e5c0348cfa8093000404e81090cae02f4081801700a6031400d81c504ce0432008c00100920044019c0250205004604e8049021200fc01980c50bca004408587650a5a023403d89490976048a019c03f013a0124008810b0602014c019805b02da040c3b28395021d01260008011013a195c1808049191e02ac0568039199a5c746634011826e0042024c049008e000432b802501560622024c001009224fc9ed853b007e027432b8549127602ac0e28039212233ec23897a723ae2f5a024c04900021d4c32b8301003602ac0e280390d761ed402d83bf192a099c64c404980021d4c04980390d76011c00d87b4808f0004180802502a900fe04e8301007e000403c80470082195c01d8049003607143a188f300bd00fe04f808b026e00fc00080410cae006c034803a813f00040208753013a011c2cc8011007e0f0c02497d1015600e2024c001004a012204ec0010292005c10185fb001d026e05980c4812f02b464a4095856a002c37e40778bee01da049c00101550246000803480e3008c66c40678b3204cc29580d48087049c033804280c301c4045402780c2009a022c061008902360308160801b0184006408b80c233e2043c06101850216030809c80f301840b5407780c2051203ac061011501ce0308f0280cf0184043406580c20c82031c0612cad017e0308d0680a30184630404f80c22f92025c06107dd01260308cee808f018466a404380c20402020c06101f500fe0308b9c80770184680403780c2338a005c00101ba00040b7878f001607940f380b70f0e1e3402e80810282184c05581ad070e0e2c12e801f09aa125c00380b103c2019c1f781a100c5002e011800100c200fc02e878d0f0e002c3c781f70082027c01c816f000e))) (q (ReplayFast.packedGroup 3 0x1b2001c1bb0002000c007800700220eec002800d004a006c016800b036a020c257806500960564915927d236a4abc121815e800b0004007812102ee001c002812500110016000800f02ee00441dd80070026001407c8615003e047a002c001001e04840bb8004802700441dd800d036d003e000800d00220eec003800f002a004c155820f30860202009c001002a00441dd8007001e01640a4800d012600e404380250196008c009892d1236239446381b7000203e4003814103da00940a484f9012600e43ae8113024a271c0ab817900de160c8684015800e003c30a944d023d003e00080b7001e00540c580dd03e5) (q (ReplayFast.packedGroup 1 0x37400380110776003c00181bb0002185408f82ed133a01b4040400380020014007809300220eec00380030292050407c8469182204940f880810152) (ReplayFast.packedGroup 0 0x10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39414 : (runProg 6 (evenMask 217) (s39414,get4 s39414 0) p39414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5988 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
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
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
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
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 46] [48] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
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
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h80 h87 h96 h106 h112 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39414 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3375,Z6813,(R u1 Z7 1)⟩,⟨Z882,(R (R Z4426 u32 32) u96 96),Z7547,Z882⟩,⟨(R u65 Z1694 65),(R (R Z5302 u87 87) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2442,Z6074,Z2442,Z2442⟩⟩,⟨⟨(R u68 Z174 68),Z3593,Z7009,(R u68 Z174 68)⟩,⟨Z1076,(R Z4576 u106 106),Z7708,Z1076⟩,⟨(R u117 Z1909 117),(R Z5494 u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2728 53),Z6254,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3784,(R Z7190 u80 80),(R u65 Z418 65)⟩,⟨Z1288,(R (R (R Z4953 u15 15) u32 32) u96 96),Z1288,Z1288⟩,⟨Z2040,(R (R (R Z5642 u32 32) u96 96) u114 114),Z2040,Z2040⟩,⟨Z2882,Z6437,Z2882,Z2882⟩⟩,⟨⟨(R u78 Z628 78),(R Z4114 u15 15),(R Z7407 u80 80),(R u78 Z628 78)⟩,⟨Z1422,(R (R Z5089 u32 32) u96 96),Z1422,Z1422⟩,⟨Z2241,(R Z5806 u114 114),Z2241,Z2241⟩,⟨(R u121 Z3041 121),Z6614,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3425,Z6845,(R u65 Z28 65)⟩,⟨Z935,(R (R Z4450 u32 32) u96 96),Z7588,Z935⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z5347 u32 32) u96 96),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R (R u112 (R Z2506 u80 80) 112) u128 128),Z6118,(R (R u112 (R Z2506 u80 80) 112) u128 128),(R (R u112 (R Z2506 u80 80) 112) u128 128)⟩⟩,⟨⟨Z225,Z3644,(R Z7071 u80 80),Z225⟩,⟨Z1116,Z4634,Z7763,Z1116⟩,⟨Z1948,Z5530,Z1948,Z1948⟩,⟨(R u117 Z2748 117),(R Z6308 u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z467 78),Z3828,Z7228,(R u78 Z467 78)⟩,⟨Z1322,(R (R (R (R Z4985 u15 15) u32 32) u96 96) u114 114),Z1322,Z1322⟩,⟨(R u112 Z2073 112),(R Z5671 u106 106),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2920 57),Z6469,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4185,(R Z7431 u80 80),(R u78 Z686 78)⟩,⟨Z1472,Z5136,Z1472,Z1472⟩,⟨Z2306,(R Z5862 u114 114),Z2306,Z2306⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6660,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3491,Z6911,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z976 4),Z4478,Z7641,(R u4 Z976 4)⟩,⟨Z1817,(R Z5407 u114 114),Z1817,Z1817⟩,⟨Z2623,Z6158,Z2623,Z2623⟩⟩,⟨⟨(R Z303 u15 15),Z3694,Z7108,(R Z303 u15 15)⟩,⟨Z1146,Z4708,Z7803,Z1146⟩,⟨Z1976,(R (R Z5594 u32 32) u96 96),Z1976,Z1976⟩,⟨(R u117 Z2781 117),(R Z6338 u80 80),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z532,Z3878,Z7273,Z532⟩,⟨Z1347,(R Z5008 u15 15),Z1347,Z1347⟩,⟨Z2151,(R Z5708 u106 106),Z2151,Z2151⟩,⟨(R u121 Z2940 121),Z6508,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z746,(R Z4251 u87 87),(R Z7468 u80 80),Z746⟩,⟨Z1509,(R Z5200 u87 87),Z1509,Z1509⟩,⟨Z2348,Z5988,Z2348,Z2348⟩,⟨Z3211,Z6727,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3547,Z6953,(R u4 Z158 4)⟩,⟨(R u68 Z1013 68),Z4524,Z7669,(R u68 Z1013 68)⟩,⟨(R u68 Z1857 68),(R (R Z5442 u32 32) u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2690 u60 60),Z6206,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u4 Z347 4),Z3733,Z7142,(R u4 Z347 4)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z4925 u15 15) u87 87),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2009,(R (R (R Z5615 u32 32) u96 96) u106 106),Z2009,Z2009⟩,⟨(R u53 Z2821 53),Z6390,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4056 u15 15) u87 87),Z7366,(R u4 Z564 4)⟩,⟨Z1377,(R (R Z5042 u15 15) u114 114),Z1377,Z1377⟩,⟨Z2216,(R (R Z5762 u106 106) u114 114),Z2216,Z2216⟩,⟨Z2999,Z6556,Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z4336,Z7498,(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1568,(R (R (R Z5243 u32 32) u87 87) u96 96),Z1568,Z1568⟩,⟨Z2412,Z6032,Z2412,Z2412⟩,⟨Z3319,(R Z6781 u80 80),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3384,Z6822,(R u1 Z14 1)⟩,⟨Z891,(R (R (R Z4431 u32 32) u96 96) u106 106),Z7561,Z891⟩,⟨Z1712,Z5315,Z1712,Z1712⟩,⟨Z2446,Z6082,Z2446,Z2446⟩⟩,⟨⟨(R u1 Z181 1),Z3599,Z7023,(R u1 Z181 1)⟩,⟨Z1088,(R Z4588 u106 106),Z7721,Z1088⟩,⟨(R u117 Z1917 117),Z5505,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2735 53),Z6270,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3794,(R Z7197 u80 80),(R u65 Z427 65)⟩,⟨Z1299,(R Z4961 u15 15),Z1299,Z1299⟩,⟨(R Z2055 u48 48),(R (R Z5648 u32 32) u96 96),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2897,Z6449,Z2897,Z2897⟩⟩,⟨⟨(R u78 Z633 78),Z4126,(R Z7416 u80 80),(R u78 Z633 78)⟩,⟨(R u124 Z1430 124),Z5114,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R (R Z2267 u48 48) u60 60),Z5813,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R u124 Z3092 124),Z6630,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3441,Z6857,(R u65 Z32 65)⟩,⟨Z942,(R (R Z4456 u32 32) u96 96),Z7599,Z942⟩,⟨Z1782,Z5352,Z1782,Z1782⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6126,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z250 u14 14),Z3651,(R Z7077 u80 80),(R Z250 u14 14)⟩,⟨Z1121,Z4648,Z7776,Z1121⟩,⟨Z1957,Z5557,Z1957,Z1957⟩,⟨(R u117 Z2752 117),(R Z6316 u80 80),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z493,Z3837,Z7238,Z493⟩,⟨Z1329,(R (R (R Z4990 u15 15) u32 32) u96 96),Z1329,Z1329⟩,⟨(R u57 Z2086 57),Z5682,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2928 57),Z6474,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z696 78),(R (R (R Z4202 u32 32) u87 87) u96 96),(R Z7438 u80 80),(R u78 Z696 78)⟩,⟨Z1476,(R Z5148 u106 106),Z1476,Z1476⟩,⟨Z2320,Z5927,Z2320,Z2320⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6674,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3500,(R Z6917 u80 80),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z984 4),Z4498,Z7647,(R u4 Z984 4)⟩,⟨(R u4 Z1827 4),(R (R Z5418 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2647,(R Z6176 u80 80),Z2647,Z2647⟩⟩,⟨⟨(R Z328 u87 87),Z3712,Z7112,(R Z328 u87 87)⟩,⟨Z1182,Z4730,Z7810,Z1182⟩,⟨Z1984,(R (R Z5599 u32 32) u96 96),Z1984,Z1984⟩,⟨(R u117 Z2788 117),Z6354,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z541,Z3883,Z7281,Z541⟩,⟨Z1358,(R (R Z5013 u15 15) u106 106),Z1358,Z1358⟩,⟨Z2189,Z5723,Z2189,Z2189⟩,⟨(R u121 Z2944 121),Z6522,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z750,(R (R Z4263 u32 32) u96 96),(R Z7475 u80 80),Z750⟩,⟨Z1531,(R (R (R Z5209 u32 32) u87 87) u96 96),Z1531,Z1531⟩,⟨Z2365,Z5998,Z2365,Z2365⟩,⟨Z3257,Z6740,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3566,Z6967,(R u68 Z162 68)⟩,⟨Z1023,Z4540,Z7675,Z1023⟩,⟨(R u68 Z1863 68),Z5452,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2698,Z6214,Z2698,Z2698⟩⟩,⟨⟨(R u68 Z361 68),Z3739,Z7156,(R u68 Z361 68)⟩,⟨(R u57 Z1242 57),(R (R Z4933 u15 15) u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2020,(R (R Z5620 u32 32) u96 96),Z2020,Z2020⟩,⟨(R u117 Z2835 117),Z6404,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4069 u15 15) u32 32) u96 96),Z7378,(R u68 Z581 68)⟩,⟨Z1388,(R Z5050 u15 15),Z1388,Z1388⟩,⟨Z2221,(R (R Z5774 u106 106) u114 114),Z2221,Z2221⟩,⟨(R u57 Z3013 57),Z6570,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4370 u32 32) u96 96),Z7503,(R u1 Z819 1)⟩,⟨Z1595,(R Z5250 u87 87),Z1595,Z1595⟩,⟨(R (R Z2426 u15 15) u48 48),(R Z6042 u80 80),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3327,(R Z6786 u80 80),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3412,Z6827,(R u65 Z20 65)⟩,⟨Z911,(R (R Z4436 u32 32) u96 96),Z7570,Z911⟩,⟨Z1726,Z5329,Z1726,Z1726⟩,⟨(R u112 Z2482 112),Z6092,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u65 Z206 65),Z3625,Z7048,(R u65 Z206 65)⟩,⟨Z1100,Z4606,Z7739,Z1100⟩,⟨Z1931,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1931,Z1931⟩,⟨(R u117 Z2739 117),Z6282,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z436,Z3801,Z7210,Z436⟩,⟨Z1308,(R (R Z4969 u15 15) u106 106),Z1308,Z1308⟩,⟨(R u112 Z2061 112),Z5655,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2906 u128 128),Z6456,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z638,(R (R Z4140 u32 32) u96 96),(R Z7421 u80 80),Z638⟩,⟨Z1447,(R (R Z5118 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u124 Z2276 124),Z5830,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R (R u124 Z3099 124) u128 128),Z6638,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3470,Z6872,(R u4 (R u1 Z37 1) 4)⟩,⟨Z958,(R (R Z4464 u32 32) u96 96),Z7619,Z958⟩,⟨Z1790,Z5372,Z1790,Z1790⟩,⟨Z2573,Z6140,Z2573,Z2573⟩⟩,⟨⟨(R u78 Z262 78),Z3677,Z7083,(R u78 Z262 78)⟩,⟨Z1126,(R Z4688 u114 114),Z7784,Z1126⟩,⟨Z1966,Z5582,Z1966,Z1966⟩,⟨(R u53 Z2756 53),(R Z6324 u80 80),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z518 u15 15),Z3861,Z7248,(R Z518 u15 15)⟩,⟨Z1335,(R (R Z4996 u15 15) u114 114),Z1335,Z1335⟩,⟨(R u121 Z2123 121),(R Z5693 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2932 121),Z6480,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R (R Z4216 u87 87) u106 106),(R Z7447 u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1495,Z5185,Z1495,Z1495⟩,⟨Z2328,Z5962,Z2328,Z2328⟩,⟨(R u64 Z3171 64),Z6689,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3527,(R Z6936 u80 80),(R u4 Z144 4)⟩,⟨(R u4 Z990 4),Z4509,Z7653,(R u4 Z990 4)⟩,⟨(R u4 Z1834 4),(R (R Z5432 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2661,Z6185,Z2661,Z2661⟩⟩,⟨⟨(R Z333 u87 87),Z3719,Z7121,(R Z333 u87 87)⟩,⟨(R Z1207 u32 32),(R Z4906 u15 15),Z7821,(R Z1207 u32 32)⟩,⟨Z1995,(R (R Z5604 u32 32) u96 96),Z1995,Z1995⟩,⟨(R u53 Z2807 53),Z6366,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3888,(R Z7301 u80 80),(R u4 Z548 4)⟩,⟨Z1367,(R Z5021 u15 15),Z1367,Z1367⟩,⟨Z2195,(R Z5738 u114 114),Z2195,Z2195⟩,⟨(R u57 Z2952 57),Z6538,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z754 u80 80),Z4296,(R Z7481 u80 80),(R Z754 u80 80)⟩,⟨(R u78 Z1536 78),(R (R Z5225 u87 87) u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u112 (R u78 Z2378 78) 112),Z6006,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,⟨(R Z3261 u128 128),Z6752,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3577,Z6980,(R u68 Z166 68)⟩,⟨(R u53 Z1033 53),(R Z4554 u106 106),Z7683,(R u53 Z1033 53)⟩,⟨(R u53 Z1874 53),(R Z5471 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u124 Z2709 124),Z6224,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u68 Z373 68),Z3756,Z7168,(R u68 Z373 68)⟩,⟨(R u121 Z1270 121),(R Z4938 u15 15),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2026,(R (R (R Z5626 u32 32) u96 96) u114 114),Z2026,Z2026⟩,⟨Z2859,Z6416,Z2859,Z2859⟩⟩,⟨⟨(R Z595 u80 80),(R Z4080 u15 15),Z7393,(R Z595 u80 80)⟩,⟨Z1392,(R (R (R Z5060 u32 32) u87 87) u96 96),Z1392,Z1392⟩,⟨Z2228,(R Z5782 u106 106),Z2228,Z2228⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6582,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u65 Z845 65),Z4414,Z7509,(R u65 Z845 65)⟩,⟨(R Z1602 u96 96),(R Z5266 u87 87),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u112 Z2431 112),Z6052,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3351,(R Z6791 u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3418,Z6834,(R u65 Z24 65)⟩,⟨(R Z916 u114 114),(R (R (R Z4445 u32 32) u96 96) u114 114),Z7578,(R Z916 u114 114)⟩,⟨Z1736,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1736,Z1736⟩,⟨(R u112 (R Z2502 u80 80) 112),Z6106,(R u112 (R Z2502 u80 80) 112),(R u112 (R Z2502 u80 80) 112)⟩⟩,⟨⟨(R u65 Z213 65),Z3637,Z7057,(R u65 Z213 65)⟩,⟨Z1107,Z4620,Z7748,Z1107⟩,⟨Z1939,(R (R Z5516 u32 32) u96 96),Z1939,Z1939⟩,⟨(R u117 Z2743 117),(R Z6300 u80 80),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3808,Z7221,(R Z461 u14 14)⟩,⟨Z1316,(R (R (R Z4980 u15 15) u32 32) u96 96),Z1316,Z1316⟩,⟨(R u112 Z2067 112),(R Z5663 u106 106),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2910 u128 128),Z6463,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z651,Z4172,(R Z7427 u80 80),Z651⟩,⟨Z1455,(R (R Z5123 u32 32) u96 96),Z1455,Z1455⟩,⟨Z2295,Z5837,Z2295,Z2295⟩,⟨(R (R u124 Z3104 124) u128 128),Z6646,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3475,(R Z6902 u80 80),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z968 u87 87),(R (R Z4468 u32 32) u96 96),Z7636,(R Z968 u87 87)⟩,⟨Z1813,Z5388,Z1813,Z1813⟩,⟨Z2585,Z6148,Z2585,Z2585⟩⟩,⟨⟨(R u78 Z274 78),Z3689,Z7095,(R u78 Z274 78)⟩,⟨Z1134,Z4702,Z7798,Z1134⟩,⟨Z1972,(R (R Z5589 u32 32) u96 96),Z1972,Z1972⟩,⟨(R u53 Z2760 53),(R Z6332 u80 80),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z525,Z3874,Z7259,Z525⟩,⟨Z1339,(R Z5001 u15 15),Z1339,Z1339⟩,⟨(R Z2131 u106 106),Z5701,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2936 121),Z6486,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z742,(R Z4235 u87 87),(R Z7462 u80 80),Z742⟩,⟨Z1499,(R (R (R Z5195 u32 32) u87 87) u96 96),Z1499,Z1499⟩,⟨Z2344,Z5974,Z2344,Z2344⟩,⟨(R Z3206 u128 128),Z6702,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3538,(R Z6942 u80 80),(R u4 Z154 4)⟩,⟨(R u68 Z1006 68),(R Z4514 u106 106),Z7663,(R u68 Z1006 68)⟩,⟨(R u68 Z1848 68),(R (R (R Z5437 u32 32) u96 96) u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2667,Z6194,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z340 4),Z3727,Z7128,(R u4 Z340 4)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z4919 u15 15),Z7838,(R (R Z1229 u87 87) u96 96)⟩,⟨Z2004,(R (R (R Z5609 u32 32) u96 96) u106 106),Z2004,Z2004⟩,⟨(R u53 Z2817 53),Z6374,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3892,Z7339,(R u4 Z557 4)⟩,⟨Z1372,(R Z5031 u15 15),Z1372,Z1372⟩,⟨Z2207,Z5748,Z2207,Z2207⟩,⟨(R u57 Z2956 57),Z6548,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z4311,Z7492,(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R Z1548 u96 96),(R (R (R Z5238 u32 32) u87 87) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u112 (R u78 Z2389 78) 112),Z6014,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,⟨(R u64 (R (R (R Z3287 u32 32) u48 48) u60 60) 64),Z6759,(R u64 (R (R (R Z3287 u32 32) u48 48) u60 60) 64),(R u64 (R (R (R Z3287 u32 32) u48 48) u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3585,Z6998,(R u68 Z170 68)⟩,⟨(R u117 Z1058 117),(R (R Z4568 u106 106) u114 114),Z7695,(R u117 Z1058 117)⟩,⟨(R u117 Z1900 117),Z5479,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2724 53),Z6238,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3778,Z7182,(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R Z4948 u15 15),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2030,(R (R Z5631 u32 32) u96 96),Z2030,Z2030⟩,⟨(R u64 Z2876 64),Z6426,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4100 u15 15) u114 114),(R Z7401 u80 80),(R (R Z620 u14 14) u15 15)⟩,⟨(R (R Z1417 u32 32) u60 60),Z5079,(R (R Z1417 u32 32) u60 60),(R (R Z1417 u32 32) u60 60)⟩,⟨Z2237,Z5794,Z2237,Z2237⟩,⟨(R u121 Z3037 121),Z6606,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z859,(R (R Z4421 u32 32) u96 96),Z7522,Z859⟩,⟨(R u1 Z1663 1),(R (R Z5276 u87 87) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 Z2435 112),Z6062,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3357,Z6803,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3376,Z6814,(R u1 Z9 1)⟩,⟨Z885,(R (R Z4428 u32 32) u96 96),Z7548,Z885⟩,⟨(R u65 Z1698 65),(R Z5303 u87 87),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2443,Z6076,Z2443,Z2443⟩⟩,⟨⟨Z175,Z3594,Z7010,Z175⟩,⟨Z1081,(R Z4582 u106 106),Z7714,Z1081⟩,⟨(R u117 Z1911 117),(R Z5495 u114 114),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2729 53),Z6258,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3786,(R Z7191 u80 80),(R u65 Z421 65)⟩,⟨Z1291,(R Z4954 u15 15),Z1291,Z1291⟩,⟨Z2046,(R (R Z5643 u32 32) u96 96),Z2046,Z2046⟩,⟨Z2891,Z6438,Z2891,Z2891⟩⟩,⟨⟨(R u78 Z629 78),(R Z4116 u15 15),(R Z7409 u80 80),(R u78 Z629 78)⟩,⟨Z1423,Z5097,Z1423,Z1423⟩,⟨Z2242,Z5807,Z2242,Z2242⟩,⟨(R u124 Z3086 124),Z6616,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3427,Z6848,(R u65 Z29 65)⟩,⟨Z938,(R (R Z4452 u32 32) u96 96),Z7593,Z938⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R Z5348 u32 32) u96 96),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6121,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z228,Z3645,(R Z7072 u80 80),Z228⟩,⟨Z1117,Z4642,Z7764,Z1117⟩,⟨Z1949,Z5531,Z1949,Z1949⟩,⟨(R u117 Z2749 117),(R Z6310 u80 80),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3830,Z7232,(R u78 Z472 78)⟩,⟨Z1325,(R (R (R Z4986 u15 15) u32 32) u96 96),Z1325,Z1325⟩,⟨(R u112 Z2076 112),Z5675,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2921 57),Z6470,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4186,(R Z7432 u80 80),(R u78 Z687 78)⟩,⟨Z1473,Z5137,Z1473,Z1473⟩,⟨Z2316,Z5864,Z2316,Z2316⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6662,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3493,Z6912,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z978 4),Z4480,Z7644,(R u4 Z978 4)⟩,⟨Z1818,Z5410,Z1818,Z1818⟩,⟨Z2634,Z6162,Z2634,Z2634⟩⟩,⟨⟨Z304,Z3696,Z7109,Z304⟩,⟨Z1151,Z4714,Z7805,Z1151⟩,⟨Z1977,(R (R Z5596 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u117 Z2782 117),(R Z6340 u80 80),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z535,Z3880,Z7274,Z535⟩,⟨Z1348,(R Z5010 u15 15),Z1348,Z1348⟩,⟨Z2154,(R Z5715 u106 106),Z2154,Z2154⟩,⟨(R u121 Z2941 121),Z6510,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z747,(R Z4252 u87 87),(R Z7469 u80 80),Z747⟩,⟨Z1518,(R (R Z5202 u87 87) u114 114),Z1518,Z1518⟩,⟨Z2353,Z5990,Z2353,Z2353⟩,⟨(R u64 Z3221 64),(R Z6733 u80 80),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3548,Z6962,(R u68 Z159 68)⟩,⟨(R u68 Z1015 68),(R Z4532 u114 114),Z7670,(R u68 Z1015 68)⟩,⟨(R u68 Z1859 68),(R Z5444 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2691 u60 60),Z6208,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u4 Z351 4),Z3735,Z7146,(R u4 Z351 4)⟩,⟨(R Z1234 u96 96),(R (R (R Z4927 u15 15) u87 87) u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2010,(R (R (R Z5616 u32 32) u96 96) u106 106),Z2010,Z2010⟩,⟨(R u53 Z2822 53),Z6394,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4058 u15 15),Z7370,(R u4 Z566 4)⟩,⟨Z1378,(R (R Z5045 u15 15) u114 114),Z1378,Z1378⟩,⟨Z2217,(R Z5763 u106 106),Z2217,Z2217⟩,⟨(R u57 Z3010 57),Z6558,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z811,Z4364,Z7499,Z811⟩,⟨Z1571,(R (R (R Z5245 u32 32) u87 87) u96 96),Z1571,Z1571⟩,⟨Z2413,Z6034,Z2413,Z2413⟩,⟨Z3321,(R Z6782 u80 80),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3385,Z6823,(R u1 Z15 1)⟩,⟨Z892,(R (R (R Z4432 u32 32) u96 96) u106 106),Z7562,Z892⟩,⟨Z1720,Z5326,Z1720,Z1720⟩,⟨Z2447,Z6084,Z2447,Z2447⟩⟩,⟨⟨(R u1 Z186 1),Z3613,Z7032,(R u1 Z186 1)⟩,⟨Z1090,Z4592,Z7728,Z1090⟩,⟨Z1919,Z5508,Z1919,Z1919⟩,⟨(R u53 Z2736 53),Z6274,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3795,(R Z7198 u80 80),(R u65 Z428 65)⟩,⟨Z1300,(R Z4962 u15 15),Z1300,Z1300⟩,⟨(R Z2056 u48 48),(R (R Z5649 u32 32) u96 96),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2898,Z6450,Z2898,Z2898⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4137 u32 32) u96 96),(R Z7417 u80 80),(R u78 Z634 78)⟩,⟨(R u124 Z1435 124),(R (R Z5115 u32 32) u96 96),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R Z2268 u48 48) u60 60),Z5816,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨(R u124 Z3093 124),Z6632,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3445,Z6859,(R u65 Z33 65)⟩,⟨Z945,(R (R Z4461 u32 32) u96 96),Z7601,Z945⟩,⟨Z1787,(R Z5357 u114 114),Z1787,Z1787⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6130,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z251,Z3671,(R Z7078 u80 80),Z251⟩,⟨Z1123,(R Z4674 u114 114),Z7778,Z1123⟩,⟨Z1961,(R Z5572 u114 114),Z1961,Z1961⟩,⟨Z2753,(R Z6318 u80 80),Z2753,Z2753⟩⟩,⟨⟨(R Z514 u15 15),Z3839,Z7242,(R Z514 u15 15)⟩,⟨Z1330,(R Z4991 u15 15),Z1330,Z1330⟩,⟨(R u57 Z2089 57),Z5683,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2929 57),Z6476,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z697 78),(R (R (R Z4204 u32 32) u87 87) u96 96),(R Z7439 u80 80),(R u78 Z697 78)⟩,⟨Z1479,Z5163,Z1479,Z1479⟩,⟨Z2321,Z5954,Z2321,Z2321⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6678,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3501,(R Z6933 u80 80),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z986 4),Z4500,Z7648,(R u4 Z986 4)⟩,⟨(R u4 Z1828 4),(R Z5421 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2648,Z6178,Z2648,Z2648⟩⟩,⟨⟨Z329,Z3713,Z7114,Z329⟩,⟨Z1186,Z4731,Z7812,Z1186⟩,⟨Z1985,(R (R Z5600 u32 32) u96 96),Z1985,Z1985⟩,⟨(R u117 Z2789 117),Z6358,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z543,Z3884,Z7283,Z543⟩,⟨Z1359,(R (R Z5016 u15 15) u106 106),Z1359,Z1359⟩,⟨Z2190,(R Z5726 u114 114),Z2190,Z2190⟩,⟨(R u121 Z2945 121),Z6524,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z751,(R (R Z4264 u32 32) u96 96),(R Z7476 u80 80),Z751⟩,⟨(R u78 Z1532 78),(R Z5217 u87 87),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R Z2374 u14 14) u48 48),Z6000,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,⟨(R Z3258 u128 128),Z6742,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3568,Z6972,(R u68 Z163 68)⟩,⟨(R u53 Z1027 53),Z4546,Z7676,(R u53 Z1027 53)⟩,⟨(R u68 Z1864 68),Z5453,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2699,Z6216,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z366 68),Z3741,Z7159,(R u68 Z366 68)⟩,⟨(R u57 Z1248 57),(R (R Z4935 u15 15) u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2021,(R (R Z5621 u32 32) u96 96),Z2021,Z2021⟩,⟨(R u117 Z2843 117),Z6406,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4070 u15 15) u32 32) u96 96),Z7384,(R u68 Z586 68)⟩,⟨Z1389,(R Z5056 u15 15),Z1389,Z1389⟩,⟨Z2222,(R (R Z5777 u106 106) u114 114),Z2222,Z2222⟩,⟨(R u57 Z3014 57),Z6574,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z833,(R (R Z4372 u32 32) u96 96),Z7504,Z833⟩,⟨Z1598,(R Z5256 u87 87),Z1598,Z1598⟩,⟨(R u112 Z2428 112),(R Z6044 u80 80),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3331,(R Z6787 u80 80),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3413,Z6829,(R u65 Z21 65)⟩,⟨(R Z913 u114 114),(R (R Z4437 u32 32) u96 96),Z7572,(R Z913 u114 114)⟩,⟨Z1729,Z5339,Z1729,Z1729⟩,⟨(R u112 Z2485 112),Z6094,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u65 Z207 65),Z3627,Z7049,(R u65 Z207 65)⟩,⟨Z1101,Z4608,Z7742,Z1101⟩,⟨Z1933,(R (R Z5512 u32 32) u96 96),Z1933,Z1933⟩,⟨(R u117 Z2740 117),Z6286,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z440,Z3803,Z7211,Z440⟩,⟨Z1310,(R Z4975 u15 15),Z1310,Z1310⟩,⟨(R u112 Z2064 112),Z5659,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2907 u128 128),Z6458,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z639,Z4142,(R Z7423 u80 80),Z639⟩,⟨Z1448,(R (R Z5119 u32 32) u96 96),Z1448,Z1448⟩,⟨(R u124 Z2278 124),Z5831,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6640,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3471,Z6879,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z964 u87 87),(R (R Z4465 u32 32) u96 96),Z7620,(R Z964 u87 87)⟩,⟨Z1799,(R (R Z5376 u106 106) u114 114),Z1799,Z1799⟩,⟨Z2576,Z6142,Z2576,Z2576⟩⟩,⟨⟨(R u78 Z263 78),Z3682,Z7087,(R u78 Z263 78)⟩,⟨Z1127,(R Z4690 u114 114),Z7787,Z1127⟩,⟨Z1968,Z5586,Z1968,Z1968⟩,⟨(R u53 Z2757 53),(R Z6326 u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z520,Z3866,Z7251,Z520⟩,⟨Z1336,(R Z4997 u15 15),Z1336,Z1336⟩,⟨(R u121 Z2125 121),(R Z5696 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2933 121),Z6481,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z4220 u87 87),(R Z7451 u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1496,Z5186,Z1496,Z1496⟩,⟨Z2334,Z5966,Z2334,Z2334⟩,⟨(R u64 Z3174 64),Z6690,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3530,(R Z6939 u80 80),(R u4 Z146 4)⟩,⟨(R u68 Z999 68),Z4510,Z7656,(R u68 Z999 68)⟩,⟨(R u4 Z1836 4),(R (R (R Z5433 u32 32) u96 96) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2663,Z6186,Z2663,Z2663⟩⟩,⟨⟨Z334,Z3721,Z7122,Z334⟩,⟨(R Z1208 u32 32),(R Z4907 u15 15),Z7823,(R Z1208 u32 32)⟩,⟨Z1998,(R (R Z5606 u32 32) u96 96),Z1998,Z1998⟩,⟨(R u53 Z2808 53),Z6368,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3889,Z7307,(R u4 Z551 4)⟩,⟨Z1368,(R Z5025 u15 15),Z1368,Z1368⟩,⟨Z2196,(R Z5741 u114 114),Z2196,Z2196⟩,⟨(R u57 Z2953 57),Z6542,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z755 u80 80),Z4308,(R Z7484 u80 80),(R Z755 u80 80)⟩,⟨(R u78 Z1543 78),(R (R (R Z5235 u32 32) u87 87) u96 96),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u78 Z2383 78),Z6008,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3263,Z6754,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3581,Z6986,(R u68 Z167 68)⟩,⟨(R u53 Z1038 53),(R Z4556 u106 106),Z7688,(R u53 Z1038 53)⟩,⟨(R u53 Z1879 53),(R Z5472 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u124 Z2710 124),Z6226,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u68 Z379 68),Z3763,Z7170,(R u68 Z379 68)⟩,⟨(R u121 Z1271 121),(R (R (R Z4939 u15 15) u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2027,(R (R Z5627 u32 32) u96 96),Z2027,Z2027⟩,⟨Z2865,Z6418,Z2865,Z2865⟩⟩,⟨⟨Z599,(R (R Z4084 u15 15) u106 106),(R Z7398 u80 80),Z599⟩,⟨Z1393,(R Z5072 u87 87),Z1393,Z1393⟩,⟨Z2233,(R Z5785 u106 106),Z2233,Z2233⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6584,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u65 Z849 65),Z4416,Z7510,(R u65 Z849 65)⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z5267 u87 87),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R u112 Z2432 112),Z6054,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3352,Z6793,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3420,Z6835,(R u65 Z25 65)⟩,⟨Z917,(R (R (R Z4446 u32 32) u96 96) u114 114),Z7579,Z917⟩,⟨Z1738,(R (R Z5343 u32 32) u96 96),Z1738,Z1738⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),(R Z6110 u80 80),(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u65 Z214 65),Z3639,(R Z7068 u80 80),(R u65 Z214 65)⟩,⟨Z1108,(R Z4628 u114 114),Z7751,Z1108⟩,⟨Z1942,(R (R Z5517 u32 32) u96 96),Z1942,Z1942⟩,⟨(R u117 Z2744 117),(R Z6301 u80 80),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z462 u14 14),Z3809,Z7222,(R Z462 u14 14)⟩,⟨Z1317,(R (R (R (R Z4981 u15 15) u32 32) u96 96) u106 106),Z1317,Z1317⟩,⟨(R u112 Z2070 112),(R (R Z5666 u106 106) u114 114),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2911 u128 128),Z6464,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u78 Z683 78),Z4174,(R Z7428 u80 80),(R u78 Z683 78)⟩,⟨Z1469,(R (R Z5125 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2299,(R Z5855 u114 114),Z2299,Z2299⟩,⟨Z3105,Z6654,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3477,Z6903,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z969 u87 87),Z4470,Z7637,(R Z969 u87 87)⟩,⟨Z1814,(R Z5391 u114 114),Z1814,Z1814⟩,⟨Z2613,Z6150,Z2613,Z2613⟩⟩,⟨⟨Z277,Z3690,Z7098,Z277⟩,⟨Z1135,Z4703,Z7799,Z1135⟩,⟨Z1973,(R (R Z5590 u32 32) u96 96),Z1973,Z1973⟩,⟨(R u53 Z2761 53),(R Z6333 u80 80),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z526,Z3875,Z7261,Z526⟩,⟨Z1340,(R (R Z5002 u15 15) u106 106),Z1340,Z1340⟩,⟨Z2140,Z5703,Z2140,Z2140⟩,⟨(R u121 Z2937 121),Z6494,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z743,(R Z4236 u87 87),(R Z7463 u80 80),Z743⟩,⟨Z1500,(R Z5197 u87 87),Z1500,Z1500⟩,⟨Z2345,Z5978,Z2345,Z2345⟩,⟨(R Z3207 u128 128),(R Z6716 u80 80),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3539,(R Z6944 u80 80),(R u4 Z155 4)⟩,⟨(R u68 Z1008 68),(R Z4516 u106 106),Z7665,(R u68 Z1008 68)⟩,⟨(R u68 Z1851 68),(R (R Z5438 u32 32) u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2669,Z6198,Z2669,Z2669⟩⟩,⟨⟨(R u4 Z341 4),Z3729,Z7131,(R u4 Z341 4)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z4920 u15 15),Z7840,(R (R Z1230 u87 87) u96 96)⟩,⟨Z2005,(R (R (R (R Z5611 u32 32) u96 96) u106 106) u114 114),Z2005,Z2005⟩,⟨(R u53 Z2818 53),Z6378,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z3922 u32 32) u96 96),Z7341,(R u4 Z560 4)⟩,⟨Z1373,(R Z5032 u15 15),Z1373,Z1373⟩,⟨Z2210,Z5752,Z2210,Z2210⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6550,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R Z4318 u32 32) u96 96),Z7493,(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1553,(R (R (R Z5239 u32 32) u87 87) u96 96),Z1553,Z1553⟩,⟨(R u112 (R u78 Z2390 78) 112),Z6018,(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,⟨(R u64 (R (R (R Z3289 u32 32) u48 48) u60 60) 64),Z6760,(R u64 (R (R (R Z3289 u32 32) u48 48) u60 60) 64),(R u64 (R (R (R Z3289 u32 32) u48 48) u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3586,Z7002,(R u68 Z171 68)⟩,⟨(R u117 Z1059 117),(R Z4570 u106 106),Z7699,(R u117 Z1059 117)⟩,⟨(R u117 Z1903 117),Z5484,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2725 53),Z6242,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3780,Z7184,(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R Z4950 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2031,(R (R (R Z5638 u32 32) u96 96) u114 114),Z2031,Z2031⟩,⟨(R u64 Z2877 64),Z6428,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4104 u15 15),(R Z7404 u80 80),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1418 u60 60),Z5080,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2238,Z5795,Z2238,Z2238⟩,⟨(R u121 Z3038 121),Z6608,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z864,(R (R Z4422 u32 32) u96 96),Z7523,Z864⟩,⟨Z1680,(R Z5287 u87 87),Z1680,Z1680⟩,⟨(R u112 Z2436 112),Z6064,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3359,Z6808,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3380,Z6819,(R u1 Z12 1)⟩,⟨Z887,(R (R (R Z4429 u32 32) u96 96) u106 106),Z7553,Z887⟩,⟨(R u65 Z1700 65),(R Z5312 u87 87),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2444,Z6078,Z2444,Z2444⟩⟩,⟨⟨(R u1 Z176 1),Z3595,Z7013,(R u1 Z176 1)⟩,⟨Z1082,(R Z4584 u106 106),Z7719,Z1082⟩,⟨(R u117 Z1913 117),(R Z5498 u114 114),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2731 53),Z6262,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3787,(R Z7194 u80 80),(R u65 Z422 65)⟩,⟨Z1294,(R (R Z4956 u15 15) u106 106),Z1294,Z1294⟩,⟨(R Z2052 u48 48),(R (R Z5645 u32 32) u96 96),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2892,Z6440,Z2892,Z2892⟩⟩,⟨⟨(R u78 Z631 78),(R Z4118 u15 15),(R Z7411 u80 80),(R u78 Z631 78)⟩,⟨(R u124 Z1424 124),Z5101,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R Z2264 u48 48),Z5810,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u124 Z3087 124),Z6618,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3428,Z6850,(R u65 Z30 65)⟩,⟨Z940,(R (R Z4453 u32 32) u96 96),Z7597,Z940⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R Z5350 u32 32) u96 96),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6122,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z244,Z3647,(R Z7074 u80 80),Z244⟩,⟨Z1119,Z4644,Z7772,Z1119⟩,⟨Z1952,(R Z5532 u106 106),Z1952,Z1952⟩,⟨(R u117 Z2750 117),(R Z6312 u80 80),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z478 78),Z3833,Z7233,(R u78 Z478 78)⟩,⟨Z1326,(R (R (R Z4987 u15 15) u32 32) u96 96),Z1326,Z1326⟩,⟨Z2079,Z5679,Z2079,Z2079⟩,⟨(R u57 Z2926 57),Z6471,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z688 78),Z4187,(R Z7434 u80 80),(R u78 Z688 78)⟩,⟨Z1474,Z5146,Z1474,Z1474⟩,⟨Z2318,Z5868,Z2318,Z2318⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6664,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3495,Z6913,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z980 4),Z4482,Z7645,(R u4 Z980 4)⟩,⟨(R u4 Z1822 4),Z5414,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2635,Z6170,Z2635,Z2635⟩⟩,⟨⟨Z316,Z3707,Z7110,Z316⟩,⟨Z1153,Z4718,Z7806,Z1153⟩,⟨Z1981,(R (R Z5597 u32 32) u96 96),Z1981,Z1981⟩,⟨(R u117 Z2783 117),(R Z6342 u80 80),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z538,Z3881,Z7279,Z538⟩,⟨Z1349,(R Z5011 u15 15),Z1349,Z1349⟩,⟨Z2157,(R Z5716 u106 106),Z2157,Z2157⟩,⟨(R u121 Z2942 121),Z6512,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z748,(R (R Z4261 u32 32) u96 96),(R Z7470 u80 80),Z748⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5203 u87 87),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2354,Z5994,Z2354,Z2354⟩,⟨Z3237,Z6734,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3550,Z6964,(R u68 Z160 68)⟩,⟨(R u68 Z1016 68),Z4536,Z7671,(R u68 Z1016 68)⟩,⟨(R u68 Z1860 68),Z5446,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2692 u60 60),Z6210,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u4 Z352 4),Z3737,Z7148,(R u4 Z352 4)⟩,⟨Z1235,(R (R Z4929 u15 15) u87 87),Z1235,Z1235⟩,⟨Z2012,(R (R Z5617 u32 32) u96 96),Z2012,Z2012⟩,⟨(R u117 Z2833 117),Z6401,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4064 u15 15),Z7371,(R u68 Z574 68)⟩,⟨Z1379,(R (R Z5046 u15 15) u114 114),Z1379,Z1379⟩,⟨Z2219,(R Z5766 u106 106),Z2219,Z2219⟩,⟨(R u57 Z3011 57),Z6560,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4368,Z7501,(R u1 Z814 1)⟩,⟨Z1591,(R (R (R Z5246 u32 32) u87 87) u96 96),Z1591,Z1591⟩,⟨Z2415,Z6036,Z2415,Z2415⟩,⟨Z3323,(R Z6783 u80 80),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3386,Z6825,(R u1 Z16 1)⟩,⟨Z895,(R (R Z4433 u32 32) u96 96),Z7567,Z895⟩,⟨Z1723,(R (R Z5327 u32 32) u96 96),Z1723,Z1723⟩,⟨Z2453,Z6088,Z2453,Z2453⟩⟩,⟨⟨(R u1 Z187 1),Z3620,(R Z7038 u80 80),(R u1 Z187 1)⟩,⟨Z1093,(R Z4600 u114 114),Z7733,Z1093⟩,⟨Z1924,(R (R Z5509 u32 32) u96 96),Z1924,Z1924⟩,⟨(R u117 Z2737 117),Z6277,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3799,(R Z7200 u80 80),(R u65 Z430 65)⟩,⟨Z1302,(R Z4965 u15 15),Z1302,Z1302⟩,⟨(R u112 Z2058 112),(R (R Z5652 u32 32) u96 96),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2901,Z6453,Z2901,Z2901⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4138 u32 32) u96 96),(R Z7418 u80 80),(R u78 Z635 78)⟩,⟨(R u124 Z1436 124),(R (R Z5116 u32 32) u96 96),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u124 (R u112 Z2274 112) 124),(R Z5823 u114 114),(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨(R u124 Z3094 124),Z6634,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3446,Z6864,(R u65 Z34 65)⟩,⟨Z947,(R (R Z4462 u32 32) u96 96),Z7606,Z947⟩,⟨Z1788,Z5362,Z1788,Z1788⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6134,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z254 u14 14),Z3674,(R Z7080 u80 80),(R Z254 u14 14)⟩,⟨Z1124,(R Z4676 u114 114),Z7779,Z1124⟩,⟨Z1963,(R Z5575 u114 114),Z1963,Z1963⟩,⟨(R u53 Z2754 53),(R Z6320 u80 80),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3840,Z7243,(R Z515 u15 15)⟩,⟨Z1331,(R (R Z4992 u15 15) u106 106),Z1331,Z1331⟩,⟨(R u57 Z2095 57),Z5685,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2930 121),Z6477,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4206 u87 87),(R Z7440 u80 80),(R u78 Z698 78)⟩,⟨Z1485,Z5164,Z1485,Z1485⟩,⟨Z2323,Z5956,Z2323,Z2323⟩,⟨Z3158,Z6680,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3503,(R Z6934 u80 80),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z987 4),Z4506,Z7649,(R u4 Z987 4)⟩,⟨(R u4 Z1831 4),Z5430,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2649,Z6182,Z2649,Z2649⟩⟩,⟨⟨(R Z330 u87 87),Z3716,Z7115,(R Z330 u87 87)⟩,⟨(R Z1203 u32 32),Z4732,Z7813,(R Z1203 u32 32)⟩,⟨Z1986,(R (R (R Z5602 u32 32) u96 96) u114 114),Z1986,Z1986⟩,⟨(R Z2805 u114 114),Z6362,(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨Z544,Z3885,Z7288,Z544⟩,⟨Z1363,(R (R Z5019 u15 15) u106 106),Z1363,Z1363⟩,⟨Z2193,Z5728,Z2193,Z2193⟩,⟨Z2946,Z6526,Z2946,Z2946⟩⟩,⟨⟨(R Z752 u80 80),Z4272,(R Z7477 u80 80),(R Z752 u80 80)⟩,⟨Z1533,(R Z5220 u87 87),Z1533,Z1533⟩,⟨(R u112 Z2376 112),Z6002,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3259 u128 128),Z6746,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3574,Z6976,(R u68 Z164 68)⟩,⟨(R u53 Z1030 53),Z4548,Z7678,(R u53 Z1030 53)⟩,⟨Z1865,Z5463,Z1865,Z1865⟩,⟨(R u124 Z2700 124),Z6218,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u68 Z367 68),Z3743,Z7161,(R u68 Z367 68)⟩,⟨(R u121 Z1265 121),(R (R Z4936 u15 15) u87 87),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2024,(R (R Z5623 u32 32) u96 96),Z2024,Z2024⟩,⟨(R u117 Z2844 117),Z6410,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4072 u15 15) u32 32) u96 96),Z7385,(R u68 Z587 68)⟩,⟨Z1390,(R Z5058 u87 87),Z1390,Z1390⟩,⟨Z2223,(R (R Z5778 u106 106) u114 114),Z2223,Z2223⟩,⟨(R u57 Z3015 57),Z6578,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4374,Z7506,(R u65 Z840 65)⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z5257 u87 87),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R u112 Z2429 112),Z6046,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3337,(R Z6788 u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3415,Z6831,(R u65 Z22 65)⟩,⟨(R Z914 u114 114),(R (R Z4438 u32 32) u96 96),Z7574,(R Z914 u114 114)⟩,⟨Z1734,(R (R Z5340 u32 32) u96 96),Z1734,Z1734⟩,⟨(R u112 Z2491 112),Z6102,(R u112 Z2491 112),(R u112 Z2491 112)⟩⟩,⟨⟨(R u65 Z208 65),Z3629,Z7051,(R u65 Z208 65)⟩,⟨Z1103,Z4616,Z7745,Z1103⟩,⟨Z1935,(R (R Z5513 u32 32) u96 96),Z1935,Z1935⟩,⟨(R u117 Z2741 117),(R Z6294 u80 80),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z450,Z3805,Z7217,Z450⟩,⟨Z1313,(R Z4977 u15 15),Z1313,Z1313⟩,⟨(R u112 Z2065 112),Z5661,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2908,Z6460,Z2908,Z2908⟩⟩,⟨⟨Z640,(R Z4150 u106 106),(R Z7424 u80 80),Z640⟩,⟨Z1450,(R (R (R Z5121 u32 32) u96 96) u114 114),Z1450,Z1450⟩,⟨(R u124 (R u112 Z2285 112) 124),Z5833,(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨(R (R u124 Z3101 124) u128 128),Z6642,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3472,Z6889,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z966 u87 87),(R (R Z4466 u32 32) u96 96),Z7628,(R Z966 u87 87)⟩,⟨Z1803,(R Z5381 u106 106),Z1803,Z1803⟩,⟨Z2581,Z6144,Z2581,Z2581⟩⟩,⟨⟨(R u78 Z268 78),Z3683,Z7089,(R u78 Z268 78)⟩,⟨Z1128,(R Z4692 u114 114),Z7788,Z1128⟩,⟨Z1969,(R (R Z5587 u32 32) u96 96),Z1969,Z1969⟩,⟨(R u53 Z2758 53),(R Z6328 u80 80),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z522,Z3868,Z7253,Z522⟩,⟨Z1337,(R Z4998 u15 15),Z1337,Z1337⟩,⟨(R u121 Z2126 121),(R Z5697 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2934 121),Z6482,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z4222 u87 87),(R Z7457 u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1497,Z5189,Z1497,Z1497⟩,⟨Z2336,(R Z5970 u80 80),Z2336,Z2336⟩,⟨Z3183,Z6692,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3531,(R Z6940 u80 80),(R u4 Z152 4)⟩,⟨(R u68 Z1002 68),Z4511,Z7660,(R u68 Z1002 68)⟩,⟨(R u4 Z1837 4),(R (R Z5434 u32 32) u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2665,Z6188,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z335 4),Z3725,Z7124,(R u4 Z335 4)⟩,⟨Z1221,(R (R (R Z4908 u15 15) u32 32) u96 96),Z7828,Z1221⟩,⟨Z2001,(R (R Z5607 u32 32) u96 96),Z2001,Z2001⟩,⟨(R u53 Z2809 53),Z6370,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3890,Z7333,(R u4 Z554 4)⟩,⟨Z1369,(R Z5027 u15 15),Z1369,Z1369⟩,⟨Z2198,(R Z5742 u114 114),Z2198,Z2198⟩,⟨(R u57 Z2954 57),Z6544,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z756 u80 80),Z4309,Z7489,(R Z756 u80 80)⟩,⟨(R u78 Z1545 78),(R (R (R Z5236 u32 32) u87 87) u96 96),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u78 Z2384 78),Z6010,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u64 Z3266 64),Z6756,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3582,Z6995,(R u68 Z168 68)⟩,⟨(R u53 Z1041 53),(R Z4558 u106 106),Z7691,(R u53 Z1041 53)⟩,⟨(R u53 Z1885 53),Z5476,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2715 u114 114),(R Z6234 u80 80),(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R Z384 u80 80),Z3775,Z7176,(R Z384 u80 80)⟩,⟨(R u121 Z1274 121),(R (R Z4942 u15 15) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2028,(R (R Z5628 u32 32) u96 96),Z2028,Z2028⟩,⟨(R u64 Z2873 64),Z6422,(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨Z618,(R Z4088 u15 15),(R Z7399 u80 80),Z618⟩,⟨Z1394,(R (R Z5075 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2234,(R Z5788 u106 106),Z2234,Z2234⟩,⟨(R u124 (R u121 Z3029 121) 124),Z6594,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u65 Z851 65),Z4418,Z7516,(R u65 Z851 65)⟩,⟨(R (R Z1604 u87 87) u96 96),(R (R Z5273 u87 87) u106 106),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u112 Z2433 112),Z6058,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3353,Z6798,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3422,Z6839,(R u65 Z26 65)⟩,⟨Z924,(R (R (R Z4447 u32 32) u96 96) u114 114),Z7582,Z924⟩,⟨(R Z1760 u106 106),(R (R Z5344 u32 32) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),(R Z6112 u80 80),(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u65 Z218 65),Z3641,(R Z7069 u80 80),(R u65 Z218 65)⟩,⟨Z1113,Z4630,Z7756,Z1113⟩,⟨Z1943,(R (R Z5519 u32 32) u96 96),Z1943,Z1943⟩,⟨(R u117 Z2745 117),(R Z6302 u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z464,Z3823,Z7223,Z464⟩,⟨Z1319,(R (R (R Z4982 u15 15) u32 32) u96 96),Z1319,Z1319⟩,⟨(R u112 Z2071 112),(R Z5667 u106 106),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2916 57),Z6466,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4182,(R Z7429 u80 80),(R u78 Z684 78)⟩,⟨Z1470,(R (R Z5126 u32 32) u96 96),Z1470,Z1470⟩,⟨Z2300,(R Z5856 u114 114),Z2300,Z2300⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6656,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3488,Z6905,(R u68 (R u65 Z65 65) 68)⟩,⟨Z970,Z4472,Z7639,Z970⟩,⟨Z1815,Z5395,Z1815,Z1815⟩,⟨Z2621,Z6152,Z2621,Z2621⟩⟩,⟨⟨Z281,Z3691,Z7101,Z281⟩,⟨Z1137,Z4704,Z7800,Z1137⟩,⟨Z1974,(R (R (R Z5592 u32 32) u96 96) u114 114),Z1974,Z1974⟩,⟨(R u53 Z2762 53),(R Z6334 u80 80),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z529,Z3876,Z7266,Z529⟩,⟨Z1341,(R Z5003 u15 15),Z1341,Z1341⟩,⟨Z2147,Z5704,Z2147,Z2147⟩,⟨(R u121 Z2938 121),Z6502,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z744,(R Z4248 u87 87),(R Z7464 u80 80),Z744⟩,⟨Z1505,(R (R Z5198 u87 87) u106 106),Z1505,Z1505⟩,⟨Z2346,Z5981,Z2346,Z2346⟩,⟨(R Z3208 u128 128),Z6719,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3540,Z6949,(R u4 Z156 4)⟩,⟨(R u68 Z1010 68),Z4520,Z7667,(R u68 Z1010 68)⟩,⟨(R u68 Z1853 68),(R (R Z5439 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2678,Z6202,Z2678,Z2678⟩⟩,⟨⟨(R u4 Z345 4),Z3730,Z7135,(R u4 Z345 4)⟩,⟨(R Z1231 u87 87),(R (R Z4921 u15 15) u87 87),Z7844,(R Z1231 u87 87)⟩,⟨Z2007,(R (R (R Z5612 u32 32) u96 96) u106 106),Z2007,Z2007⟩,⟨(R u53 Z2819 53),Z6382,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3970,Z7347,(R u4 Z561 4)⟩,⟨Z1374,(R Z5034 u15 15),Z1374,Z1374⟩,⟨Z2212,(R Z5759 u106 106),Z2212,Z2212⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6552,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R Z4320 u32 32) u96 96),Z7494,(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1564,(R (R (R (R Z5241 u32 32) u87 87) u96 96) u114 114),Z1564,Z1564⟩,⟨(R u78 Z2394 78),Z6022,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u64 (R (R (R Z3290 u32 32) u48 48) u60 60) 64),Z6773,(R u64 (R (R (R Z3290 u32 32) u48 48) u60 60) 64),(R u64 (R (R (R Z3290 u32 32) u48 48) u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3589,Z7005,(R u68 Z172 68)⟩,⟨(R u117 Z1067 117),(R Z4572 u106 106),Z7701,(R u117 Z1067 117)⟩,⟨(R u117 Z1905 117),Z5486,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2726 53),Z6245,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3782,(R Z7188 u80 80),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z4951 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2033,(R (R (R Z5639 u32 32) u96 96) u114 114),Z2033,Z2033⟩,⟨Z2878,Z6430,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z626 78),(R Z4106 u15 15),(R Z7405 u80 80),(R u78 Z626 78)⟩,⟨(R (R Z1419 u32 32) u60 60),Z5083,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2239,(R Z5802 u114 114),Z2239,Z2239⟩,⟨(R u121 Z3039 121),Z6610,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z873,(R (R Z4424 u32 32) u96 96),Z7525,Z873⟩,⟨(R u65 Z1689 65),(R Z5290 u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 Z2437 112),Z6070,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3372,Z6810,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3382,Z6821,(R u1 Z13 1)⟩,⟨Z888,(R (R (R Z4430 u32 32) u96 96) u106 106),Z7555,Z888⟩,⟨(R u65 Z1703 65),(R (R Z5314 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2445,Z6080,Z2445,Z2445⟩⟩,⟨⟨(R u1 Z180 1),Z3596,Z7016,(R u1 Z180 1)⟩,⟨Z1087,(R Z4586 u106 106),Z7720,Z1087⟩,⟨(R u117 Z1914 117),Z5502,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2732 53),Z6266,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3789,(R Z7196 u80 80),(R u65 Z424 65)⟩,⟨Z1296,(R (R Z4960 u15 15) u114 114),Z1296,Z1296⟩,⟨(R Z2054 u48 48),(R (R Z5646 u32 32) u96 96),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z2895,Z6442,Z2895,Z2895⟩⟩,⟨⟨(R u78 Z632 78),(R Z4120 u15 15),(R Z7415 u80 80),(R u78 Z632 78)⟩,⟨(R u124 Z1429 124),(R (R Z5102 u32 32) u96 96),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2266 u60 60),Z5812,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3088 124),Z6622,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3430,Z6852,(R u65 Z31 65)⟩,⟨Z941,(R (R Z4454 u32 32) u96 96),Z7598,Z941⟩,⟨Z1765,(R (R Z5351 u32 32) u96 96),Z1765,Z1765⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6124,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R Z249 u14 14),Z3649,(R Z7076 u80 80),(R Z249 u14 14)⟩,⟨Z1120,Z4646,Z7773,Z1120⟩,⟨Z1954,(R Z5542 u106 106),Z1954,Z1954⟩,⟨(R u117 Z2751 117),(R Z6314 u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3835,Z7234,(R Z490 u106 106)⟩,⟨Z1328,(R (R (R Z4989 u15 15) u32 32) u96 96),Z1328,Z1328⟩,⟨Z2083,(R Z5681 u114 114),Z2083,Z2083⟩,⟨(R u57 Z2927 57),Z6473,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4196 u87 87),(R Z7436 u80 80),(R u78 Z695 78)⟩,⟨Z1475,Z5147,Z1475,Z1475⟩,⟨Z2319,Z5871,Z2319,Z2319⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6666,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3496,Z6915,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z982 4),Z4494,Z7646,(R u4 Z982 4)⟩,⟨(R u4 Z1825 4),Z5417,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2639,(R Z6174 u80 80),Z2639,Z2639⟩⟩,⟨⟨Z322,Z3710,Z7111,Z322⟩,⟨Z1154,Z4719,Z7808,Z1154⟩,⟨Z1982,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1982,Z1982⟩,⟨(R u117 Z2787 117),Z6350,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z540,Z3882,Z7280,Z540⟩,⟨Z1355,(R (R Z5012 u15 15) u106 106),Z1355,Z1355⟩,⟨Z2161,Z5721,Z2161,Z2161⟩,⟨(R u121 Z2943 121),Z6518,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z749,(R (R Z4262 u32 32) u96 96),(R Z7472 u80 80),Z749⟩,⟨(R (R Z1523 u14 14) u32 32),(R Z5206 u87 87),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2356,Z5996,Z2356,Z2356⟩,⟨Z3256,Z6736,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3563,Z6965,(R u68 Z161 68)⟩,⟨Z1018,Z4538,Z7674,Z1018⟩,⟨(R u68 Z1862 68),Z5450,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u124 Z2697 124),Z6212,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u4 Z353 4),Z3738,Z7152,(R u4 Z353 4)⟩,⟨(R u57 Z1239 57),(R (R Z4932 u15 15) u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2013,(R (R (R Z5619 u32 32) u96 96) u114 114),Z2013,Z2013⟩,⟨(R u117 Z2834 117),Z6402,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4068 u15 15),Z7374,(R u68 Z580 68)⟩,⟨Z1384,(R Z5047 u15 15),Z1384,Z1384⟩,⟨Z2220,(R Z5767 u106 106),Z2220,Z2220⟩,⟨(R u57 Z3012 57),Z6562,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4369 u32 32) u96 96),Z7502,(R u1 Z817 1)⟩,⟨Z1592,(R (R Z5248 u87 87) u106 106),Z1592,Z1592⟩,⟨Z2418,Z6040,Z2418,Z2418⟩,⟨Z3325,(R Z6785 u80 80),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3390,Z6826,(R u1 Z18 1)⟩,⟨Z901,(R (R Z4434 u32 32) u96 96),Z7568,Z901⟩,⟨Z1724,Z5328,Z1724,Z1724⟩,⟨(R u112 Z2481 112),Z6090,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u65 Z202 65),Z3621,Z7042,(R u65 Z202 65)⟩,⟨Z1098,Z4604,Z7735,Z1098⟩,⟨Z1929,(R (R Z5510 u32 32) u96 96),Z1929,Z1929⟩,⟨(R u117 Z2738 117),Z6278,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3800,Z7202,(R u65 Z431 65)⟩,⟨Z1305,(R (R (R Z4966 u15 15) u32 32) u96 96),Z1305,Z1305⟩,⟨Z2059,(R Z5653 u106 106),Z2059,Z2059⟩,⟨Z2904,Z6454,Z2904,Z2904⟩⟩,⟨⟨Z637,(R (R Z4139 u32 32) u96 96),(R Z7419 u80 80),Z637⟩,⟨(R Z1441 u96 96),(R (R (R Z5117 u32 32) u96 96) u106 106),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u112 Z2275 112),(R Z5826 u114 114),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u124 Z3098 124),Z6636,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3469,Z6870,(R u4 (R u1 Z36 1) 4)⟩,⟨Z952,(R (R Z4463 u32 32) u96 96),Z7612,Z952⟩,⟨Z1789,Z5371,Z1789,Z1789⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6138,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u78 Z256 78),Z3675,Z7082,(R u78 Z256 78)⟩,⟨Z1125,(R Z4680 u114 114),Z7783,Z1125⟩,⟨Z1965,(R Z5576 u114 114),Z1965,Z1965⟩,⟨(R u53 Z2755 53),(R Z6322 u80 80),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z517,Z3854,Z7246,Z517⟩,⟨Z1334,(R Z4994 u15 15),Z1334,Z1334⟩,⟨(R u121 Z2121 121),Z5686,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2931 121),Z6478,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z4212 u87 87),(R Z7442 u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1487,Z5170,Z1487,Z1487⟩,⟨Z2325,Z5958,Z2325,Z2325⟩,⟨(R u64 Z3170 64),Z6682,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3505,(R Z6935 u80 80),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z989 4),Z4508,Z7650,(R u4 Z989 4)⟩,⟨(R u4 Z1833 4),(R (R Z5431 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2660,Z6184,Z2660,Z2660⟩⟩,⟨⟨(R Z332 u87 87),Z3718,Z7116,(R Z332 u87 87)⟩,⟨Z1205,(R Z4905 u15 15),Z7819,Z1205⟩,⟨Z1987,(R (R Z5603 u32 32) u96 96),Z1987,Z1987⟩,⟨Z2806,Z6364,Z2806,Z2806⟩⟩,⟨⟨Z546,Z3886,(R Z7295 u80 80),Z546⟩,⟨Z1366,(R (R Z5020 u15 15) u106 106),Z1366,Z1366⟩,⟨Z2194,Z5730,Z2194,Z2194⟩,⟨(R u57 Z2951 57),Z6536,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z753 u80 80),Z4280,(R Z7479 u80 80),(R Z753 u80 80)⟩,⟨(R u78 Z1534 78),(R (R (R Z5222 u32 32) u87 87) u96 96),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u112 Z2377 112),Z6004,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3260 u128 128),(R Z6749 u80 80),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3575,Z6978,(R u68 Z165 68)⟩,⟨(R u53 Z1032 53),Z4552,Z7682,(R u53 Z1032 53)⟩,⟨Z1871,(R Z5469 u106 106),Z1871,Z1871⟩,⟨(R u124 Z2701 124),Z6222,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u68 Z372 68),Z3750,Z7163,(R u68 Z372 68)⟩,⟨(R u121 Z1268 121),(R Z4937 u15 15),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2025,(R (R Z5624 u32 32) u96 96),Z2025,Z2025⟩,⟨(R u117 Z2846 117),Z6414,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4076 u15 15),Z7386,(R u68 Z592 68)⟩,⟨Z1391,(R Z5059 u87 87),Z1391,Z1391⟩,⟨Z2224,(R Z5781 u106 106),Z2224,Z2224⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6580,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4382 u106 106),Z7508,(R u65 Z843 65)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5263 u87 87),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u112 Z2430 112),Z6050,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3341,(R Z6789 u80 80),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,Z6833,(R u65 Z23 65)⟩,⟨(R Z915 u114 114),(R (R Z4440 u32 32) u96 96),Z7576,(R Z915 u114 114)⟩,⟨Z1735,(R (R Z5341 u32 32) u96 96),Z1735,Z1735⟩,⟨(R (R u112 Z2501 112) u128 128),Z6104,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩⟩,⟨⟨(R u65 Z212 65),Z3633,Z7056,(R u65 Z212 65)⟩,⟨Z1104,Z4618,Z7746,Z1104⟩,⟨Z1937,(R (R (R Z5515 u32 32) u96 96) u114 114),Z1937,Z1937⟩,⟨(R u117 Z2742 117),(R Z6298 u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z456,Z3806,Z7220,Z456⟩,⟨Z1315,(R (R (R Z4979 u15 15) u32 32) u96 96),Z1315,Z1315⟩,⟨Z2066,Z5662,Z2066,Z2066⟩,⟨(R Z2909 u128 128),Z6462,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z641,(R Z4152 u106 106),(R Z7426 u80 80),Z641⟩,⟨Z1452,(R (R Z5122 u32 32) u96 96),Z1452,Z1452⟩,⟨(R u124 (R u112 Z2287 112) 124),Z5834,(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨(R (R u124 Z3103 124) u128 128),Z6644,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3473,Z6895,(R u68 (R u65 Z62 65) 68)⟩,⟨Z967,(R (R Z4467 u32 32) u96 96),Z7633,Z967⟩,⟨Z1808,(R Z5384 u114 114),Z1808,Z1808⟩,⟨Z2582,Z6146,Z2582,Z2582⟩⟩,⟨⟨(R u78 Z269 78),Z3684,Z7093,(R u78 Z269 78)⟩,⟨Z1132,Z4694,Z7797,Z1132⟩,⟨Z1971,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1971,Z1971⟩,⟨(R u53 Z2759 53),(R Z6330 u80 80),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z523,Z3873,Z7255,Z523⟩,⟨Z1338,(R Z5000 u15 15),Z1338,Z1338⟩,⟨(R u121 Z2128 121),Z5700,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2935 121),Z6484,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R (R Z4232 u87 87) u114 114),(R Z7461 u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1498,Z5192,Z1498,Z1498⟩,⟨Z2342,(R Z5972 u80 80),Z2342,Z2342⟩,⟨(R Z3205 u128 128),Z6694,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3534,(R Z6941 u80 80),(R u4 Z153 4)⟩,⟨(R u68 Z1004 68),Z4512,Z7661,(R u68 Z1004 68)⟩,⟨(R u4 Z1838 4),(R (R Z5435 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2666,Z6190,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z339 4),Z3726,Z7125,(R u4 Z339 4)⟩,⟨Z1224,(R (R Z4911 u15 15) u106 106),Z7835,Z1224⟩,⟨Z2003,(R (R (R Z5608 u32 32) u96 96) u106 106),Z2003,Z2003⟩,⟨(R u53 Z2810 53),Z6372,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3891,Z7337,(R u4 Z555 4)⟩,⟨Z1370,(R Z5028 u15 15),Z1370,Z1370⟩,⟨Z2206,Z5746,Z2206,Z2206⟩,⟨(R u57 Z2955 57),Z6546,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4310,Z7491,(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u78 Z1546 78),(R (R (R (R Z5237 u32 32) u87 87) u96 96) u106 106),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u112 Z2388 112),Z6012,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u64 (R (R Z3285 u48 48) u60 60) 64),Z6758,(R u64 (R (R Z3285 u48 48) u60 60) 64),(R u64 (R (R Z3285 u48 48) u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3583,Z6997,(R u68 Z169 68)⟩,⟨(R u117 Z1056 117),(R Z4560 u106 106),Z7693,(R u117 Z1056 117)⟩,⟨(R u53 Z1891 53),Z5477,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2722 53),(R Z6236 u80 80),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z387,Z3776,Z7180,Z387⟩,⟨(R u121 Z1276 121),(R Z4944 u15 15),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2029,(R (R Z5630 u32 32) u96 96),Z2029,Z2029⟩,⟨(R u64 Z2874 64),Z6424,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨Z619,(R Z4092 u15 15),(R Z7400 u80 80),Z619⟩,⟨(R Z1415 u32 32),Z5077,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2236,Z5792,Z2236,Z2236⟩,⟨(R u121 Z3036 121),Z6602,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z854 65),Z4420,Z7518,(R u65 Z854 65)⟩,⟨Z1659,(R (R Z5275 u87 87) u106 106),Z1659,Z1659⟩,⟨(R u112 Z2434 112),Z6060,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3355,Z6800,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3424,Z6842,(R u65 Z27 65)⟩,⟨Z926,(R (R (R Z4448 u32 32) u96 96) u114 114),Z7586,Z926⟩,⟨(R Z1761 u114 114),(R (R (R Z5346 u32 32) u96 96) u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),Z6114,(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u65 Z219 65),Z3642,(R Z7070 u80 80),(R u65 Z219 65)⟩,⟨Z1114,Z4632,Z7757,Z1114⟩,⟨Z1945,(R (R Z5520 u32 32) u96 96),Z1945,Z1945⟩,⟨(R u117 Z2747 117),(R Z6306 u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z466 u14 14),Z3827,Z7227,(R Z466 u14 14)⟩,⟨Z1320,(R (R (R Z4983 u15 15) u32 32) u96 96),Z1320,Z1320⟩,⟨Z2072,(R Z5668 u106 106),Z2072,Z2072⟩,⟨(R u57 Z2917 57),Z6468,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z685 78),Z4183,(R Z7430 u80 80),(R u78 Z685 78)⟩,⟨Z1471,Z5134,Z1471,Z1471⟩,⟨Z2304,(R Z5859 u114 114),Z2304,Z2304⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6658,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨Z88,Z3489,Z6910,Z88⟩,⟨(R u4 Z973 4),(R Z4474 u106 106),Z7640,(R u4 Z973 4)⟩,⟨Z1816,(R Z5403 u114 114),Z1816,Z1816⟩,⟨Z2622,Z6154,Z2622,Z2622⟩⟩,⟨⟨(R Z302 u15 15),Z3692,Z7107,(R Z302 u15 15)⟩,⟨Z1141,Z4706,Z7801,Z1141⟩,⟨Z1975,(R (R Z5593 u32 32) u96 96),Z1975,Z1975⟩,⟨(R u53 Z2763 53),(R Z6336 u80 80),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z531,Z3877,Z7268,Z531⟩,⟨Z1346,(R Z5004 u15 15),Z1346,Z1346⟩,⟨Z2149,Z5707,Z2149,Z2149⟩,⟨(R u121 Z2939 121),Z6506,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z745,(R Z4250 u87 87),(R Z7466 u80 80),Z745⟩,⟨Z1507,(R Z5199 u87 87),Z1507,Z1507⟩,⟨Z2347,Z5982,Z2347,Z2347⟩,⟨Z3209,Z6725,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3546,Z6950,(R u4 Z157 4)⟩,⟨(R u68 Z1012 68),Z4522,Z7668,(R u68 Z1012 68)⟩,⟨(R u68 Z1854 68),(R (R Z5441 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2679,Z6204,Z2679,Z2679⟩⟩,⟨⟨(R u4 Z346 4),Z3732,Z7141,(R u4 Z346 4)⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R (R (R Z4924 u15 15) u32 32) u87 87) u96 96),Z7849,(R (R Z1232 u87 87) u96 96)⟩,⟨Z2008,(R (R (R Z5613 u32 32) u96 96) u106 106),Z2008,Z2008⟩,⟨(R u53 Z2820 53),Z6386,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4050 u15 15),Z7356,(R u4 Z563 4)⟩,⟨Z1375,(R Z5035 u15 15),Z1375,Z1375⟩,⟨Z2215,(R Z5760 u106 106),Z2215,Z2215⟩,⟨(R u121 Z2979 121),Z6554,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),Z4328,Z7495,(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨Z1566,(R (R (R Z5242 u32 32) u87 87) u96 96),Z1566,Z1566⟩,⟨Z2401,Z6030,Z2401,Z2401⟩,⟨Z3317,(R Z6780 u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3591,Z7006,(R u68 Z173 68)⟩,⟨(R u117 Z1069 117),(R Z4574 u106 106),Z7706,(R u117 Z1069 117)⟩,⟨(R u117 Z1907 117),Z5487,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2727 53),Z6246,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3783,(R Z7189 u80 80),(R u65 Z415 65)⟩,⟨Z1282,(R Z4952 u15 15),Z1282,Z1282⟩,⟨Z2034,(R (R (R Z5641 u32 32) u96 96) u114 114),Z2034,Z2034⟩,⟨(R u64 Z2879 64),Z6432,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4108 u15 15),(R Z7406 u80 80),(R u78 Z627 78)⟩,⟨(R (R Z1420 u32 32) u60 60),Z5088,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2240,(R Z5805 u114 114),Z2240,Z2240⟩,⟨(R u121 Z3040 121),Z6612,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z879,(R (R Z4425 u32 32) u96 96),Z7528,Z879⟩,⟨(R u65 Z1692 65),(R (R Z5298 u87 87) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2440,Z6072,Z2440,Z2440⟩,⟨Z3373,Z6812,Z3373,Z3373⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39414 ok39414)
