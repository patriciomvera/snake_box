import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s14730 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 109957605818432) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 61028197556239) (lf 14020088513050675347548) (lf 8321859608)) (node (node (lf 57727112241189) (lf 131949717749856) (lf 57727112241189) (lf 57727112241189)) (lf 761931) (lf 3375445) (lf 109955994992670)) (node (node (lf 7852204069) (lf 129749620228116) (lf 7852204069) (lf 7852204069)) (lf 66527500509225) (lf 13086752798) (lf 100059853537324)) (node (node (lf 69823216705567) (lf 5369200688) (lf 69823216705567) (lf 69823216705567)) (lf 62129454063665) (lf 1080966176089964602) (lf 8322023470))) (node (node (node (lf 22541666164743) (lf 136347495694400) (lf 22541666164743) (lf 22541666164743)) (lf 53331750395977) (lf 9408965512754617893054) (lf 102259682131992)) (node (node (lf 128655344099490) (lf 14160461872) (lf 128655344099490) (lf 128655344099490)) (lf 778319) (lf 3342703) (lf 927851479636181022)) (node (node (lf 1515577) (lf 90165322580004) (lf 1515577) (lf 1515577)) (lf 7449976939) (lf 900827139132686376) (lf 109955995140140)) (node (node (lf 1630403) (lf 1062947375842558002) (lf 1630403) (lf 1630403)) (lf 68727597867093) (lf 927851487487967304) (lf 136347495694382))) (node (node (node (lf 12282159251) (lf 927851482723237960) (lf 12282159251) (lf 12282159251)) (lf 134154714497220) (lf 3408153) (lf 109959484866584)) (node (node (lf 61026049777679) (lf 1062939679260966920) (lf 61026049777679) (lf 61026049777679)) (lf 1876131) (lf 3506557) (lf 131949717749790)) (node (node (lf 136901614297257) (lf 1098968476816998436) (lf 136901614297257) (lf 136901614297257)) (lf 131957302051044) (lf 8322048044) (lf 1080977167783411756)) (node (node (lf 13490512007) (lf 1071964470836232252) (lf 13490512007) (lf 13490512007)) (lf 8121147447) (lf 113262784675918) (lf 1080963973643862070))) (node (node (node (lf 1351843) (lf 113258019799116) (lf 1351843) (lf 1351843)) (lf 2023623) (lf 3506487) (lf 1144046255204073496)) (node (node (lf 1089971177395601554) (lf 129749620326408) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 15638241477) (lf 109964249595928) (lf 92367298609192)) (node (node (lf 68723839311917) (lf 140748897255466) (lf 68723839311917) (lf 68723839311917)) (lf 140203907735759) (lf 13087014958) (lf 837769590141796398)) (node (node (lf 118760746303684) (lf 140753326932048) (lf 118760746303684) (lf 118760746303684)) (lf 136905641107641) (lf 116553869934616) (lf 8855337977568157040698)))) (node (node (node (node (lf 106663500726406) (lf 1144024264971190336) (lf 106663500726406) (lf 106663500726406)) (lf 100949364644900102929465358) (lf 14020088509751603462204) (lf 109955994992664)) (node (node (lf 57727112224777) (lf 1004396186398179364) (lf 57727112224777) (lf 57727112224777)) (lf 614427) (lf 3375457) (lf 900819985864507422)) (node (node (lf 7852236821) (lf 140749434142740) (lf 7852236821) (lf 7852236821)) (lf 108807751488355205353373736) (lf 116561319460894) (lf 1080963973643681836)) (node (node (lf 69823216607263) (lf 17180360752) (lf 69823216607263) (lf 69823216607263)) (lf 141303419363561) (lf 113262784528448) (lf 1117002666804314158))) (node (node (node (lf 43432789794827) (lf 131949717749824) (lf 43432789794827) (lf 43432789794827)) (lf 696403) (lf 141304291852528) (lf 109955995140120)) (node (node (lf 33538124898341) (lf 14160625724) (lf 33538124898341) (lf 33538124898341)) (lf 2089183) (lf 3252619) (lf 1117002666804314142)) (node (node (lf 35737953558569) (lf 6789203550022498926628) (lf 35737953558569) (lf 35737953558569)) (lf 15906726059) (lf 1144021519011135528) (lf 6442975276)) (node (node (lf 55530505183301) (lf 1044936275599523896) (lf 55530505183301) (lf 55530505183301)) (lf 8389566549) (lf 1117002666804314179) (lf 139646433460270))) (node (node (node (lf 10330573011789929414664) (lf 954873080487510088) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 778263) (lf 3522841) (lf 131948912148504)) (node (node (lf 62125695688749) (lf 882798990016725000) (lf 62125695688749) (lf 62125695688749)) (lf 1990891) (lf 3408255) (lf 92363272060968)) (node (node (lf 1531963) (lf 9003074047650059616292) (lf 1531963) (lf 1531963)) (lf 16108069092) (lf 139651063988268) (lf 1080980466318344236)) (node (node (lf 57729259986953) (lf 130849266335804) (lf 57729259986953) (lf 57729259986953)) (lf 17114800375) (lf 1080980471888609364) (lf 8855392018564662329398))) (node (node (node (lf 3020234789) (lf 116556554731596) (lf 3020234789) (lf 3020234789)) (lf 1777753) (lf 3408193) (lf 100059182366750)) (node (node (lf 3825623061) (lf 129749620326414) (lf 3825623061) (lf 3825623061)) (lf 15906676901) (lf 131954482479128) (lf 1080956277062369320)) (node (node (lf 35738356244527) (lf 93463857561642) (lf 35738356244527) (lf 35738356244527)) (lf 1080995317913796814) (lf 13087244334) (lf 100062001020974)) (node (lf 1663051) (lf 9187586568371679461560) (lf 900812289282998296) (lf 954865381221695546)))) (node (node (node (node (lf 4630814725) (lf 8322121792) (lf 4630814725) (lf 4630814725)) (lf 130856783569094) (lf 14093884496544365527102) (lf 131948911902744)) (node (node (lf 101716168335525) (lf 122606552842276) (lf 101716168335525) (lf 101716168335525)) (lf 137453853360330) (lf 3490145) (lf 900822184887795742)) (node (node (lf 93696104730989123407855638) (lf 17180360724) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 136905372803301) (lf 131954482479134) (lf 102258876825644)) (node (node (lf 17047216310) (lf 129749620490288) (lf 17047216310) (lf 17047216310)) (lf 132507124990184) (lf 131954482479168) (lf 116553870311470))) (node (node (node (lf 9961593105863866925062) (lf 927851479636213832) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 1728659) (lf 3547567) (lf 131948912050200)) (node (node (lf 59926672416805) (lf 17181597756) (lf 59926672416805) (lf 59926672416805)) (lf 1585320401457348688) (lf 3449251) (lf 6443073566)) (node (node (lf 4362543145) (lf 828752495416639524) (lf 4362543145) (lf 4362543145)) (lf 16846250155) (lf 10939269164) (lf 139646432968748)) (node (node (lf 1026937276696404162) (lf 140749837041720) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 136355885498580) (lf 1144024264971190339) (lf 1080963973643763766))) (node (node (node (lf 2080595979) (lf 1144024264971386952) (lf 2080595979) (lf 2080595979)) (lf 1777875) (lf 3490079) (lf 116554675683352)) (node (node (lf 62125695672361) (lf 4026925064) (lf 62125695672361) (lf 62125695672361)) (lf 1990819) (lf 3539327) (lf 92365419544616)) (node (node (lf 137451504287914) (lf 1062940778772791334) (lf 137451504287914) (lf 137451504287914)) (lf 62129856700463) (lf 107214866432046) (lf 131948912312364)) (node (node (lf 57729796874249) (lf 1071986461069115452) (lf 57729796874249) (lf 57729796874249)) (lf 2039929) (lf 139651063988320) (lf 9150666024534118629430))) (node (node (node (lf 125355601207458) (lf 139646433230924) (lf 125355601207458) (lf 125355601207458)) (lf 6510288969) (lf 3547567) (lf 116553870049310)) (node (node (lf 7852236851) (lf 828752495148040212) (lf 7852236851) (lf 7852236851)) (lf 7449944167) (lf 139651063988248) (lf 100059182383148)) (node (node (lf 69823350956087) (lf 882798990822244394) (lf 69823350956087) (lf 69823350956087)) (lf 62129856946257) (lf 107214598537270) (lf 102261024309294)) (node (lf 100344827939109294114947140) (lf 8523849851) (lf 100059182366744) (lf 954865382027067450)))) (node (node (node (node (lf 2617368583) (lf 116554675683392) (lf 2617368583) (lf 2617368583)) (lf 62127843434573) (lf 9445881521099734106334) (lf 100060658843672)) (node (node (lf 127554691580068) (lf 950357389318963242) (lf 127554691580068) (lf 127554691580068)) (lf 6241820749) (lf 3309923) (lf 6442975262)) (node (node (lf 101717107859607) (lf 8560054952304818077732) (lf 101717107859607) (lf 101717107859607)) (lf 132506789159081) (lf 13087244318) (lf 1080966172666970156)) (node (node (lf 1441187618913452080) (lf 1071984262045827120) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 16443662515) (lf 13087244352) (lf 113258019799086))) (node (node (node (lf 5704458261) (lf 109959484899400) (lf 5704458261) (lf 5704458261)) (lf 102762974726248130400632852) (lf 3293449) (lf 927851479636181016)) (node (node (lf 26941189316623) (lf 765702099425329160) (lf 26941189316623) (lf 26941189316623)) (lf 1892581) (lf 3219847) (lf 131948912312350)) (node (node (lf 8120639513) (lf 882795691481989156) (lf 8120639513) (lf 8120639513)) (lf 68727060930605) (lf 116561319460908) (lf 131948912148524)) (node (node (lf 1630279) (lf 140750239547452) (lf 1630279) (lf 1630279)) (lf 2023543) (lf 131954482479180) (lf 9150485880549023481910))) (node (node (node (lf 10551960982613777399822) (lf 1144024264971616328) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1728711) (lf 3326247) (lf 8322285592)) (node (node (lf 11216124835161333678120) (lf 129749620228104) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 7047258149) (lf 13086474264) (lf 1144006672784916520)) (node (node (lf 8389107771) (lf 93462515286058) (lf 8389107771) (lf 8389107771)) (lf 110620845065368920025317422) (lf 109964249595950) (lf 131949717749804)) (node (node (lf 99135754527527676485877768) (lf 140753863868476) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 13872496542763149099064) (lf 2953035800) (lf 102261024358458))) (node (node (node (lf 88859811084653856798556166) (lf 1080977167783559246) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8120901657) (lf 3375437) (lf 139646432804894)) (node (node (lf 4094107685) (lf 93461709930516) (lf 4094107685) (lf 4094107685)) (lf 15638257831) (lf 100066497314846) (lf 116553870065708)) (node (node (lf 34638576148527) (lf 1153051258388316202) (lf 34638576148527) (lf 34638576148527)) (lf 62129856716849) (lf 107214866579514) (lf 113254932676654)) (node (lf 12249124504285601153092) (lf 17114816747) (lf 116553870049304) (lf 1144016568389992506))))) (node (node (node (node (node (lf 1204359) (lf 1080973869248479296) (lf 1204359) (lf 1204359)) (lf 61028197523471) (lf 14020088513050675347516) (lf 139646432804888)) (node (node (lf 26940786663433) (lf 1144050653250650208) (lf 26940786663433) (lf 26940786663433)) (lf 1007709) (lf 3391829) (lf 6442827806)) (node (node (lf 7852204053) (lf 828760191729549332) (lf 7852204053) (lf 7852204053)) (lf 108807751488355205487820840) (lf 109964249595934) (lf 100060658843692)) (node (node (lf 34638307647519) (lf 127550328635440) (lf 34638307647519) (lf 34638307647519)) (lf 13577312605488510795824) (lf 1080971125435793466) (lf 927851479636181038))) (node (node (node (lf 40133852209157) (lf 8322285632) (lf 40133852209157) (lf 40133852209157)) (lf 62127843418185) (lf 141304358969585) (lf 954865381221548056)) (node (node (lf 26941055131685) (lf 14965768240) (lf 26941055131685) (lf 26941055131685)) (lf 1040479) (lf 3457393) (lf 954873077803057182)) (node (node (lf 4362543159) (lf 1044925280483147812) (lf 4362543159) (lf 4362543159)) (lf 16040960235) (lf 107213658619944) (lf 5100797996)) (node (node (lf 1663171) (lf 1098976173398392882) (lf 1663171) (lf 1663171)) (lf 8389599349) (lf 954873085252239432) (lf 8322285614))) (node (node (node (lf 12282159239) (lf 9371873840927309676616) (lf 12282159239) (lf 12282159239)) (lf 729159) (lf 3424537) (lf 1144024264971190296)) (node (node (lf 61027123585039) (lf 91263491948552) (lf 61027123585039) (lf 61027123585039)) (lf 1925351) (lf 3539325) (lf 92362064101416)) (node (node (lf 12416630952) (lf 140748494700580) (lf 12416630952) (lf 12416630952)) (lf 131957302051044) (lf 139646432804899) (lf 113258019799084)) (node (node (lf 15503843527) (lf 140750642249788) (lf 15503843527) (lf 15503843527)) (lf 8523800691) (lf 113262784905294) (lf 100063880249398))) (node (node (node (lf 1368227) (lf 116554675683404) (lf 1368227) (lf 1368227)) (lf 1630359) (lf 3391803) (lf 92361929850910)) (node (node (lf 1089973376418857106) (lf 130849266171912) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 15638241445) (lf 113262784528408) (lf 819747497601056808)) (node (node (lf 8389107757) (lf 828755793951522858) (lf 8389107757) (lf 8389107757)) (lf 140203773485263) (lf 131954482479150) (lf 100059853537326)) (node (node (lf 127556839325892) (lf 140753863868496) (lf 127556839325892) (lf 127556839325892)) (lf 9445854497302812360920) (lf 6442696728) (lf 9150485882748046737466)))) (node (node (node (node (lf 1409359877) (lf 113254932774976) (lf 1409359877) (lf 1409359877)) (lf 100949364644900102929432590) (lf 2089087) (lf 5100650520)) (node (node (lf 31339370061833) (lf 116009482977316) (lf 31339370061833) (lf 31339370061833)) (lf 1007643) (lf 3408225) (lf 100062001020958)) (node (node (lf 7852040213) (lf 101159096746004) (lf 7852040213) (lf 7852040213)) (lf 136905372803303) (lf 10939531294) (lf 1116992771199516716)) (node (node (lf 140200551866551) (lf 107757508788272) (lf 140200551866551) (lf 140200551866551)) (lf 141303419347177) (lf 116559171977280) (lf 109959484866606))) (node (node (node (lf 25840603750407) (lf 1144046255204073536) (lf 25840603750407) (lf 25840603750407)) (lf 1745107) (lf 17249009904) (lf 5100797976)) (node (node (lf 59926403964965) (lf 14965932092) (lf 59926403964965) (lf 59926403964965)) (lf 12986944728738600517712) (lf 3375481) (lf 109959484866590)) (node (node (lf 35737953558553) (lf 801730897652367396) (lf 35737953558553) (lf 35737953558553)) (lf 16846282987) (lf 100066497314860) (lf 131948912050220)) (node (node (lf 97926681079912863791333380) (lf 1062950674377441336) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 136905641320661) (lf 1117002671837872200) (lf 837769590544482358))) (node (node (node (lf 10330573028832560988180) (lf 1080973869248675912) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 974919) (lf 3359007) (lf 8322121752)) (node (node (lf 35737416622121) (lf 93463857414152) (lf 35737416622121) (lf 35737416622121)) (lf 1925315) (lf 3441023) (lf 900812289283031080)) (node (node (lf 94905178124558541550665754) (lf 1153051257985663012) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1957999) (lf 102258474074147) (lf 1117009263874179116)) (node (node (lf 57729796874309) (lf 17180524604) (lf 57729796874309) (lf 57729796874309)) (lf 16712130743) (lf 1117009268907638868) (lf 1080963973644025910))) (node (node (node (lf 88255274378863047984037892) (lf 1144030862041055308) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 6510288981) (lf 3440961) (lf 102258474057758)) (node (node (lf 7852204083) (lf 17180360718) (lf 7852204083) (lf 7852204083)) (lf 16443547845) (lf 136352529055768) (lf 92365419806760)) (node (node (lf 35738356244511) (lf 1044928579018129450) (lf 35738356244511) (lf 35738356244511)) (lf 1144045712696983758) (lf 139651063988270) (lf 100063880069166)) (node (lf 5302231115) (lf 9445854497302006923448) (lf 92365419511832) (lf 102261024456762)))) (node (node (node (node (lf 1105927) (lf 139646433067072) (lf 1105927) (lf 1105927)) (lf 1071978770998051014) (lf 14093884494345342271550) (lf 8321875992)) (node (node (lf 128104447402149) (lf 1062965521542905892) (lf 128104447402149) (lf 128104447402149)) (lf 6510321749) (lf 3514795) (lf 102261024309278)) (node (node (lf 93696104730989123407757334) (lf 765702099828031524) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 132506789388457) (lf 136350381572126) (lf 927843783054671916)) (node (node (lf 1441187619047702584) (lf 130849266335792) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 140753663541484) (lf 136350381572160) (lf 6443073582))) (node (node (node (lf 115460667523219) (lf 109957605851208) (lf 115460667523219) (lf 115460667523219)) (lf 1744981) (lf 3178761) (lf 136347495432216)) (node (node (lf 59927477755949) (lf 17181696060) (lf 59927477755949) (lf 59927477755949)) (lf 1585320401457315920) (lf 3473785) (lf 131948912148510)) (node (node (lf 4362543129) (lf 828752496758816804) (lf 4362543129) (lf 4362543129)) (lf 15772246187) (lf 4496818220) (lf 109956263641132)) (node (node (lf 116561655931074) (lf 9003074058645175894072) (lf 116561655931074) (lf 116561655931074)) (lf 1117027414004498644) (lf 1144024269602144328) (lf 100063880151094))) (node (node (node (lf 3959676955) (lf 1080973870054113352) (lf 3959676955) (lf 3959676955)) (lf 1827033) (lf 3522847) (lf 1080980466318344216)) (node (node (lf 62126769446957) (lf 107756703318024) (lf 62126769446957) (lf 62126769446957)) (lf 8929278100447367282850) (lf 107213658325027) (lf 1080956277062205480)) (node (node (lf 4362575931) (lf 140748628918310) (lf 4362575931) (lf 4362575931)) (lf 69826438324303) (lf 13086752814) (lf 136347495694380)) (node (node (lf 99135754527527676485877828) (lf 1099008059235991612) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 13872496543863466164280) (lf 131952335093872) (lf 1080963974449463350))) (node (node (node (lf 15302172834) (lf 131949717749836) (lf 15302172834) (lf 15302172834)) (lf 8120967257) (lf 3195205) (lf 6442811422)) (node (node (lf 3422855189) (lf 90163980304404) (lf 3422855189) (lf 3422855189)) (lf 7047274535) (lf 92369915805726) (lf 102258474074156)) (node (node (lf 35738356146207) (lf 8560172049193664806954) (lf 35738356146207) (lf 35738356146207)) (lf 62129856946225) (lf 102265520652346) (lf 102262903357486)) (node (lf 12249052440094493458500) (lf 8389615723) (lf 102258474057752) (lf 1080966172667281466)))) (node (node (node (node (lf 11208417415) (lf 1080980466318344256) (lf 11208417415) (lf 11208417415)) (lf 53331750412361) (lf 9445881521099733975230) (lf 100062001020952)) (node (node (lf 127555698237604) (lf 950360687853895722) (lf 127555698237604) (lf 127555698237604)) (lf 8389369941) (lf 3211625) (lf 131948912050206)) (node (node (lf 135802102669479) (lf 8707628904894762926116) (lf 135802102669479) (lf 135802102669479)) (lf 136904835670185) (lf 139651063988254) (lf 1116994970222805036)) (node (node (lf 1597507) (lf 1071986461069115440) (lf 1597507) (lf 1597507)) (lf 9224480056519836713138) (lf 139648916504640) (lf 116554675683374))) (node (node (node (lf 2080579607) (lf 927851480844189768) (lf 2080579607) (lf 2080579607)) (lf 1098997070630109380) (lf 3326217) (lf 954873077803057176)) (node (node (lf 61026184060967) (lf 90163174998024) (lf 61026184060967) (lf 61026184060967)) (lf 1925349) (lf 3375485) (lf 136347495694366)) (node (node (lf 35737953443865) (lf 90165322678308) (lf 35737953443865) (lf 35737953443865)) (lf 62129722466349) (lf 10939531308) (lf 8322121772)) (node (node (lf 5302198343) (lf 107757508788284) (lf 5302198343) (lf 5302198343)) (lf 8121147507) (lf 136352529055820) (lf 900819989354315830))) (node (node (node (lf 10551960982613777367054) (lf 954876376337989708) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 2023635) (lf 3211569) (lf 139646433230872)) (node (node (lf 1466419) (lf 107756703416328) (lf 1466419) (lf 1466419)) (lf 7315693605) (lf 13086605336) (lf 92363272077352)) (node (node (lf 68723570860077) (lf 93463857463338) (lf 68723570860077) (lf 68723570860077)) (lf 140203907735787) (lf 5100650531) (lf 136347764326444)) (node (node (lf 128106595147973) (lf 1062977062656868432) (lf 128106595147973) (lf 128106595147973)) (lf 141303956283625) (lf 4295213080) (lf 1080966172667019322))) (node (node (node (lf 1035927981128999074) (lf 113258019946574) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 14564368585) (lf 3391821) (lf 100059182383134)) (node (node (lf 4094107669) (lf 93462515236884) (lf 4094107669) (lf 4094107669)) (lf 16040911015) (lf 102265520603166) (lf 6442827820)) (node (node (lf 34638576148511) (lf 101159096746032) (lf 34638576148511) (lf 34638576148511)) (lf 62129722695761) (lf 927848738104918074) (lf 116553870213166)) (node (lf 12249124504285802504260) (lf 17114816699) (lf 6442811416) (lf 1080966173472718906))))) (node (node (node (node (node (lf 1597575) (lf 1117002666804314176) (lf 1597575) (lf 1597575)) (lf 100949364644900102929465414) (lf 14020088513050675216444) (lf 100059182383128)) (node (node (lf 57727112241161) (lf 139646433460320) (lf 57727112241161) (lf 57727112241161)) (lf 761883) (lf 3490133) (lf 837769590141796382)) (node (node (lf 4093943829) (lf 97860561813524) (lf 4093943829) (lf 4093943829)) (lf 108807456308923179341512744) (lf 13086851102) (lf 954863182198259756)) (node (node (lf 69823216672815) (lf 129749620326448) (lf 69823216672815) (lf 69823216672815)) (lf 13577312605488242360368) (lf 102265521143866) (lf 109957605818414))) (node (node (node (lf 40134926082057) (lf 139646433230912) (lf 40134926082057) (lf 40134926082057)) (lf 62128917192781) (lf 17249059064) (lf 102261024309272)) (node (node (lf 33538393350187) (lf 129756532932656) (lf 33538393350187) (lf 33538393350187)) (lf 778271) (lf 3482023) (lf 109957605818398)) (node (node (lf 3825655833) (lf 1062939679261065252) (lf 3825655833) (lf 3825655833)) (lf 16846266603) (lf 92365419511843) (lf 113254932676652)) (node (node (lf 1613893) (lf 140749434224690) (lf 1613893) (lf 1613893)) (lf 8121131093) (lf 109964249792584) (lf 139646433230894))) (node (node (node (lf 100065692762246) (lf 954873078608461896) (lf 100065692762246) (lf 100065692762246)) (lf 974937) (lf 3473689) (lf 116553870311448)) (node (node (lf 26941189365801) (lf 93461709930504) (lf 26941189365801) (lf 26941189365801)) (lf 1892547) (lf 3359103) (lf 819747494782402600)) (node (node (lf 16644513974) (lf 1062939679261327396) (lf 16644513974) (lf 16644513974)) (lf 16108069098) (lf 139648916504620) (lf 1144027563506122796)) (node (node (lf 13893165191) (lf 127550328799292) (lf 13893165191) (lf 13893165191)) (lf 8523800679) (lf 1144027568137027662) (lf 927841587118587958))) (node (node (node (lf 1400995) (lf 1080980466318344268) (lf 1400995) (lf 1400995)) (lf 2023575) (lf 3350935) (lf 900812289282998302)) (node (node (lf 4094107699) (lf 17180360712) (lf 4094107699) (lf 4094107699)) (lf 16443613413) (lf 10939531288) (lf 837761896110571560)) (node (node (lf 1564735) (lf 8707691958588081111082) (lf 1564735) (lf 1564735)) (lf 140203773452495) (lf 136352529055790) (lf 900819985864507438)) (node (node (lf 127557845983430) (lf 8781713156148537688168) (lf 127557845983430) (lf 127557845983430)) (lf 9445854497302812360888) (lf 131948911771672) (lf 900822188377571386)))) (node (node (node (node (lf 2483101701) (lf 116553870311488) (lf 2483101701) (lf 2483101701)) (lf 100949364644899552838074382) (lf 14093884496544902529118) (lf 113254932529176)) (node (node (lf 57727649128457) (lf 122606552743972) (lf 57727649128457) (lf 57727649128457)) (lf 2056403) (lf 3440993) (lf 1080963973643681822)) (node (node (lf 93694038668630720082395158) (lf 129749620326420) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 132506789404873) (lf 13087014942) (lf 100063880069164)) (node (node (lf 12819316918) (lf 1044942872669356080) (lf 12819316918) (lf 12819316918)) (lf 1153054011731837160) (lf 10939531328) (lf 1144024264971190318))) (node (node (node (lf 43432789794823) (lf 136347764326464) (lf 43432789794823) (lf 43432789794823)) (lf 1728707) (lf 3195139) (lf 113254932676632)) (node (node (lf 59927477723179) (lf 129756532932668) (lf 59927477723179) (lf 59927477723179)) (lf 12986944728738600517712) (lf 3408249) (lf 1144024264971190302)) (node (node (lf 66524816023607) (lf 9002812838871671652388) (lf 66524816023607) (lf 66524816023607)) (lf 16040943819) (lf 107214597963820) (lf 136347495432236)) (node (node (lf 97926681115941660810297348) (lf 140749836877880) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 136905641205973) (lf 109964250021960) (lf 100060658925622))) (node (node (node (lf 10330573028832560988168) (lf 1117002666804510792) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 581655) (lf 3408159) (lf 954876376337989656)) (node (node (lf 62126769446959) (lf 1044928579017981960) (lf 62126769446959) (lf 62126769446959)) (lf 1925283) (lf 3473791) (lf 927833887449907240)) (node (node (lf 105015911276715) (lf 882796790993616934) (lf 105015911276715) (lf 105015911276715)) (lf 69826572574799) (lf 102265520603182) (lf 116556554731564)) (node (node (lf 44535120437257) (lf 1062977062656868412) (lf 44535120437257) (lf 44535120437257)) (lf 17114783975) (lf 136352529055840) (lf 1116992771199860790))) (node (node (node (lf 11275640994) (lf 131948912312396) (lf 11275640994) (lf 11275640994)) (lf 5973385289) (lf 3506497) (lf 4295327774)) (node (node (lf 4094058533) (lf 1098982770468175886) (lf 4094058533) (lf 4094058533)) (lf 16443547813) (lf 10939760664) (lf 92367299018792)) (node (node (lf 35738356211759) (lf 1062942977796046890) (lf 35738356211759) (lf 35738356211759)) (lf 1974385) (lf 100066497396790) (lf 102258876825646)) (node (lf 128656686538946) (lf 9445854496202495295672) (lf 1080956277062172696) (lf 102262903504954)))) (node (node (node (node (lf 1006706695) (lf 113256140750912) (lf 1006706695) (lf 1006706695)) (lf 44535523156041) (lf 115457101795695841518534718) (lf 139646432821272)) (node (node (lf 128105521160359) (lf 1062972118612672548) (lf 128105521160359) (lf 128105521160359)) (lf 6510321741) (lf 3539297) (lf 102262903357470)) (node (node (lf 105015777091763) (lf 765702100633337892) (lf 105015777091763) (lf 105015777091763)) (lf 136905372803273) (lf 136352529055774) (lf 954865381221548076)) (node (node (lf 1441187619047702576) (lf 17180524592) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 140753663541480) (lf 136352529055808) (lf 8322121774))) (node (node (node (lf 1677893651) (lf 1080973869248512072) (lf 1677893651) (lf 1677893651)) (lf 102762974726248130400632900) (lf 3211529) (lf 8322023448)) (node (node (lf 59927477723173) (lf 4026646536) (lf 59927477723173) (lf 59927477723173)) (lf 843877) (lf 3506553) (lf 8322121758)) (node (node (lf 8120705081) (lf 8707691955289546227748) (lf 8120705081) (lf 8120705081)) (lf 1941613) (lf 13086752812) (lf 109959484866604)) (node (node (lf 125357748953282) (lf 1153051259327840312) (lf 125357748953282) (lf 125357748953282)) (lf 134706416615636) (lf 113262784528460) (lf 900819986133090358))) (node (node (node (lf 10551960965571011592206) (lf 1117002667073142856) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 1777863) (lf 3309861) (lf 131948912312344)) (node (node (lf 62126769446953) (lf 5369102344) (lf 62126769446953) (lf 62126769446953)) (lf 7315726437) (lf 13086605347) (lf 1116985074618040360)) (node (node (lf 68723839311931) (lf 140748629082150) (lf 68723839311931) (lf 68723839311931)) (lf 69826438291535) (lf 109955994992675) (lf 8322285612)) (node (node (lf 99135164195684672269221896) (lf 140753326932028) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 13872496543863466033208) (lf 1144046259834699888) (lf 900822184887844922))) (node (node (node (lf 1368103) (lf 954876377143345230) (lf 1368103) (lf 1368103)) (lf 6510288921) (lf 3424585) (lf 136347495268382)) (node (node (lf 7852154917) (lf 1098968476816801812) (lf 7852154917) (lf 7852154917)) (lf 7449927719) (lf 107213658325022) (lf 4295344172)) (node (node (lf 69823350956079) (lf 1044928579018293290) (lf 69823350956079) (lf 69823350956079)) (lf 62129856913489) (lf 900827140340645946) (lf 109955995140142)) (node (lf 12249124497688531386436) (lf 8389615675) (lf 4295327768) (lf 1116994970223116346)))) (node (node (node (node (lf 13356032135) (lf 116556554731584) (lf 13356032135) (lf 13356032135)) (lf 62127843434569) (lf 9445881521099197104318) (lf 1080963973643681816)) (node (node (lf 32438747504683) (lf 116009885728810) (lf 32438747504683) (lf 32438747504683)) (lf 8389369933) (lf 3309929) (lf 8322023454)) (node (node (lf 7010591510958326464662) (lf 1153014974101405732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 9150666052579048063144) (lf 92369915838504) (lf 102262903357484)) (node (node (lf 565315) (lf 140753326932016) (lf 565315) (lf 565315)) (lf 2007157) (lf 139651063988288) (lf 116556554731566))) (node (node (node (lf 3691192343) (lf 8855365006862502707272) (lf 3691192343) (lf 3691192343)) (lf 118761551708356) (lf 3211535) (lf 109957605818392)) (node (node (lf 34637904994319) (lf 90163980304392) (lf 34637904994319) (lf 34637904994319)) (lf 1990885) (lf 3391869) (lf 8322285598)) (node (node (lf 66524816023577) (lf 1044925280483246116) (lf 66524816023577) (lf 66524816023577)) (lf 68726792429645) (lf 13087014956) (lf 139646433067052)) (node (node (lf 13893181639) (lf 1044942872669356092) (lf 13893181639) (lf 13893181639)) (lf 8523817079) (lf 13087244364) (lf 9371846809433940754486))) (node (node (node (lf 303139) (lf 113256140750924) (lf 303139) (lf 303139)) (lf 1728663) (lf 3244337) (lf 1117024657037197336)) (node (node (lf 3959873587) (lf 5369200648) (lf 3959873587) (lf 3959873587)) (lf 6778560549) (lf 10939269144) (lf 927833887449923624)) (node (node (lf 4362575917) (lf 1044928579018031146) (lf 4362575917) (lf 4362575917)) (lf 140203907735783) (lf 5100822574) (lf 1144050653250650156)) (node (node (lf 128107668906181) (lf 1071984262045827152) (lf 128107668906181) (lf 128107668906181)) (lf 141303956283577) (lf 109955994861592) (lf 102262903406650))) (node (node (node (lf 1035920284480454790) (lf 116556554829908) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 16711885013) (lf 3359055) (lf 102258474074142)) (node (node (lf 7852236857) (lf 1062942977795899412) (lf 7852236857) (lf 7852236857)) (lf 1908841) (lf 107214866432030) (lf 8321876012)) (node (node (lf 34638576082975) (lf 1062950674377408560) (lf 34638576082975) (lf 34638576082975)) (lf 62129722695729) (lf 102265520914490) (lf 6442975278)) (node (lf 1695823) (lf 16846315707) (lf 131948911886360) (lf 109956263641152))))) (node (node (node (node (node (lf 1597587) (lf 109959484866624) (lf 1597587) (lf 1597587)) (lf 100948774286038799349235726) (lf 14020088513050138345532) (lf 102258474074136)) (node (node (lf 26940786647049) (lf 116009885581332) (lf 26940786647049) (lf 26940786647049)) (lf 1007691) (lf 3318163) (lf 100059853537310)) (node (node (lf 7852236837) (lf 1098976173398310932) (lf 7852236837) (lf 7852236837)) (lf 108807751488355205487591464) (lf 113262784528414) (lf 100062001020972)) (node (node (lf 69823216672799) (lf 130849266171952) (lf 69823216672799) (lf 69823216672799)) (lf 13577312604388730732592) (lf 109964249595968) (lf 1080973869248479278))) (node (node (node (lf 9740205152082650513412) (lf 1117024657037197376) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 62128917192777) (lf 17249059056) (lf 102262903357464)) (node (node (lf 59926672416811) (lf 129757338239024) (lf 59926672416811) (lf 59926672416811)) (lf 1827023) (lf 3506545) (lf 1080973869248479262)) (node (node (lf 8120639543) (lf 140748494602276) (lf 8120639543) (lf 8120639543)) (lf 15906726091) (lf 92365419733032) (lf 116553870213164)) (node (node (lf 46734412161093) (lf 1153052358436831282) (lf 46734412161093) (lf 46734412161093)) (lf 8389566565) (lf 1117002666804314147) (lf 131949717749806))) (node (node (node (lf 31337759285257) (lf 8855392028460266979400) (lf 31337759285257) (lf 31337759285257)) (lf 729111) (lf 3490073) (lf 6443073560)) (node (node (lf 35737416622125) (lf 93462515236872) (lf 35737416622125) (lf 35737416622125)) (lf 1892515) (lf 3383707) (lf 837761893560320040)) (node (node (lf 16644513960) (lf 8707908128071660404772) (lf 16644513960) (lf 16644513960)) (lf 15906717924) (lf 139646432993324) (lf 116554675683372)) (node (node (lf 1646665) (lf 129749620490300) (lf 1646665) (lf 1646665)) (lf 8523800631) (lf 116561319559252) (lf 954863183003811894))) (node (node (node (lf 1466531) (lf 1117009263874179148) (lf 1466531) (lf 1466531)) (lf 9076798002143725928598) (lf 3375425) (lf 3087368222)) (node (node (lf 3825623077) (lf 134148203872264) (lf 3825623077) (lf 3825623077)) (lf 15906676933) (lf 13087014936) (lf 92365419708456)) (node (node (lf 35738356244535) (lf 882798990016872490) (lf 35738356244535) (lf 35738356244535)) (lf 1144046262788374758) (lf 10939760686) (lf 100060658843694)) (node (lf 127557845983428) (lf 9445854497302812229816) (lf 92361929850904) (lf 9371846811632964010042)))) (node (node (node (node (lf 4630585349) (lf 6443073600) (lf 4630585349) (lf 4630585349)) (lf 122059683872966) (lf 14093884496544902398014) (lf 6442827800)) (node (node (lf 57728185999369) (lf 116009483075620) (lf 57728185999369) (lf 57728185999369)) (lf 2056395) (lf 3473761) (lf 102258876825630)) (node (node (lf 93696104730989123407855654) (lf 134148203708436) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 132506789404841) (lf 131952334995486) (lf 1144014369366392876)) (node (node (lf 17047216314) (lf 127550328799280) (lf 17047216314) (lf 17047216314)) (lf 1153054011731837160) (lf 13087014976) (lf 113254932774958))) (node (node (node (lf 43433863667727) (lf 139646433460288) (lf 43433863667727) (lf 43433863667727)) (lf 1990867) (lf 3293443) (lf 6442975256)) (node (node (lf 33538393350181) (lf 129757338239036) (lf 33538393350181) (lf 33538393350181)) (lf 1585320401457348696) (lf 3424633) (lf 116553870311454)) (node (node (lf 66524279136281) (lf 1153019372147982372) (lf 66524279136281) (lf 66524279136281)) (lf 16040943787) (lf 4295327779) (lf 8322023468)) (node (node (lf 125908377215173) (lf 1098979471933440056) (lf 125908377215173) (lf 125908377215173)) (lf 136355885498596) (lf 1144024264971190307) (lf 100062001102902))) (node (node (node (lf 2080595987) (lf 109959485063240) (lf 2080595987) (lf 2080595987)) (lf 974871) (lf 3473695) (lf 113258019799064)) (node (node (lf 35737416605737) (lf 1062942977795899400) (lf 35737416605737) (lf 35737416605737)) (lf 1990851) (lf 3506559) (lf 954855485616783400)) (node (node (lf 137451705688234) (lf 91264834306086) (lf 137451705688234) (lf 137451705688234)) (lf 69826572574767) (lf 102259078152238) (lf 1144030862041055276)) (node (node (lf 57729259970569) (lf 140753058463804) (lf 57729259970569) (lf 57729259970569)) (lf 17114783927) (lf 13087244384) (lf 100063880413238))) (node (node (node (lf 125355601207458) (lf 8322285644) (lf 125355601207458) (lf 125355601207458)) (lf 5973385241) (lf 3522881) (lf 5100634142)) (node (node (lf 4094058517) (lf 801730896981164052) (lf 4094058517) (lf 4094058517)) (lf 15369543845) (lf 13087244312) (lf 1144006672785342504)) (node (node (lf 35738356211743) (lf 140748897353770) (lf 35738356211743) (lf 35738356211743)) (lf 62129856946281) (lf 107214598144054) (lf 102259682132014)) (node (lf 59928820162629) (lf 2056315) (lf 3087368216) (lf 927843784262795322)))) (node (node (node (node (lf 2617319431) (lf 113258019799104) (lf 2617319431) (lf 2617319431)) (lf 53331750412365) (lf 140204310388927) (lf 900819985864507416)) (node (node (lf 128105521160357) (lf 122606955397162) (lf 128105521160357) (lf 128105521160357)) (lf 8389402717) (lf 3195235) (lf 109955995140126)) (node (node (lf 105015777091751) (lf 765702101975515172) (lf 105015777091751) (lf 105015777091751)) (lf 136905372803241) (lf 10939760670) (lf 102261024309292)) (node (node (lf 1441187619047669808) (lf 1062977062656868400) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 140753663525096) (lf 10939760704) (lf 139646433067054))) (node (node (node (lf 46730922074131) (lf 1117002666804346952) (lf 46730922074131) (lf 46730922074131)) (lf 102762089264516544363790356) (lf 3227913) (lf 109956263641112)) (node (node (lf 26941189349391) (lf 5368872968) (lf 26941189349391) (lf 26941189349391)) (lf 106994141370981130044981282) (lf 3187075) (lf 116556554731550)) (node (node (lf 3825541145) (lf 1153022670682914852) (lf 3825541145) (lf 3825541145)) (lf 68727060930637) (lf 116559171977260) (lf 6443073580)) (node (node (lf 125358554259650) (lf 1098982770468175932) (lf 125358554259650) (lf 125358554259650)) (lf 136355885383892) (lf 13087014988) (lf 900819987475267638))) (node (node (node (lf 10551960982613777399830) (lf 9372062992111659581512) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 2023641) (lf 3162407) (lf 136347495694360)) (node (node (lf 11216124826914795126824) (lf 127550328537096) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 7047258181) (lf 10938990616) (lf 92367298592808)) (node (node (lf 4094124077) (lf 828755793683021866) (lf 4094124077) (lf 4094124077)) (lf 69826438094895) (lf 109955995164718) (lf 139646433230892)) (node (node (lf 99135754527523827993837576) (lf 140753461166140) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 13872496543862660726840) (lf 139648916504700) (lf 102259682181178))) (node (node (node (lf 30239724216359) (lf 954876379022393422) (lf 30239724216359) (lf 30239724216359)) (lf 5973286937) (lf 3457353) (lf 8321859614)) (node (node (lf 7852154901) (lf 140748494503956) (lf 7852154901) (lf 7852154901)) (lf 16040927463) (lf 13086605342) (lf 113254932529196)) (node (node (lf 69823350956063) (lf 1062942977796210730) (lf 69823350956063) (lf 69823350956063)) (lf 62129856913457) (lf 102265520750650) (lf 5100797998)) (node (lf 12249124504285802504266) (lf 17114816755) (lf 5100634136) (lf 102262903668794)))) (node (node (node (node (lf 108862792450183) (lf 131948912312384) (lf 108862792450183) (lf 108862792450183)) (lf 62128917192783) (lf 9445881518900173848766) (lf 900822184887795736)) (node (node (lf 15704875170) (lf 122606955495466) (lf 15704875170) (lf 15704875170)) (lf 794719) (lf 3342697) (lf 109956263641118)) (node (node (lf 9076653869361651925158) (lf 90163980402724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8855486620552901755048) (lf 107213658357800) (lf 1144016568389681196)) (node (node (lf 1614019) (lf 828760191998033970) (lf 1614019) (lf 1614019)) (lf 8389566579) (lf 109964249628744) (lf 131948912312366))) (node (node (node (lf 3691241495) (lf 9150512912042392404040) (lf 3691241495) (lf 3691241495)) (lf 134154915848402) (lf 3375385) (lf 1117002666804314136)) (node (node (lf 61026184060943) (lf 90165322481672) (lf 61026184060943) (lf 61026184060943)) (lf 1876163) (lf 3416479) (lf 139646433230878)) (node (node (lf 66524279021593) (lf 1062939679261163556) (lf 66524279021593) (lf 66524279021593)) (lf 68726792233005) (lf 8321859619) (lf 113256140750892)) (node (node (lf 15503794375) (lf 1062957271447273532) (lf 15503794375) (lf 15503794375)) (lf 8121147495) (lf 139651063988300) (lf 100062001201206))) (node (node (node (lf 319523) (lf 1080977167783411788) (lf 319523) (lf 319523)) (lf 1827015) (lf 3359031) (lf 131949717749784)) (node (node (lf 102816619585683) (lf 127550328635400) (lf 102816619585683) (lf 102816619585683)) (lf 15906709733) (lf 13086752792) (lf 1080956277062221864)) (node (node (lf 8389140541) (lf 1062942977795948586) (lf 8389140541) (lf 8389140541)) (lf 132507192058063) (lf 13086851118) (lf 139646433460268)) (node (node (lf 1044953874296258756) (lf 1071986461069115472) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 136905641238713) (lf 5100519448) (lf 900822186498523194))) (node (node (node (lf 1384489) (lf 1080980467123880020) (lf 1384489) (lf 1384489)) (lf 16711885001) (lf 3457359) (lf 4295344158)) (node (node (lf 3825508373) (lf 4026925076) (lf 3825508373) (lf 3825508373)) (lf 66528037642313) (lf 10939269150) (lf 837769590141796396)) (node (node (lf 69823216705583) (lf 107756703416368) (lf 69823216705583) (lf 69823216705583)) (lf 62129722499121) (lf 107214866743354) (lf 131948912050222)) (node (lf 61028331806735) (lf 16846250171) (lf 136347495268376) (lf 927851479636181056))))))
set_option maxRecDepth 524288 in
private def p14730 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa9450f411f823e12f2368c16b0076064c50e8a328d9327bc53386c7946a11a2362c2a313e9099613c82648cc729341ea451d854628f217bc2f70daa1b44364851d0d8e1b5c2f3c15507ea0e8c514451d8d8a198c1e782a90bce14741fd84210692053a331c6d90da21b2452182f70daa0ef41398a6e8bcf1b4436486c502ca29c436c818b0cc61b1c17b86d504e60a7c2f3803b12aa27ba538c6d105ee1b541398165077a29be36b844b853e0a5c1f8844a84cb012c50883d4823f12fc256411d823a099408f4a6787ea0e8c52c49f593ea015a531c1550325284e0c58a1294c3015c50e819694bb1b4c0ca4a4d860e12b2514c29f04e60a5c5144a038456280a523c4c708bd286e52584aa8d8b1b1417b86d507821b4414f82730bce1b5c14b82af0922124c25a83a3025d26a61458a4688e312c424682ae88df11c423746cd8922055450d46c3899a11fe252847e898b0e8c1ea444b881e293415742f785ee1b42081c10300910bde36482f70db20a8c4d4866302ee179c13a803b12aa1b5c1f882970d9a1224263844b098a016c20886c3017e296e099819694a7119c23684c70926112c2488a6300ad114e51f803b092a015c238845294771234517c4b1088528ae2638a2a943f287c02b4a1b94a6064a4cac4bf097a101a4aac46708da131c249844b0922015c14282ae88c705c42318a488da7286c26242f785ee1b22367c29f00a60ab424484c7007605f452d46cb94ba112a228c3f907ee0b4a1cdc22f07ee0e6a1c2c45114a6065217bc2f70dae1b4414b84230da626a4366848d0cc6179c25882750076110c1c282270d9609fc4aa43858bce1b4436b838504fa1b3c1d48a2e870b0bdc21186d314760e124aac133009600e428f86ce870b198c4d482f70da21b5c14b86cd08460e1436946cd853e27ac15786cf04d2147e115823e862308ac11d42f787920aa44d48a6707ce0484530841b05ee1b4436b829f0da6059414b86c3019a065c2f3846d04ea124c24882ae8617124c24842f7879226a453383e30552298420c82f70696106c1f3851d0a3e0c5418883610d960c2c36186cd045e0e6c08a807b0dae1b440dd827104360a8414b82af12aa265424480b9098e11f41054a61879226a453383e30a3a147c1fb8a6b0dae0fec363815514c1299e1e485e704fa1b3c53386d093ef27dc0254a67853e27ac2448491098e124c225846d14de198c0b282a90076016c51986c707f6299c20c86c30da600bc1b086cc94df0aa420d83fb0d8e198c536c03b146529ae188830a94d304ac0cb43858922124c23684a702be0f2415489a9032a06640b2816b02421b1c1f483fb05fa10841a58384935326a42f34a63848e0aba530c6d314c21b224d4c9a90da1298636180cd131126a64d482970dad26a613a829f055e12242458491098e12fc249844b097a11b453189a90dad291601c823893530e7452286d90d92298415483c90da6297c3638a6708360f741ed813302be10240cc837d1351299e0b2818b0d8a1b0c0958a65819a065a531c29f0d92291436c83c905520e7421186d714c2106c20c816506c21b0c3668a5f0d8e062c3628663007e00bc02d4a6187de0fec20281550d8d297e1fa8155080928c60af8a3094bb131c2444a2b854628aa52dc44b00ad29660ac84049457112c2628a2a888309bc114844094af27ac0c98a558922294e249846c94a3057c50c4a4f84fe0c541f54a4d8912292e26384c494930a8c1e38171081d291e15183c7030e103a522c6d70da20e74364815f0296198a521c1750d8529061428404947f09d41574a3d881e118e26284c708ce064a0a5c177054a0a5c50c8a2d097a091425f848b055d037602983f5054a00fc06e817b0296118c25f844d00ad28ee06686c2947306f40f24a3793fa101251ac4bf097928be1378229052628ba519c2a502d6014c02b4a2f807228ba242c485092613042024a31880a27f44f54a2f84720c244f54a2d85460fc450c840f097a12fc26444418472012c24184bf088128ae02b824f081d28a620282af13fb27f425e430b87920aa418582d307f20d6c20c4a2784560eb419582d2944b0a2c2024a2389261142510c491092612d250fc193143b112c50dc4c708cd28661f88404942f09f41f3406b802201aa50ac27b047912de09e82790099115e0138457096e10ca509c3fb079e106a508c4b50926111a507c2df0639112613f82668383070400443ed84f6099a1f2c3e504ae0fb2216c42d000110c60268431089106de0cf81b680df0bb4030806e91cf12dc22b48b791ce22da506c34114170c94193829091cf239c039406d80c201b2504c329013d01ce0308072940f067c17781b4940b0184171806e940709ec11f407180c20bbc03848e785da239c08488dc86930cbc04f4345868a0aec1a44a01898e112a1d9c399076527fe00b82f300f127e640281330c7d0d7e169835f06850ffe15389f887fb0cc404f41e787fe0ff416941e383ce09540f1432d80c20bbc039432b865a0cac148430989160c1e25f8482856b0c2415a830693fb12fc24549fb83d607ca124c24f0492103a4fcc1bd042127de22584c7087d27d620789f388a2124c26749f1813e0cc4199829093df04d40a98192825f09e409783d493db05bc4f449eb853e09ac14982ae93d300fc02b42ab84ea0aaa4f3c05d00d5) (q (ReplayFast.packedGroup 6 0x28d4222872d0e5e0e8c1ec8a6713c60724388842b084a0a861fd818b05220e1c0f4834b06c2081439241af824209ec1fe851f034a06bc2fa80370e5a09e43948723052a0ab42468445091211f41ce866d00761cbc1d782a105920f541ec872b068e092c17e839114720d2c392835f83d60812157c5f50e5200dc39682790e4e0a4c156848b060e0abc1d28228855f121c39342a1852a106c2468a2f091628d421c8275066e07c41438401080e042407e804a80930b840d840378bea1ca413a866d007600dc391829508360aac2468a2f009203fc15740378bea1ca4336807708620c5c01b872704fa1c8c14a841b0912122c23e843908ee08f4390827d00ee0c5c2fa803b0a6214d450382a101361c9428f82eb07560f741cb835f072911de13e81e508ee098439884830846293a01bc5f504ea00da218c5f50e5209d4336872b092609f421881ab091610e451a823d0e460a5439581a5140e1cbc19b834503e225141438401020e101a150c47d140206ec150443184fa01dc2fa831b0e460a5420d848b087210c439744938bea09d439380378526106c244848b140211f418380370e421c8c0d38491807208da150c9f50541121e01c85f4806f17d401d807700fe14cc29781c704fe0c6c51c81e503c61c940dc81a5054208dc014802d001600dc23dc027085a10d223bc1e5147206e4392872303d6085c10283570de911ce02080088863078c51c81a50861117e1d58a2685430a8422f435f86460d7a238c29714610a7e14f895488cb0a7c529440f80ca27c2159c2750d9d0a962118a6a80d70b740354239810a27fa02cc2a500b106ae14f82b280f3017c03c419d833a06aa0d6c19d0359081e1508206845308a411c4235845208d2158c29f05610a8e151840e80ab0a9402a405b854a016a208c2a308211036151840c882b0a8c20a420d85420832105c2a104150816150820484130a841044437895210da20ec4b9083910b625c842c888f12e42394445896212ba21cc4bf08f510be23284a08843119424f441f890e10e215bc499056d107624b82b680af0a9402b441b84ea0ab614f82ac88270a8c209412f878204ba20cc2a513d90ff61158a1487af01941fe41b1833e06c2019c231006501f6031807c80f7018c03d42418456090211ec22b047907b60d181ec8367067c0d941b5833e06d2107c2a7041d028603280a0813f019404f4211854e0842109c2a704250e1e1548420866b0aa420c430185521072157c8b7117d038e03380e281c3019c070408f8552106a044c2a9083d01de1eb80890bea1ca413a829f05ee01dc3908025026e023a0a3c2970e5d023e3978297028e111a03bc27f011e0c5403b83eb047f09840f24077862a09fc3948275053e14c429a84230e5e1cc414b83f1055e122c25f84bd00ee1c9c115823f073a0eac200833503ca0e4412f81bf144d01de394872f05ee04dc1148275053e0a5c157848b097e1224263827f00ee1c041e5844508e1023e17b808f026e1cac3978723068a0cdc4da408f8e561ca404787270e5e09d414f8297055e122c25f847b052e08ac13f823f142a0f6c217408f8cda1cbc3958729011e075e1128722811f00ec17b808f026e0c02047c72b05ee27ac2488493094e075c047808b070e0cdc39144438072012a1ebc72901121cbc14b81210bea09d414f82f7055e1234258844303ae1c9c1eb8721004a051c02643d78e5217d413a872f052e0a7c157848b097e11ec1eb8477090708ac11f8a1507ba1c8c0d283ab062a14c429a8a3903ca1c9412f81bf03d6085c51381f1066a0e3223bc7290e5609d43978297053e0abc24584bf08f608ac14b823f142a0f7c217c723034a28e4112842e88bf0154144820688631c8c217c725066e07ac0f842ab84ea0a7c0268a3b05550c0613a830113d50f5e13e87270bea04840eb4301886212520ebc27513d600e424684b10886012c0a3c03b0cd901de22f803d078e01da044c147011104fe50d83d481130bdc2fa872d0e52022409f87210e5e0a5c1eb413f84f61c9c39687290bea0bdc180872e81130bdc2fa872d0e52075c397829706021c9c1d1822b05ee04fc13a829f055e12442468493096212d422183d507b2093c17e804d011208f439180711266079410b842e860308a414b827513d6122c24884bf0926120c25a830088e3120c5224301827e0e8411a83d9034a0bf40f1423b8072290a0ebc2f70bea1cb43948721060208ec0eb872684771c8439685f505ee08ec4f54447809a11c42214445873a0fa203bc0770de90f5e14f8a3f047712442468493096212d42218a1083af08ac0128279027e0f5c127824b009a111422384a5092611dc25a81d707b206941ce823a942309e409f80250602287a259c29f055d0f5e1158279027e0c0450883d7049a12cc252847703ae069411e4a1184f204fc0128301009a28441eb4a6f854a00ec02b41d984360762530c6d3032d11d62588474943f287c0264a4d81961bca11bc229046d290e1d28440947b0a945304a1f849e0f5a0ecc1bb03b110be0de872480030004243842e88a70a94229434980ca0d22509c03b009527a6152818713d128261548a1293eb00bc37a46d9854a060c4f4447d898e11f20c2c065141101de0c2807687370f8c1cd8a6a8daf291c23344a388de0662089c4a5094501de03b81128dab) (ReplayFast.packedGroup 6 0x289e15381bd07d9287e0be87a49437085c4fd4a1582fa27a24fec9fd09492846148835b06c207b21d8c273096612342228a2f076120ae22284968fb718c4414881f13ee1234222848b146a09cc14a83d10856129c3d883a30272299c1ea87db077a282441544978782125a4a4c33f129108d611081a7046a0ab2254c3a30951283e19f8402847704e411d49ff911a0a8a4fbc2950e5927d651d872c8bdf033406985ee93db057c0c986d508d20a2c4eeca3513b7057c1d184048477110c127823a93a70d4439449b38d8e06521dcc3b9040d1b5e36b81108813054c368429980760ef40bb82990593280452582c8853304f42338409032508ee14c823a881304f413c84ab087e0f54084840893530e8c4afc33708050b260bb82c9051629ba08fc11f0801217e49280ab12bd0f660d0822d04cd0f4e1e9824507b11c9e1de81771459110e13c8039088508de14c823688830ea42204471853a1c9a22dc3a908e110c60c4845a85d320c442f421d843e0872108c32905d102ae05180aa80d709bc218405d80ba01aa0e2c211038a00221f6c22b07d9081610d81bb0409228e0cf82cf057e228a4bbc1eb135125560aa8726929325dc4c880a5138d24d64a4895501fa041c49a49559356274c080893e929326cc4a480f913a508a61d48228914f09f418848a3875e0c4244fc9db131e0dcc4ee4897854616d612780568b4316d410b82210b4116d62da821b0b3d077e0cf81a103bd224613e823c881304f44aa43418846120a192c32306820c9419a440388060a0c204488d85060a2c2294889911a224444f80af111122460528890911b228c44680a9112d22564f68895015e02d44534895911a02cc44a41b785ce06da2b3c5670ad20b4a11cc06700ca054202fc05f047127c614f81969123028c44849ed915e228c058889080f70be403d49e980a629ba4f3c2a9084a24a618b8426898f107c22a434d83d60fc41a6445d8716283a22dc177030e1d8a03ec2f900f901e600b807885f70bec03e40d788b6035a178c37705e20c1200cc019018201e617a8078886f09ac263410f886e1172086c10f049e0432481c00d13cd0ba6174834691e323c44818105125123c607780ed11e1278e1ab8410935306ec10d820690bf26a441a821b10bd20c61128830843b086410e88329063087c11388309353085c110883c92d70b7c17283e292bb09c410d82ac8d9709c44d444cd84e206aa206c243049a0ab43658056869b087c1a684cd081a091412582ad08ee0812266c4cd099e11fc185820504860ab2093c1270272186a48cc91912d624f405189829233257405280af1231257649180a912b90f3604e896e865f0cbc050430184120a041564089860202241e68450936b0a5415649b1852a0894156407780ee0c124d7c2c505960da217fc2ff09651b3e367848a93530a5c156495584f2012a499c31903c922fe19381ec916f09ec0f24731813e0cbc19483928e5f0d841ca472d84ea12ca06ec15901b91cae1828027093b107c24e472983d60822220c03908811c9e19b83f5080d12161d183f502b228a2220c29b088108a624282288e4b0cfc20347238632078a390c0a3016202bc4b640ab815202ac4c2471185da01ca380c03b13ee29ba37ac28309651b3e21c81f68cdb02a405789608cc70ba403945f5807a012a221c3a50532110a11bc1a7046d04fe1d183f1027e0a8a253c279094d14d60b7803f053e064a253c2970746129c25941df84fe0c540ef4533946a1132298c34f0825049601c812500950bfe17f84888a5f068c148444b8746112a263c293055912fe1b08212897b27cc20944b987521292258c451066912be199809e895304e41de83d4894f288409744a587ea2962250c31b07d5127e18b83e486c70d941b182d289370b9c0da41b185d606c224cc30b09650e1e1fd8386892f049c1ea4493837a084a1afc1bb06bd0a86149826b0442069c150449183160e1a243c42307920faa241c3c906690bbe17781b688ef11fc2474473842e0d7a191c3230685112e09c83d48887198c1144431853600e41d4822887fb0fec04743b988fe113a1dbc34f08210ec609c804b0613093c1ea430385160a8a17fca01149626a44f442c9877a0a8a15ec39d0a3d0ade1de844a855f06ec10341d7860601de20e849a8087010c2394037806e1ca439182210e4201dc0eb8319042e1c942fa827503c6069451c827b0e4e1c8c14a84b309160c1c2484235861208d20ebc729006e075c395409984fe0c6c51c407580ea0262150c237060e122c1564253877a09061f882a283930edc15e83b0835f07ac103400180020ada0a3c03b088500de2fa80370e5a04e40a382af0e5217d401b872d04f206bc0d5839d0bea00dc2468445091628d4244847d0e521cb413c872f052e26c4097842b05421c020d7c5f50cda00ec39480370e5a09e40d789af00960904085832d1265051e2fa866d00761ca401b872d04f204840e48147009907262fa872d04f206be51782c8828f0abc3948037028a051c0e4839d0bea06bc39081210e5200dc3968279055a1224245848d08fa28d422282530e561cbc150c22b14ce0f5438883b904960ef439882a90541094e17f83d8839306bc11587290a3e094c12b814703910b2624681aa83931c8409085f50e5200dc3968279055a1224245848d08fa))) (q (ReplayFast.packedGroup 6 0x11f44f6827b08e61b840dc8932840b04f401d841904e622143b5829f0cb61c3206bc2c9027a00ec13987a902e60a7c32d875e80ef04e4139829711da1214245848d092a28d42228a2f08de01dc303803b027a12dc102852f0a9e152c1d184c502be276c3e387f901ae0f4a102c52f0edd035e1df83bb01ad01de13988ed091a1114244847d02720cf403b820506120fec13983d102e618145048491098a10ac1a58361049611cc306420582720cf403b84190a5e0fec1e8820514121244215834b06c20e8c09e827311da1234222848b146a122423e84ad07aa092c23986f6840b09cc476848b146a0e8c3fc86f080ef0fec13988ed092a11bc20c83d106b62824248842b06960d841b680770a5e182a03bc27311da1234517803b027a12dc297827311da1254237848d088a122c51a848908fa0a5c2ad855d0f1e0e8c262815f0502276c10283d3077e0eec0cc840307e6023416a8076867b09cc476848914961b241e0833d0c2a0c2219ec27311da122452586c9091a28bc01d84b70a5e04f419e43c18a5e1e5a1adc6190ece04f432d8702867b09cc476849508de1234222848b146a0a5c1d183d507a60efc1dd84ad0a8e150c0af89db0f8e035e0cc840307e6023419e80d6827309cc1e889f5091212345008a4708fa292c2228a2f06b6204431a8781007627bc4178a150fba04e450984a70f660f0424b818301ee0442253c3fb14121244215834b06c21ca440b435b84e627d42458a35052e129c1ad87d6894f1eac13989f5091628d42448a0110260d6c1fd83d10eee18ac253803b0f5a016c5048491005e202c21548138f56096e0b2825a8f5709cc4fa8489149628c4409417d82fa1eaa12dc3fb0552053c207834904b60e1a409c7770c5627bc40947d794ce1f5a518c27313ea122c51a835b86b600da4fac8ed09660a5440846078c0e189c297c173061108b6116852e82af055c3ee476182d61d820adc3f50672056a262c135098920ae13988ed10561232380c29714cd082619a808f069605941808059050a0a24156847704110ec614282ac8603113c500847f09120c02186c30d03c5037e06f8032874b0a4c01c83a50761089e11382250ff919460d3865089230f3c248462393ee012a2f7c5ef0c22031c2fe445988ca0652217c70114260a144fa441d885e116206bc41d01ad13360dd84cd091211f42394499893211b2310c0cb0c1d0ffe311862086c70d8c1ff4a2d807e05bc02d476182de1d823edc08300f118160b786048957125423787da883304d4139816f0a6a12ac0788418944b05cc5324a11819a1822415c3a31055283e17382e50621202640481890ee927be1de818913fd1ca610b802f0e51202e1b0880a82b7056c2034229853608a2229c29708a527b606580cf0df9265614d83a114bd1d860b987608e130cfc19b8708870b0e1402b435f842a0d7a302c1730c090b261398177077a00ec164888d0912265436249e984e623b24e9c1530fed26de14d8a5e8da304f436849a988ca12d6066819488330f0401f811108c20c2c5118418895708ec25584b514020c2c20cc419132b0a142594281850e0a044ed48ed852e12ca442c17302de1daa184c15f074604d40c9846b088a0c244f682850da90c26123830881ab03540cc47db82d627ba0d7c217035d1f3e1b0879a8f8f057c4d4433386660a423d2c1a70f8d1e6e1e7818b070d1c9614e81610e491c9e14e8a5e8c2b05dc30a433387f6053c0f6c33303d91b6650e805a8d9305dc129461582e618520e0c1a10381196e0b980c7032d12b60b08a0e88872774256435b87461fe2114c03904510a66051894284cb00fc09f423b878204b41ea413f853a058419f812783261b54234828b1329047e0bb823a8097047c025861b007e18bc0b7812708861962025c11f024e04fc01d81c908861f3c3d1804b032e031c3aa41c982e605bc3b4413f807609e43d7882307820a741d183d5095612b45008a47146a1df40c1811104ca1b640778a24823f1b2408f862f07a2196414e83a302be1c9c32d82a903160f3c50483fb070e10ac1ad83610c1e05cc4e981c9136d047e08f8299146200ec36483d1027e10ac5048885088608ee0b987a4827f047c51886c9053208ec01d813f088621f4442822b0552062c1e783fb070e0cac1b089d288870a744f6413f853208ec0b281730f4a1e6c15483cf07f60e1c1158a10823f1b2413c8a31027e1f6c1e8882308560a741d183371412047c412413f94621b2413c83d110460e8c221813f104a0aa40c583cf07f60e1c1ad83610efa205401789d3039223b2221c82302ca04bc1e7838706960d6c1b0877d102a07ac01789e91032110c035824b090211f410649e987f60aa44e9c22b03da0a42097c82503121df2025c3c104f2119c2358a47088a28bc088812f01ee012a10cc219005e274a364c6c913d21dc60b9816b0ee127a64f487d88d9328c4516829d0d9127a60be877c8d930e8c51886c90c5e1f644f4853309491b2651f86c90c4928fe01d89ec946304d409c862e921723c4498899f01e6242a516c6590fee1024411494b834e1f7a311c1a70c4507ee057894a83eb07d414081fa943f0fec0a7411f877a0fc408f49b5842e26d208fc11f07a91fe619f8163080506063fc818103121dc23fcca1f0ff104fe1de813e923b25bc4b080af1239) (q (ReplayFast.packedGroup 6 0xbb41dc815b07be067c391807709b2141413989b507b212542378489140204f4536819709ea032c27b42b384f60c420adc15b05da17341dc84eb0566172c4f58489140229b428a43b985da0ee42d2815b0b56179c2d643b987be10540f9829503d6086c176815b085e145402983b90ac910be13889b5091628d41c687010a3110560f983df02b61052216c96f1312029c4ea4415843616f414b86cb091628d453385ba87bf16dc0ad85cd00961432176c58f02b6140403b8594856709ec451423584d608d20ddc5c903be168a0adc1bb03e6163c26f815b0b0e086c2cc82970aa60acc280415b8376137c2c7827503e6077c2c8821f0b320a5c156848b146a056c01b41d5891226d20ddc1bb05da139a0ddc2ed03e613640ea829707be25740dd82b087bf014c0b584891402016401784da83ab0bb427741bb89c2087c0ef84e8833b06ec10d819d009a075416b813b03ad0bb613682ed0a1a0fd40cf829704ea23b42458a3514be0e7445382810a110f660b484f685db09b428c40d58276035211ec27d033e08f2140c26f02be08a20f9c1f30b8a170c2c484e30b8209d4476849508de102428341f383e615ec116c3fb055208b20f9c50709c609b42c441d987e2116a0cec27103b1051e17683b4821b23b41228240820b04ac20a4075819a051a02bc40f02a100d61e5831702820faa010c7550cee180401b803500421d6437e8275007605cc14f8133144900d63ad80770ced00863aa8133006a0f24211802102ca0ff438e81690df900d609986fd0ebe1d540ba8021804219da018c2450dad008613a842f00721d3401a819d11221c440d2807500420bdc01b8105050224da010c27500760e8c026842f00160a7c2a0853f00421cec14a89f70912122c500843900ae016c1448051085a10f401b819703e6032c10b803080eb09d421780390e9a09f401d83a3009a0eec230829f07be01d417b80250e6a28e439d8743052a27dc10b848b087227ea03ac141006e1c340c980ef00ea04320cec03906b61d32082c03b04ea0e8c509829f020a064a0a3ca5d082101160998146800f003c0ce4005800a001c02283d88c3b060c20646158be200fc2ec4237807208da298ca3b0a610ad600a81cf004e127415a42e185c206d2039c2e300e510a615484288c1b05dc20944a184fe0f2c0a084a0846f183411b439b87920e6a306c48108fa0d7a305c3c907f917d618d85f48c0f062402c44038fa61f2c3d8861d04ea23b42458a35060e057c03587c90d1a01dc3e887c104fa1c2428f839d0805129625284bb098228041858a33048e23b2302c05308a517d613f81e4823b019c031811c833b0b5c0ce455d92e2073c46543f3869e0fcc512438d80ee012a181c3030719041e0aa810687d3285c49483e88893054c0af8694866b05740af8676819f033c36f41678ec2059c34281690cf5059e0b3816d0cf905ee3b6867f02f61d8a18fc30700d50c765048331065e0cd207ac31f063a0f2c22440ab81ea1c84055895881eb247c49f80a7122903ae07a80eb020224aa07ac93101ea267a2adc0bb06b1153e19f83370e91152e11282b0876f0fc41db42b784e60ada2a3c4990329150e14b83b184ea12cc24a846f076111de0aa816903250fde0b7830887e7104c2334303854a0fdc1a0410b852e09d424c8476820f03340b4819481e704c406a40f188ce0fcc2328a4b048a0c0a076c0f101e6042c08380ed120d03c60788543128203dc495454381de042449640f191de23cc07888f4821703cc48280f5121d03ce085810501e6268a02ec00f00ba009a23bc12b08ed14c609585f4881b00bc01f805a877300bc0b98059081a0ee2263c4c70a6223dc077892e8a6304140768908898f250c48880f3134912de47281cf13850bae17581b480bb131c02e44ad83d6085c19b86cf056112ae1fd82a90665129e099844086630cc4050449782ea14c220ac16d14c9093e02d8059049a093c144828b041a1b0c20a449187f60cd20cec1cf033911de0b38a628813057c0bb83b18266064a124c17714962804124430180b6016412383b08417113c180847f0486082a0adc29702b509b60998408846f09b411b4473853a2552200c29713fa23b21dac399076903f614b8275091a28bc2458a350802101c07e81091425118e0bb8a2a8493016402d828b049108260178208887f048c29a4419807e00bc36c819288272804525841108260a2c2da43f382ee119c236829f14960c2c37a824887b70fc40af812308c503f620080fd080d0f4e1f884068207040c02641298252065a1e0c42314110b2601782c8877f09d40958534874710fc5178a01091a0e8a103c477040d0eee1858a2307471cb41428a6e830f09d401d8187078e0bfc44682850d890d6e13e851e867b0c540f1428187b6026a102c18913c506e601d805a827309d447640d780520d54000407784e604e403b80d70372192c3138295095612ca0dcc13d0372188c24a84ab08de1dcc32d871c837310243f640d780ee04e413980d70c96184c14a813509661254237865b0c01035e13983d10076035c1fd820514121244215834b06c20a040dc846d053e0c2c0b989f70f290a0606b83fb040a12441a5873b0c46122423e8280859305cc02d42818dfa1ca43a141b9827a196c3ca87990c460e940ae8217099a12243ce81990f16) (ReplayFast.packedGroup 6 0xce419d881082f705ec4dc40438086289a08fc11f05621afa181c86d019a1e4a157c617034e18620c6c18d13710a6e24b86d305350096012802f055e113a06bc16b01ad0bce0af802085db108c17641c585ea156a002c00503890bb600283028183108c1cd401983fe030400c42af88fe07ac15742db8cae1aec13687f484f321d413c8844853705d425a424985360922157c215055d0b561ed8402859f05cc4d441a182d60e1406687a28187030c2a7802082e305c40d042cb86c20d02162c3cb04fa05041f442bf8456283c50642b5834e270a159c173018e151a158c17502ee1a0a156c12302621b8a155c141093d0a6e05f860c825303342a34075869e05d403a40cb82da032c09442998246186a146ca3711d908260668337041109e61af810284ef0cec01040c38a9e0cec43f40bd817a030c1c142718662120a120c24b017a083211dca210475033e06380ce847b06140c0423583120d3c209410382062032117c2830931040e357810310d605dc431886902be150c322410390d2218c08188650f2205cc066815f032a11b41dd86448207191443182750206280424488ed10d1040e431807710ce00ec53687e908c21e441b082c910b5000601d817707e210241cf83a70266119c234846b0a3a1b54500860d146a28bc12283c5009e01440dc83d30206284c1908015001600020d0ca49025629820c1c2b3034202a40c141a1834224ea116c01705e61caa114c8d1015223120d1c00f0569068615980a51241060e4b480a31301060648e8181053226220c0c66d014a249a002c1a10346084c00240ab815606040c180a50166246a0c1c925015a244a0c0c0ab0e4202d442f417f812e28120bec3ff0c3d05ee0bd81810d0605fc35f417b83021a4a0bcc7110621023e1e4808e819f034c067410d94960c2c086416782ce05ec0be817903061a3a0bec17d0d0d087e029816b08ca064a10cc21902ea05dc34042198f1a05cc356405f802e017c0e8800b08ad083e19b881e841709dc11442099366101a077c5b50481038e11581b681c32274146822f0462038c0a7815101c2045444d80fb110d038e117823101c6227444c80ef110d020616c808105e60c12101c0bb0fb5080600a802680330bd400c81f3883a0d620f8c22b0521077e1c6880e83af098420b821283a7039c4d041bb87960f240c841ab82ee0fca0d4c0050346068410740f182ee03c20bdc16702f506761e7831c83370a5411a415b84f2112a082c29b0971035e029829702aa116202cc1b7116e126a016c2db120500a60ba83b6804b00bc0b98058800b00a42c78029005a009400285cf045a17440bb8308805b056c2bf8029800a01dc012c1f3000a056c27e850d09b2146414b827305da0ab4246844504e608b4254851a800b00140ad857f004a08b42e84025800a163c002850d077207cc2e78177033e009444885c6804b0fc414d83a914a212ec52589e30ac1008e13a810514aa26c2002c3b900460014012855f03e616e410f815b0af20d441ef89af0b7e00bc1e4879b070e15bc0b280d6804b0ee4011800502b607cc14a821700520094158848908fa08642a840258772008c0148025000a0f240f98217135e1e6c1c38165005a15a42b8802f06a2035e105840c805b0a542564029804a07cc10b8295000a056c2c185910562122450089af0ac61e6c0178a2d080500960f98217000a00942ea83df0ac500960f98217052a001401282b1091211f410c856a804b0b3c15f82cb058a07cc10b834d09210016288850503e6009428d800506a213da012c1f10a21001601281f30a0a0aa41e48217099a140c13f8004804b0b2c162851103e614140ad84fd06d21e6c16a40238772056c0f981df0b4206ec104802309fa1184217851a804707cc0ad83b903be16840dd8209047a11840ef836d033609c413a803b06d6009403f802907be0d541a98177111a06ac1dd83a30912122c24684cf0492118c21c847513fe00b41018201050a013c1e1855909aa157c0ce81d70046074c0d480d6805316fc4da848914020b242b54025807600a42df85b30a520a54012813b055500a601d827503360f7c1aa835302ee22340d583bb07461224245848d099e0924231843908ea27fc016802904060804142804f078610dc291852109a6075c0ce8023000206a40e9443782760134012855886d716741ef855284e3118427883df09b508f60ef85790aea09c44da848908fa25dc01785508413077c26f823d06d609c4266843d04110dae0ef84610b660f7c2ac423d83be08f20ddc1df0b42056c0f9834b09be06ec11ec505099a140a0ddc1df0376167c13885a103e60b2c162820908160daa104c5bf07920fec2af8423041106ee0ef85a103e608f41b684e108fa12244da843704e206ea270c34b03be0d7c394855889bf15e42ba81d584e20d7c23e81d489230f7c2b344618792108c248443d87be157a217c35709ed0b5628d81f1869a14620ebc1d705ae0b540f8441582da29a21efc02f06ae0624105824e869b0a541a643d9805e181a1dcc5bb03e617342758275136a165428a848900762804164856485db085c28242b392d2256c057891682b70f7c159815b04e60bb41ec807709de04f428885051362125423784f702d22992159c15b05da0ee403b815507ea067c514839d07420acc28443d983e6)))) (q (q (ReplayFast.packedGroup 6 0x17ec339803b006e04ac0b7844102be0fdc06081930daa1d4c13e8469050a0a2c51a82bd080902761f88673006e05dc2fd809d05021d4c06081ef05e600da0f7c27d0bf600ec01b817702661b540c9828508d228d428f839d14a200820efc29702aa087a093c4090041044610289f3049d030e29786fa81831d1c3388021006e17e413a88ed092a11bc06084090e9d030601b80770e96077c3828021052e05bc01f85390a6e057c091853503261b540938269048a119c234828b148e28d4088840501b60e7406080c30205077e0ef8715004205ac30285f883bf01dc3a583c100421d2414b815f0df205cc066854704ea17e20bcc1790391075e21680a5016625e20a2c145131e265c1b88998828b05141bd8375133505160a289908393227c1bc837f13c905e61bb838113bd03ee196817881cf242c07380fb01ca23ba0e2c37b1305070e14a8293020507060ac820e817b0c7c26440558516223405e8054828b0dbc4c9410787ba131a07cc1070289039e07c80e6837f0a74104400182be0002042c0850459017e042805e81e305dc078410d8976043426040f188ce03c45008a4b050a0a0c44b41bb82e61bca094c1730251034606480d10db506ce14b828c80f3108c1978078809306c402483e4833f0cfc0fc419182de00fc093418f944a2874164418d807605ee066829d02e60824145838482db1c9406389b2827f0fc41de8443098902761de809d04a5045e08b813e82370ae40b641198232046a0b6c2c3068d056e12a826112d50516174884b10da085443c413f938a23740e789ba820f20c408341378426075c0e184b0825f024c17180f580f60be403e801d01e904b6023890c81eb006c07a4117822e26f40e888da822f072c0e688de81d3039c49580e911e5039e07380ff120901e6230827080330c8400c405d8162273201ac1ed052100b617a81f300f1005601a802d0cc60052019c201093a0bc200ac98911ca22c44598943001a021c4e58015139e0e040e882d9045a254c031805d03c6067c0db82e700b2098c0df81c11406282c019839905a5017600a89cf093604dc4754015928626244728015047a0b7c4e5812d06860c8c19389d709260de409740159286239417089c3047a272c08b8989010e017400a88ea826f250c16c88e5002a2624043800d138612dc100805d0876060421082f10692275a096c08706320bda08dc11b04cd00b60168035025a01cc09b832d03c504de4ea89cf13120df42168a07096e0d241c78835067e214a096c98911ca275403989cf06fa272c1cb812d03c60bbc13d8a39025f1ce410b8740825b281c08b89c303de1cca08fc203083a0712016c8e513aa250c0068989010e02c40168455083e04b40e3811e825b23944ea8943131202c4043802d08aa107c00689cb022e047e10088ea822f07440e689cf05c2270a08ac3fb066503de4048696813b132c222815a806b027401a818e813704cc14c406f807604fa022c26f008900d608f81b30136045c03784a1006a0504155827d135a06c44e1834d026604ba037ca0900de262407b89ad02660c0a07bc30b0a4e149437586ef0dda17ac14e800114321b1c204406f8dce01bc4d681370c5d01be08a89a51222131c07b806f13b1045e04d8a090366047c188832502da262408b89ad0266063208bc1650242045c4a980bb03261834233409b8366047c0c8812d037611841b0814503920c5c0ef89ad149e0fac04d827d140e0a644e1812b02f5077e08f81650242077c3c987bf083221720efc1211312047c0b2819308ce28040ef80c70e0e187439f41df8f461da413286fa83930ab40a189ac828b064423083610efa205401788ea825b06cc18e8311028a26b4095812d0cad06ce34c86831312031c339417b8f7e1e943db416d8f26012c3d0416786c21182097c80f1032069c400411f9372059c0b68a09023e04ba0b6c1c908620c44305882482cf1a0c34c811f02da28243454107843a20ec111885c813b041c0bd81df04ee02740b3877113720cec3f5862513120b6c37284a1006a1f7c13e81b3056a1fc219dc989067612840a08035093e09f41ce81b313860d34536844d146a0d4408189b710dd0d46393884f034e21f21a6c6470ca218f219dc26d060718842f5409d8fb2059c0ce809d12dd09de13b817a85b704ec18589ac84ef1a4c13b816683bf0cec1818311031a077c16d433b8d321aec34986b10bc604f4341816903261af423483f5053a2772192c8710096220a18ec7bf00961f32188c80f00962082185c1170616254a04ec77d013a00da13bc68304ee19ca185c08311c90c0e3f5804b0fe9077e36881de831b0c2c323416782ce063213bc19d0799083e1d489d8831f0d140c789d48343177c2f081a70bb9041e0d0820f0d7a1a4c35c8277098611bc08386828343083c0bd83030342189432c865502d60fd414e82090c1d06860d0826d0fe5068601d83110fee014c0d0431180960cdc4ea83110fea0f2419282e505ce25ac4e188a704fe252c3f843038fd6191c029816b00760c0c1c2431188e614cc536420f9046083c1a289d484ef1af423886b0831f063c440827710dd083e107880e8617012c32b418f86161d4419b873682f7063c0bd430b86720cfc436430983120f641ab84bc860b0c1432f833f0c910c1619c833b0c95074e0e9893e8563) (q (ReplayFast.packedGroup 6 0x5c64e2837d130105b64c289cd06ee27420adc3fb0661056613989e9145212242468495050e11f4222846f07aa0664120819282af055c4114125824a1e9c069c0d3004104960638020820f225405a840e80c30184032809c815f041c09280b3015e2512077c18901dd055e03b869c82ab05740a4c16302ad0306060890a828b051440381590fa905160af81530fc904fe23f820c81cb039411582ee8277024c50240e584b209440f0401f803e02bc07288ba8013097412c8231001104de0c086630061049e13a8531027104460f688bf013903fe194834281130b2c147842306c212fc176815b0111016e0f5821702e600bc07f805b0602093410340f7852a152a042c00f0109022607b808881df00bc1ab811081570b0403082cd068e02aa00fc2291175002600f8008816b02d444588930166223a05ac0ef015e02d445240ef915a02c4450400182be00040778408824b04944c8411d824e04dc08e88ba826f02c405988bc824f236446080af11c1049605a8920823b02d4468410b802e115c10140ff94021224227847f136a090c0d740fb820621d410a8844807b00f420d40ef88ce11a45008a4b146a290407740eb94160b9c1a340d58272295406a40e1828a05e41be81c8810b0b5c0e7808481b7283c1a340698bca197c318815f0cbe18c406d866100de01dc32e80e10ca609f401080fb060a0aa415f8297127e01a42f680eb01fe2432075c9ab0282064420140e1804201bc13586310cbe0a5c07040db8cbe18c416a865f01b618c40ec806e81b701bc329840b0cbe18c421380db02be19741e585e5029603c40bb839d01d6064a070c2b30c2102a60b0816c80df00843cf881f11021ae40b9886d0caa04cc03740a381c202a405280a3111d02a645080a91115041e4e3893b01622602080c1a903e503de0d48136811306a404440f383520a92076c1a908a103a60d481e6801306a4004405d81d224f402e898281d303a405780b5132d03a64a380b31245039605288b881bb0bec1c840d785ca0ed2061c21901ed019e06b84ff01ae137406e80e50b26165c061803b0882162c13e851f073a09d414b84010ae6019c2b682ff01d2166a033c39d00c2019c083827500c2019c478811d02ca22340d940eb8242285a072c0d701ba01dc27f40db852e09cc09f40d781ca0b4403082c100ce035c07684c701b6108c1d740c38242030a072c0dd01ca03ac0af80f30b02153427d829702e60b3c14581bf0aed03ce07280e9084e057c00a40e581d603742c285170ba60b4416682c70582019c2b380f301d2109c2eb836703560d3c07289a681e703340b9819508da0eec27640eb81ba018403380f30202077c090815501d6063a080c26d09d903ce0a480dd0a2e112428784d7026609d408588ed090a04ec27c84950a26059408e846f028203cc27940dd81ba1634080850a822b0e741ad4101820203a42be410184da1392074c3fb0471039e0af819281bb035c030806701b7131c07683dd0849035e061806100ce242a061c06100ce030607380e8813b02ac010404d84ea10541178170808b09d401d816f02560e8c0264043892a04cc0af84a2806f02d4493403183ae10b44b080ad133900860108043013a176408a8043024a03042ec822b0186027406b85f10c2a03742f9804501b600dc0af812302de10fc018819281af0494060827d01f6010c06185d90456027401b815f024e17cc0ef80d7031e04044a184230bdd063e14b84a4824f0aa43cd818b0656027c50f41258186010c04e826b13d6122c51a83a9080217cc2ec85f7024a00dc0af843f12be17c41e085fc824b010c04e85d9022b01dc2ff40c38186010c301405784e608ec4f4404587f60aa402b4043824e030c04e81250eba1cf44fb848d145e010c06080c30cf2011401b40438186045404e873d13ee122c21c8295079615142a4827d1122147c0d282eb0086286c3a24125824a04543cd818b0692287a093c0c3013a01dc33c809d024a0454154818b143e0e94060822b081d049601b8127024a027413a8021026604ee36688ec824f049404e82750cd600ec14f812705ee04ec5268196824f0274335812504ea081404e803b04ea0a7c09986f3013a01dc38d80c30e3e0b2451287130e32108c18b872e824b04940b581ba824b19ac0b48666822b049c08a86ff0cd209b401b4115824e14ac2968125055200dc04e82750cd201dc385818f018208ac13e8133004223b40af849508de224428f819305d60eb41d5816506c60452093c021013a09d401b81270cde0a54259849508de04ac092810b0cd6057c12d8192824f00dc04e82f3077d049601b80c30e1e04ac04e8275018600840af85350cf100f62468a2f007a0492086c0f102ee064a061c09d021a09d401b80c303f203040108335052e0fc40d9813f073a0d6c33a410d8bb2030e0fc80c1013a00dc03b8177024e008414b810d0bfe09f4061851e824f00dc04e80f1024d0816500848911da00820fcc037013a076401041ef84d60a4c259848d145e01120c7c09d05261cb4245830700d6008204ec673013a00da061c39d14a102762fd80c3013a09b438b40c38e0e07bc010409d813a0aa42fd803b0a7614f43cd813301860f043a88021031e129c060827d03e7117c28f40c38ea6030c010409d8eae0274010418f86ca1bec0c7873e83df) (ReplayFast.packedGroup 6 0xec02a405f80be012a043c04b0d56214c3c58235091203dc41c4081809601f603e87ba80b700340258081010a057c02d408582661aac086815d0041020e13a83f102be04540d94081801a1774320815f07e2012c0a5810d08b60e74098863b058a17a203ec6ab030e190203dc3d100fa015e1e8808100961aac02b807b10561a22040c077009501f603c804b00fa012c03c805f80ee017c355407d80ee1ab203cc8570d5218fc4fc804b006e20dc4fb848904921e22025c6a500f22134025883280f728243e7842a80f301ec40080790d4901ee00687850d4a2004037884f02be20cc0c6863c80030fc40bb800080f31e14419885102ee213c1f880a90041019e0a085dd01aa199202dc29701860ec202bc04900b61a8c1d086a500be1ab44f4805709161a2451a89950d221e6c340834b02be04d40ac405b8d4a019c0b2822b00be1ab4255805b0d21019e35285dd027a018e09c849508de039a02fc2b70816030a02dc1690d01014e19f8002809320ec35088410c721ffc024884301e21022024c04900ee20fa024c6390ffe01240b98782809300ec13a800d107a1ffc14f8133144a1e0a01fc03f04ea04ac4f8403d871600ca01cc98111a207344bf401f830624640e8801f022d00ce4e188e5039a272a012c137042208f2006c03907f60aa40068033062e108c1e483e3007a0d741fe802506920542012c0670202009201cc021084600e201ec42300660c5c1ca403980f204da019c0330286108c010819d026d00ce033800d090e0f2421183e701e60e64060800d140a121a012c14d028e035c04e400d807a0094006827f04fa00cc1a5803902be0094006827f04fa108c1e4804900a60f041fe809b02ca26b40c983e108ce276423e83a904f1014e3ef87f10c4a1fac11b87ee80930fd4029403990de213c32c887d046e21ea019c03d004a003413f827d084611841a083ef00660124029865910fa00e4488405380a603ec4e5405383820a040d8834d138501263ef87f10c4a082c3fb403d80ce0222019c15f13a500960338089084600941fd83f90042028409b4025801a09fc13e84230906023c1a58165004a070c08180330762057c3ce86b700b621da019c63b03aa1932012c423011e0594241834b001a09fc13e8269052600f450480330762295c4f581210916012451a89c302fa068408280530c82192c30980250c9d00ce0a2815f02a600cc3f6403d80be057c031803d10721e2c420805b0d5500f614980330c9600f443040638f8a1f0c0ea87ba80bf0a4c1d88a570242048c02482af13850036010805f07f60b2c1e0827f04fa09a400680ab02c618d44038823102e1ecc149803c80bf00840a4800c806f05dc07881968067066c08482a0802f08f401b80170066250a00bc01703f500de4c48017133900ce05880028037006c00188fb014e23fa013c963014e25ea00ec01d0302236200ec0ad0166231200dc18f02f1004600880ad014a25f200bc0b3006d00464ab80b312c9003e0768424801b108c00a400793920c8446e89c9129e047c4c04003915a22bc00e8003000e2542001c003001a02444d5801b001d0036470800300fe23a44c2801713a224fc0068011139a0b6406380328023006c00180950021006e4c2801700362742001c8e9130a005c4e880bf0006009c4e6816d0dbe02344704027804e254447088e9130a005c4e880bf0006020c00d86de804f000c45688af01ea04bc15d809f0139006e1bc89c6802f000c45688af002e2544009812f0026005c4a88985139a238404688e900060d244b689c7016e0e0436f80910021005e003801386920272003c073000d00464d5800f91c2000c0968068800f2734470898511d202e44e3805f1219000e0018017002201f406e4003930a238400189bf138e07344748013001e00441b688ad115e006c0138435088e018c4e681e30346001c1c6866480c7281400ec40f0139006e0468087139a281449f40038006005c00880dd0006005c00e801b115e034450382ef032a0fb2001c017002201f44ea89850712274417081db03ba271c470801700c60044001800511d202fc0ff88ad115e01ec36e8119011626aa00bc95111c2005c0418984802f00440408017038e02144df82e1139a031e0e889c6810b07344e34081801e003406c4017802e00441b680270876108406389cd010a020406cc9bf00e224fa063c98502160362008c07f130a031c49f80f9139a0c5c1898319036a271c4df82dd002223840e688e9040210cc21a88e7088e06b4119810f012a254410180d8821f26ac49a83b303a503e617e80c701a306a404e40c780422384063810f137d031e06380f906da281c0e3839111d2261403f834912da0344005890c821f003c07c89cd039e031c4c2807f06da0e441a4896d11d2034605b80d0818f03e44e6898500fe0db4063810f12a202444d588e9138e074419689bf0e46068c09e8608821f2734042832d137d03e64c2807f0632024c17088e112a226fc00b800f13aa0e244e889c70406073422b40d993a20e244ea40d181b2043c10040cf84be0a9c45585f501f1031606780d10efe031437441a986920e420ccc107013900f610d803c832b095c11f419182c6057441440ab82ba058c40e406580ca02aa0c7c0b3015a23e20c0c0a5119d05e647e80a5120105c60b8837f0389))) (q (ReplayFast.packedGroup 6 0x3e007811b00ca00dc00f82e701c60d1c01a8329064e2224148400f842200941968027001d0036196817f001d0016002800b802e0082002c699062218bc002800d10490016411880f0efa062400583f1102a001415184c9146a00a440c835b073a1fe401040298efa062441183f10016205400280bd054500162c683c70f5e01041a580290009010641183f1101e0a742088413099e11e42408a2314de0a240358819112206940cf802080670aa401140158066005201fc36d018900de01b8014805f0db40924029805e00a201ec36d068900e63988014806b03a4014402b87f600a2013c38b0029008e1b68426803306141a4802a801f001c00780a50046009c00c403380720002015c0e107220052014c02102aa001a006c00d002900060198049000100560158029006a01bc0148829052e01a4396848b060e0054035881a802b0054154827d0a3e0afc0108711033100d601a8826803b0074003400183ca000201cc315000100ce13f8000805300cc015801500de00e420182a910e601a44fb8489140229b43fd83fb0316053c0f7802910fd00e6015816f00de00cc0348125007d00ce0198020806b01dc037402b8d361b04359802b004100ce0b08006802b109c00a8191004100be02080de805b0c6c000400b86ae002a00fc185003d009e2ae81cb03a2232200cc97512e60734466400f83c6000400c8027001e2352013c1cb03a2234a00cc1e30002263c46b81cd1319005e0ae80068027055c416400f9316073c4c7400980120a42003c007001e06dc115849b068a004c02c838b0632281400b401384be03aa007c007068a001c01e8001061a0cf400c87230096117400b4007800e003c50380730095001e003801500a2009c00980990855009e06784288027001c00a801300d2014401780e50066009c0298034804f000c016801b008e009a019c32d012e012a017c0b5013a044402982908027000c0278171069200ba003c00700260e4c1c8831900a1004e0098007065a0062016c8d1014e231a00cc04b0e462812003c001001e281c0038032801f000408e80af001e0744170805c801f0474001804d0071001e1b6800100a201fc001806100960c5c1c48313061e00e400780b1014e011400c80071376270449c83210126253405d802d042a086c3c940078006073445588a9015e024c00381fd00690066058807f117a024c46188e311ba006445a405382b6109a028c0510042014c02b809d1112028c505805480af01c4025405380a2015c036805280af0ca402ac04b00b206dc12a80da80a7041c0104051804228140288021140a041c1c582df01fd014604e888901460e2c16f8a0c809f013c1bf8371130d013e4c083731391013605780b1039a24e201ec03d022d012e0f18117000101260de8000808b259c4b481cd118d010e10b8948806f0e2c11e402f80e6027200fc01f0047078c000400b81de0a2c01780ef07b20c24143844f049604fa000c0370d5600dc0118001001a1aa401b85dd00aa012c09c849508de002c348813d08ee1a02011c03700461a9a01bc0370046002c3f0805510a605ac025860500d100de0258001001600dc03b800d0fc500de025800100ee010c02a816b00960004302805a80030004321800100161f9c01b826d00a900de00086ac80570d140b080528017000402a804500f6002c356800d0d51002e02a804500f60134005802b001a1e22015c04d008a002c000878c801700ec025805500ae04e42448a0100f600040b9803708a6013c02881b9059200ac024805f02ce16bc2d8800b0f79017e02a81730272122450081b90056114c028804f0b4e16a400587b880af015403d800110b2010e0068854806f0004021803710b1010e02a81730266010a022c055009a012c01186a70f0e20d40b9829510a6057c1d8400b807609d40b9829f008a049c065800b08f501360118069009a015402b805b801a18fa026c0010c85010e02a80630095008e02685dd00960134340804300aa008c34f404380861a24026c04b00aa010c02687bb0f6a017c3b2404d809601340338640809b012c02a816f01a600fa021c04d0002015402180cd0f19010e02a804d0002216402580430c850136026805500b60082033c0550c6e182402fc15f052e05ec123812880b70db40b08339068a000a026c6410d5600de02a803704da1f9201bc05500960aa41fd818b029e07bc4248029895e07c2000c0010bba012c02a805f006e0f6c14b815f076205d4014805b0ec900a6205805f00020154099803702be0f6c01483f10502012c0418846806f00dc0434029809601541b68427135a1aac033868880030154000804b01e210240424001809a015450880290d0200a430480550aaa155c000878a8087010c09c404d80aa01d402f402980be0154014804d00eb01a402d808107b6185a026c0550052012c03a815f0c8100de02a804b00be016c03e402980be015401481330096013401b86a700b61a22014c05500f200a404481ab0d550226099805480f301540ba84d108de296a000c03b02ee04cc00082851479017e02f840b00f2015203ac175053601d406682450506151a02ac69700aa030c314804b111a201c02587fd052a1cb407e833f0041015634b804b00ee201400687751006201c02587fd044e0cdc07b8489091e2804089862901fa) (q (ReplayFast.packedGroup 3 0x2414a8013001e07dc0fa81e903d607c43bd81a700361de4016800080330084006800900222782009c003002500360018811001a000c437400d803a007c001803b04ea04cc3ca80190019007e00186b4803b000c325400d82e627c2001c00d00420054001400d801a0082002c0330009006e01f8004803300bc002401781ee001200ac03d000900461588004801f0324002400d86720012004c2250009001e01180048007058c00140058042003c0cc800f00120074003800b000a0034008801b008e176c315863500ee25240218633044200543164009802e0194257801900da0f5c09d89e70011005e00780390061) (ReplayFast.packedGroup 1 0x580010006208a000c01500420004006800900222642000c00d0042004400c80070056001400b848b0872)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14730 : (runProg 6 (evenMask 217) (s14730,get4 s14730 0) p14730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h26 h64 h70 h72 h78 h80 h87 h90 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 Z284 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 Z288 70) 72) 78)
  have u71 := (R u80 (R u72 (R u70 Z381 70) 72) 80)
  have u68 := (R u80 (R u72 (R u70 Z390 70) 72) 80)
  have u88 := (R u80 (R u72 (R u70 Z393 70) 72) 80)
  have u104 := (R u80 (R u72 (R u70 Z394 70) 72) 80)
  have u77 := (R u80 (R u78 (R u70 Z699 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 Z708 70) 78) 80)
  have u94 := (R u80 (R u78 (R u70 Z711 70) 78) 80)
  have u110 := (R u80 (R u78 (R u70 Z712 70) 78) 80)
  have u79 := (R u80 (R u78 (R u72 Z805 72) 78) 80)
  have u76 := (R u80 (R u78 (R u72 Z814 72) 78) 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s14730 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5756 u96 96) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,Z2012,(R Z3179 u64 64),(R (R (R Z4964 u76 76) u86 86) u126 126)⟩,⟨⟨Z993,(R (R Z5864 u112 112) u126 126),Z993,Z993⟩,(R u45 Z2299 45),Z3707,(R (R Z5226 u79 79) u87 87)⟩,⟨⟨(R u26 Z1322 26),(R (R Z7234 u74 74) u88 88),(R u26 Z1322 26),(R u26 Z1322 26)⟩,Z2648,(R (R Z4216 u79 79) u96 96),(R (R Z5444 u86 86) u96 96)⟩,⟨⟨Z1588,(R (R (R Z7654 u88 88) u94 94) u104 104),Z1588,Z1588⟩,Z2859,Z4538,(R (R (R Z5549 u87 87) u96 96) u126 126)⟩⟩,⟨⟨⟨Z149,(R (R Z5780 u96 96) u112 112),Z149,Z149⟩,Z2060,Z3263,(R (R Z5004 u76 76) u102 102)⟩,⟨⟨(R (R Z1093 u69 69) u86 86),(R (R Z6458 u88 88) u94 94),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,(R u45 (R u43 Z2393 43) 45),Z3825,(R Z5278 u79 79)⟩,⟨⟨Z1413,(R (R Z7428 u88 88) u104 104),Z1413,Z1413⟩,(R u49 Z2682 49),Z4280,(R (R Z5464 u86 86) u96 96)⟩,⟨⟨(R u113 (R u65 Z1720 65) 113),(R Z7701 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2958,Z4596,(R (R Z5578 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u107 Z554 107),(R Z5800 u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,(R (R Z2206 u74 74) u110 110),Z3433,(R (R Z5027 u76 76) u126 126)⟩,⟨⟨Z1167,(R Z6789 u68 68),Z1167,Z1167⟩,(R u113 Z2510 113),Z3878,(R (R Z5308 u79 79) u126 126)⟩,⟨⟨Z1448,(R Z7459 u94 94),Z1448,Z1448⟩,(R (R Z2781 u102 102) u126 126),(R (R Z4363 u86 86) u126 126),(R Z5490 u86 86)⟩,⟨⟨(R u107 Z1819 107),(R Z7779 u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u43 Z3009 43),(R Z4656 u112 112),(R Z5683 u102 102)⟩⟩,⟨⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5821 u102 102) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u107 Z2238 107),Z3578,(R Z5053 u76 76)⟩,⟨⟨(R Z1304 u90 90),(R (R Z6852 u68 68) u94 94),(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u113 Z2551 113),(R Z4088 u76 76),(R (R Z5338 u87 87) u126 126)⟩,⟨⟨Z1534,(R (R Z7577 u64 64) u88 88),Z1534,Z1534⟩,Z2821,(R (R Z4404 u87 87) u112 112),(R Z5521 u87 87)⟩,⟨⟨(R (R Z1885 u68 68) u104 104),(R (R Z7839 u64 64) u104 104),(R (R Z1885 u68 68) u104 104),(R (R Z1885 u68 68) u104 104)⟩,Z3094,(R (R Z4931 u76 76) u79 79),Z5721⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z5760 u96 96),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z2020,(R Z3184 u64 64),(R (R Z4970 u76 76) u87 87)⟩,⟨⟨Z1005,Z6300,Z1005,Z1005⟩,(R u45 Z2310 45),Z3758,(R Z5249 u79 79)⟩,⟨⟨(R u26 Z1326 26),(R (R Z7247 u64 64) u74 74),(R u26 Z1326 26),(R u26 Z1326 26)⟩,Z2654,(R Z4232 u79 79),(R Z5450 u86 86)⟩,⟨⟨Z1592,(R (R (R Z7659 u64 64) u88 88) u94 94),Z1592,Z1592⟩,Z2871,(R Z4564 u96 96),(R Z5556 u87 87)⟩⟩,⟨⟨⟨Z315,(R (R Z5784 u96 96) u126 126),Z315,Z315⟩,(R u45 (R u43 Z2103 43) 45),(R (R Z3315 u96 96) u112 112),(R (R Z5012 u76 76) u96 96)⟩,⟨⟨Z1100,(R (R Z6578 u94 94) u104 104),Z1100,Z1100⟩,(R u109 (R u107 Z2420 107) 109),Z3854,(R Z5282 u79 79)⟩,⟨⟨Z1418,Z7434,Z1418,Z1418⟩,(R u113 Z2714 113),Z4312,(R (R (R Z5468 u86 86) u96 96) u112 112)⟩,⟨⟨Z1743,(R Z7736 u94 94),Z1743,Z1743⟩,(R u26 Z2965 26),Z4611,(R (R Z5586 u87 87) u126 126)⟩⟩,⟨⟨⟨(R Z587 u16 16),(R Z5805 u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,(R u43 Z2221 43),Z3439,(R (R Z5032 u76 76) u102 102)⟩,⟨⟨Z1205,(R Z6811 u68 68),Z1205,Z1205⟩,(R u113 Z2515 113),Z3882,(R (R Z5317 u86 86) u96 96)⟩,⟨⟨Z1466,Z7484,Z1466,Z1466⟩,(R (R (R Z2786 u86 86) u102 102) u126 126),(R Z4368 u86 86),(R Z5495 u86 86)⟩,⟨⟨Z1847,(R (R Z7784 u94 94) u104 104),Z1847,Z1847⟩,(R u107 Z3031 107),Z4680,Z5694⟩⟩,⟨⟨⟨(R u26 Z894 26),(R (R Z5826 u102 102) u126 126),(R u26 Z894 26),(R u26 Z894 26)⟩,Z2242,Z3615,(R (R Z5210 u79 79) u86 86)⟩,⟨⟨(R u26 Z1310 26),(R (R Z7141 u71 71) u94 94),(R u26 Z1310 26),(R u26 Z1310 26)⟩,(R u113 Z2555 113),(R Z4108 u76 76),(R Z5378 u96 96)⟩,⟨⟨Z1574,(R (R Z7599 u94 94) u104 104),Z1574,Z1574⟩,(R Z2836 u87 87),(R (R Z4416 u87 87) u126 126),(R (R Z5527 u87 87) u112 112)⟩,⟨Z1890,Z3102,(R Z4943 u76 76),(R Z5726 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R (R Z5766 u96 96) u102 102) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z2047 u71 71) u104 104),(R Z3235 u64 64),(R (R Z4975 u76 76) u87 87)⟩,⟨⟨Z1017,(R Z6316 u94 94),Z1017,Z1017⟩,(R (R u109 (R Z2328 u77 77) 109) u110 110),Z3762,(R Z5259 u79 79)⟩,⟨⟨Z1383,(R (R (R Z7264 u64 64) u74 74) u94 94),Z1383,Z1383⟩,Z2665,(R Z4240 u79 79),(R (R Z5454 u86 86) u96 96)⟩,⟨⟨(R (R (R Z1623 u79 79) u87 87) u96 96),(R (R Z7674 u88 88) u104 104),(R (R (R Z1623 u79 79) u87 87) u96 96),(R (R (R Z1623 u79 79) u87 87) u96 96)⟩,(R (R Z2889 u88 88) u104 104),(R Z4576 u96 96),(R (R Z5560 u87 87) u102 102)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z5789 u102 102),(R Z323 u8 8),(R Z323 u8 8)⟩,(R u109 (R u107 Z2141 107) 109),Z3339,(R (R Z5017 u76 76) u96 96)⟩,⟨⟨Z1108,(R (R Z6598 u64 64) u94 94),Z1108,Z1108⟩,(R (R Z2459 u16 16) u64 64),Z3861,(R (R (R Z5287 u79 79) u102 102) u112 112)⟩,⟨⟨(R u26 Z1424 26),(R Z7444 u94 94),(R u26 Z1424 26),(R u26 Z1424 26)⟩,(R u113 Z2725 113),(R (R Z4330 u86 86) u96 96),(R (R Z5472 u86 86) u96 96)⟩,⟨⟨(R Z1778 u102 102),(R (R Z7758 u64 64) u104 104),(R Z1778 u102 102),(R Z1778 u102 102)⟩,(R (R Z2995 u90 90) u126 126),Z4619,(R Z5668 u96 96)⟩⟩,⟨⟨⟨(R u45 Z633 45),(R Z5810 u112 112),(R u45 Z633 45),(R u45 Z633 45)⟩,(R u107 Z2226 107),Z3465,(R (R Z5042 u76 76) u112 112)⟩,⟨⟨Z1214,(R (R (R Z6820 u68 68) u88 88) u94 94),Z1214,Z1214⟩,(R u113 Z2519 113),Z3886,(R (R Z5322 u86 86) u112 112)⟩,⟨⟨(R (R Z1517 u77 77) u94 94),(R Z7535 u94 94),(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,Z2797,(R Z4380 u87 87),(R (R Z5499 u86 86) u112 112)⟩,⟨⟨Z1856,(R Z7791 u94 94),Z1856,Z1856⟩,Z3052,(R Z4708 u112 112),Z5702⟩⟩,⟨⟨⟨(R (R Z932 u66 66) u86 86),(R (R Z5831 u102 102) u112 112),(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,(R u43 Z2247 43),Z3620,(R (R Z5216 u79 79) u86 86)⟩,⟨⟨(R u26 Z1314 26),(R Z7192 u74 74),(R u26 Z1314 26),(R u26 Z1314 26)⟩,(R u49 Z2576 49),(R Z4120 u76 76),(R (R Z5419 u86 86) u87 87)⟩,⟨⟨Z1579,(R Z7612 u104 104),Z1579,Z1579⟩,Z2843,(R Z4508 u126 126),(R (R Z5537 u87 87) u112 112)⟩,⟨Z1964,(R u45 Z3108 45),(R (R Z4954 u76 76) u86 86),(R Z5738 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z5774 u96 96) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,Z2052,Z3258,(R (R Z4994 u76 76) u102 102)⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z6406,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,(R u45 Z2334 45),Z3773,(R (R (R Z5272 u79 79) u96 96) u112 112)⟩,⟨⟨Z1394,Z7418,Z1394,Z1394⟩,Z2673,(R (R Z4248 u79 79) u126 126),(R Z5460 u86 86)⟩,⟨⟨(R (R Z1651 u16 16) u64 64),(R Z7679 u88 88),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,(R u113 Z2928 113),(R (R Z4584 u96 96) u126 126),(R (R Z5570 u87 87) u126 126)⟩⟩,⟨⟨⟨(R u26 Z475 26),(R (R Z5794 u102 102) u126 126),(R u26 Z475 26),(R u26 Z475 26)⟩,Z2178,Z3357,(R Z5022 u76 76)⟩,⟨⟨Z1154,(R Z6780 u68 68),Z1154,Z1154⟩,(R u113 Z2506 113),Z3868,(R (R Z5303 u79 79) u112 112)⟩,⟨⟨(R u26 Z1429 26),(R Z7454 u94 94),(R u26 Z1429 26),(R u26 Z1429 26)⟩,Z2749,(R Z4348 u86 86),(R (R Z5484 u86 86) u102 102)⟩,⟨⟨Z1784,(R (R Z7775 u64 64) u94 94),Z1784,Z1784⟩,Z2999,(R Z4636 u102 102),Z5677⟩⟩,⟨⟨⟨(R Z748 u16 16),(R Z5816 u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u107 Z2232 107),Z3506,(R (R (R Z5049 u76 76) u112 112) u126 126)⟩,⟨⟨(R Z1226 u8 8),(R (R Z6825 u68 68) u88 88),(R Z1226 u8 8),(R Z1226 u8 8)⟩,(R u49 Z2526 49),(R (R Z4056 u76 76) u79 79),(R Z5326 u86 86)⟩,⟨⟨(R u26 Z1526 26),(R (R Z7569 u88 88) u94 94),(R u26 Z1526 26),(R u26 Z1526 26)⟩,Z2810,(R Z4388 u87 87),(R (R Z5504 u86 86) u126 126)⟩,⟨⟨Z1862,(R (R Z7796 u64 64) u94 94),Z1862,Z1862⟩,(R Z3078 u64 64),(R (R (R Z4922 u76 76) u79 79) u86 86),(R (R Z5712 u96 96) u112 112)⟩⟩,⟨⟨⟨Z959,(R Z5843 u112 112),Z959,Z959⟩,(R u43 Z2252 43),Z3671,(R (R Z5221 u79 79) u86 86)⟩,⟨⟨(R u26 Z1318 26),(R (R Z7215 u74 74) u88 88),(R u26 Z1318 26),(R u26 Z1318 26)⟩,(R u113 Z2605 113),(R Z4206 u79 79),(R (R Z5425 u86 86) u87 87)⟩,⟨⟨Z1583,(R Z7629 u64 64),Z1583,Z1583⟩,Z2850,(R Z4524 u102 102),(R (R Z5544 u87 87) u96 96)⟩,⟨(R Z1968 u6 6),(R u109 Z3145 109),(R (R Z4960 u76 76) u86 86),(R Z5746 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z5757 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,Z2015,(R Z3180 u64 64),(R (R Z4965 u76 76) u86 86)⟩,⟨⟨Z995,(R Z5867 u112 112),Z995,Z995⟩,(R u45 Z2300 45),Z3708,(R (R (R Z5230 u79 79) u87 87) u112 112)⟩,⟨⟨(R u26 Z1323 26),(R Z7238 u74 74),(R u26 Z1323 26),(R u26 Z1323 26)⟩,Z2650,(R Z4220 u79 79),(R (R Z5446 u86 86) u102 102)⟩,⟨⟨Z1589,(R (R Z7655 u88 88) u94 94),Z1589,Z1589⟩,(R Z2864 u64 64),Z4540,(R Z5552 u87 87)⟩⟩,⟨⟨⟨Z156,(R (R (R Z5781 u96 96) u112 112) u126 126),Z156,Z156⟩,Z2061,Z3295,(R Z5006 u76 76)⟩,⟨⟨Z1096,(R (R Z6460 u88 88) u94 94),Z1096,Z1096⟩,(R u45 (R u43 Z2394 43) 45),Z3829,(R Z5279 u79 79)⟩,⟨⟨(R u26 Z1414 26),(R Z7429 u88 88),(R u26 Z1414 26),(R u26 Z1414 26)⟩,(R u113 Z2708 113),(R Z4284 u102 102),(R (R (R Z5465 u86 86) u96 96) u102 102)⟩,⟨⟨(R u113 (R u65 Z1723 65) 113),(R Z7703 u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u26 Z2959 26),Z4600,(R (R (R Z5579 u87 87) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u107 Z558 107),Z5801,(R u107 Z558 107),(R u107 Z558 107)⟩,(R u43 Z2212 43),Z3434,(R Z5028 u76 76)⟩,⟨⟨Z1168,(R (R Z6797 u68 68) u94 94),Z1168,Z1168⟩,(R u113 Z2511 113),Z3879,(R (R Z5313 u86 86) u87 87)⟩,⟨⟨(R (R (R Z1460 u76 76) u90 90) u96 96),(R (R Z7460 u64 64) u94 94),(R (R (R Z1460 u76 76) u90 90) u96 96),(R (R (R Z1460 u76 76) u90 90) u96 96)⟩,(R (R Z2783 u86 86) u102 102),(R Z4365 u86 86),(R (R Z5492 u86 86) u126 126)⟩,⟨⟨(R u107 Z1827 107),(R (R Z7781 u64 64) u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u43 Z3011 43),(R Z4668 u126 126),(R (R Z5685 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5823 u102 102) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u107 Z2239 107),Z3591,(R (R Z5193 u79 79) u86 86)⟩,⟨⟨(R Z1305 u90 90),(R (R Z6853 u68 68) u94 94),(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u113 Z2552 113),(R Z4096 u76 76),(R Z5358 u112 112)⟩,⟨⟨(R u26 Z1537 26),(R Z7588 u94 94),(R u26 Z1537 26),(R u26 Z1537 26)⟩,Z2827,(R Z4408 u87 87),(R (R Z5522 u87 87) u96 96)⟩,⟨⟨(R (R Z1886 u68 68) u104 104),(R (R Z7842 u64 64) u104 104),(R (R Z1886 u68 68) u104 104),(R (R Z1886 u68 68) u104 104)⟩,Z3099,(R (R (R Z4932 u76 76) u79 79) u112 112),Z5722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5761 u96 96) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,Z2021,Z3211,(R (R (R Z4971 u76 76) u87 87) u102 102)⟩,⟨⟨Z1006,(R Z6302 u88 88),Z1006,Z1006⟩,(R u45 Z2311 45),Z3759,(R (R Z5253 u79 79) u112 112)⟩,⟨⟨(R u26 Z1327 26),(R (R Z7248 u74 74) u94 94),(R u26 Z1327 26),(R u26 Z1327 26)⟩,Z2659,(R (R Z4234 u79 79) u112 112),(R Z5451 u86 86)⟩,⟨⟨Z1611,(R (R Z7667 u88 88) u104 104),Z1611,Z1611⟩,Z2877,(R Z4566 u96 96),(R (R Z5557 u87 87) u126 126)⟩⟩,⟨⟨⟨Z317,(R Z5785 u96 96),Z317,Z317⟩,(R u109 (R u107 Z2129 107) 109),(R (R (R Z3316 u96 96) u112 112) u126 126),(R (R (R Z5013 u76 76) u96 96) u102 102)⟩,⟨⟨Z1102,(R (R Z6580 u94 94) u104 104),Z1102,Z1102⟩,(R Z2456 u64 64),Z3858,(R (R Z5283 u79 79) u126 126)⟩,⟨⟨Z1419,(R Z7435 u94 94),Z1419,Z1419⟩,(R u113 Z2718 113),(R Z4322 u86 86),(R (R Z5469 u86 86) u96 96)⟩,⟨⟨Z1754,(R Z7737 u94 94),Z1754,Z1754⟩,Z2975,Z4612,(R Z5653 u96 96)⟩⟩,⟨⟨⟨(R Z588 u16 16),(R Z5807 u112 112),(R Z588 u16 16),(R Z588 u16 16)⟩,(R u43 Z2222 43),Z3460,(R (R (R Z5034 u76 76) u102 102) u126 126)⟩,⟨⟨Z1206,(R (R Z6812 u68 68) u104 104),Z1206,Z1206⟩,(R u113 Z2516 113),Z3883,(R Z5318 u86 86)⟩,⟨⟨Z1489,(R Z7485 u64 64),Z1489,Z1489⟩,Z2787,(R Z4377 u87 87),(R Z5496 u86 86)⟩,⟨⟨Z1849,(R (R (R Z7786 u64 64) u94 94) u104 104),Z1849,Z1849⟩,(R u107 Z3035 107),Z4684,(R Z5698 u112 112)⟩⟩,⟨⟨⟨Z906,(R Z5827 u102 102),Z906,Z906⟩,(R u43 Z2243 43),Z3616,(R (R Z5211 u79 79) u86 86)⟩,⟨⟨(R u26 Z1311 26),(R (R (R Z7144 u64 64) u71 71) u94 94),(R u26 Z1311 26),(R u26 Z1311 26)⟩,(R u113 Z2556 113),(R Z4112 u76 76),(R (R Z5392 u102 102) u112 112)⟩,⟨⟨Z1575,(R Z7600 u94 94),Z1575,Z1575⟩,(R Z2839 u87 87),(R Z4420 u87 87),(R (R Z5530 u87 87) u126 126)⟩,⟨(R u45 Z1892 45),Z3103,(R (R Z4947 u76 76) u112 112),(R (R Z5727 u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z5767 u96 96) u102 102),Z88,Z88⟩,(R Z2048 u71 71),(R Z3236 u64 64),(R (R (R Z4977 u76 76) u87 87) u126 126)⟩,⟨⟨Z1019,Z6334,Z1019,Z1019⟩,(R u45 Z2330 45),Z3763,(R (R Z5263 u79 79) u112 112)⟩,⟨⟨Z1385,(R Z7411 u88 88),Z1385,Z1385⟩,Z2667,(R Z4242 u79 79),(R Z5457 u86 86)⟩,⟨⟨(R (R Z1648 u16 16) u64 64),(R (R Z7675 u88 88) u104 104),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R (R Z2890 u88 88) u104 104),(R Z4578 u96 96),(R (R (R Z5561 u87 87) u102 102) u112 112)⟩⟩,⟨⟨⟨(R (R Z455 u74 74) u77 77),(R (R Z5791 u102 102) u112 112),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,Z2155,Z3351,(R (R Z5018 u76 76) u96 96)⟩,⟨⟨Z1110,(R (R Z6600 u64 64) u94 94),Z1110,Z1110⟩,(R (R Z2460 u16 16) u64 64),Z3862,(R (R Z5288 u79 79) u102 102)⟩,⟨⟨(R u26 Z1425 26),(R Z7447 u104 104),(R u26 Z1425 26),(R u26 Z1425 26)⟩,(R u113 Z2726 113),(R (R Z4331 u86 86) u96 96),(R (R Z5473 u86 86) u102 102)⟩,⟨⟨(R (R Z1779 u66 66) u102 102),Z7764,(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,(R Z2996 u90 90),Z4620,(R (R Z5670 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u45 Z634 45),(R Z5812 u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,(R u107 Z2227 107),Z3467,(R Z5043 u76 76)⟩,⟨⟨Z1216,(R (R Z6822 u68 68) u88 88),Z1216,Z1216⟩,(R u113 Z2521 113),Z3910,(R Z5323 u86 86)⟩,⟨⟨(R u26 Z1520 26),(R (R Z7538 u64 64) u94 94),(R u26 Z1520 26),(R u26 Z1520 26)⟩,Z2801,(R (R Z4384 u87 87) u96 96),(R (R Z5500 u86 86) u112 112)⟩,⟨⟨Z1858,(R Z7792 u94 94),Z1858,Z1858⟩,(R Z3074 u64 64),(R Z4714 u126 126),(R Z5703 u126 126)⟩⟩,⟨⟨⟨(R (R (R Z934 u66 66) u86 86) u90 90),(R (R Z5833 u102 102) u126 126),(R (R (R Z934 u66 66) u86 86) u90 90),(R (R (R Z934 u66 66) u86 86) u90 90)⟩,(R u43 Z2248 43),Z3633,(R (R (R Z5217 u79 79) u86 86) u112 112)⟩,⟨⟨(R u26 Z1315 26),(R (R Z7193 u74 74) u94 94),(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u49 Z2579 49),(R Z4190 u79 79),(R (R Z5420 u86 86) u87 87)⟩,⟨⟨Z1580,Z7613,Z1580,Z1580⟩,Z2844,(R Z4514 u96 96),(R (R Z5540 u87 87) u126 126)⟩,⟨(R Z1965 u6 6),(R u45 Z3113 45),(R (R Z4955 u76 76) u86 86),(R Z5743 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),(R Z5775 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,Z2054,Z3260,(R (R Z4997 u76 76) u112 112)⟩,⟨⟨(R (R Z1041 u68 68) u88 88),Z6410,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,(R u45 Z2335 45),Z3794,(R (R Z5273 u79 79) u96 96)⟩,⟨⟨Z1395,Z7419,Z1395,Z1395⟩,Z2674,(R Z4252 u79 79),(R Z5461 u86 86)⟩,⟨⟨Z1678,(R Z7682 u88 88),Z1678,Z1678⟩,Z2942,(R Z4586 u96 96),(R (R Z5572 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u43 Z519 43),(R Z5797 u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,(R Z2202 u110 110),Z3359,(R Z5023 u76 76)⟩,⟨⟨Z1155,(R (R Z6781 u68 68) u88 88),Z1155,Z1155⟩,(R u113 Z2507 113),Z3873,(R (R Z5304 u79 79) u112 112)⟩,⟨⟨Z1430,(R (R Z7455 u94 94) u104 104),Z1430,Z1430⟩,Z2750,(R (R Z4350 u86 86) u112 112),(R (R (R Z5486 u86 86) u102 102) u126 126)⟩,⟨⟨(R u43 Z1789 43),(R (R Z7776 u94 94) u104 104),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u43 Z3002 43),(R Z4640 u102 102),(R Z5678 u126 126)⟩⟩,⟨⟨⟨(R Z749 u16 16),(R Z5817 u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,(R u107 Z2233 107),Z3546,(R (R Z5050 u76 76) u112 112)⟩,⟨⟨Z1254,(R (R Z6849 u68 68) u94 94),Z1254,Z1254⟩,(R u49 Z2529 49),(R (R Z4068 u76 76) u87 87),(R (R Z5330 u87 87) u96 96)⟩,⟨⟨Z1528,(R (R Z7572 u88 88) u104 104),Z1528,Z1528⟩,Z2815,(R (R Z4389 u87 87) u102 102),(R (R Z5506 u86 86) u126 126)⟩,⟨⟨Z1866,(R Z7833 u104 104),Z1866,Z1866⟩,Z3089,(R (R (R Z4927 u76 76) u79 79) u96 96),(R Z5713 u96 96)⟩⟩,⟨⟨⟨(R Z984 u87 87),(R (R Z5845 u112 112) u126 126),(R Z984 u87 87),(R Z984 u87 87)⟩,(R u107 Z2270 107),Z3672,(R (R Z5223 u79 79) u87 87)⟩,⟨⟨(R u26 Z1319 26),(R (R Z7218 u74 74) u94 94),(R u26 Z1319 26),(R u26 Z1319 26)⟩,(R u113 Z2614 113),(R Z4210 u79 79),(R (R (R Z5426 u86 86) u87 87) u112 112)⟩,⟨⟨Z1584,(R (R Z7643 u88 88) u94 94),Z1584,Z1584⟩,Z2852,Z4528,(R (R Z5545 u87 87) u96 96)⟩,⟨(R Z1969 u6 6),(R u109 Z3147 109),(R (R (R Z4961 u76 76) u86 86) u112 112),(R Z5748 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z5758 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,Z2017,(R Z3181 u64 64),(R (R Z4967 u76 76) u87 87)⟩,⟨⟨Z999,(R (R Z5868 u112 112) u126 126),Z999,Z999⟩,(R u45 Z2301 45),Z3713,(R Z5247 u79 79)⟩,⟨⟨(R u26 Z1324 26),(R (R Z7239 u74 74) u94 94),(R u26 Z1324 26),(R u26 Z1324 26)⟩,Z2651,(R (R Z4224 u79 79) u102 102),(R Z5448 u86 86)⟩,⟨⟨Z1590,(R (R Z7656 u88 88) u94 94),Z1590,Z1590⟩,(R Z2865 u64 64),(R Z4546 u126 126),(R (R Z5554 u87 87) u112 112)⟩⟩,⟨⟨⟨Z161,(R (R Z5782 u96 96) u112 112),Z161,Z161⟩,Z2063,(R (R (R Z3313 u96 96) u112 112) u126 126),(R (R Z5007 u76 76) u112 112)⟩,⟨⟨Z1097,(R Z6478 u88 88),Z1097,Z1097⟩,(R u45 (R u43 Z2395 43) 45),Z3830,(R (R Z5280 u79 79) u112 112)⟩,⟨⟨(R u26 Z1416 26),(R Z7430 u88 88),(R u26 Z1416 26),(R u26 Z1416 26)⟩,(R u113 Z2712 113),(R Z4293 u112 112),(R (R Z5466 u86 86) u96 96)⟩,⟨⟨Z1731,(R (R Z7704 u64 64) u94 94),Z1731,Z1731⟩,(R u26 Z2962 26),(R Z4604 u112 112),(R (R Z5580 u87 87) u112 112)⟩⟩,⟨⟨⟨(R (R Z559 u76 76) u79 79),(R Z5802 u112 112),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,(R u43 Z2213 43),Z3436,(R (R Z5030 u76 76) u102 102)⟩,⟨⟨Z1202,(R (R Z6806 u68 68) u88 88),Z1202,Z1202⟩,(R u113 Z2513 113),Z3880,(R Z5315 u86 86)⟩,⟨⟨(R (R (R Z1462 u76 76) u90 90) u96 96),(R Z7475 u104 104),(R (R (R Z1462 u76 76) u90 90) u96 96),(R (R (R Z1462 u76 76) u90 90) u96 96)⟩,(R (R (R Z2784 u86 86) u102 102) u126 126),(R Z4366 u86 86),(R Z5493 u86 86)⟩,⟨⟨(R u107 Z1828 107),(R (R Z7782 u94 94) u104 104),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u43 Z3016 43),Z4672,(R Z5691 u126 126)⟩⟩,⟨⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5824 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u107 Z2240 107),Z3613,(R Z5199 u79 79)⟩,⟨⟨(R u26 Z1308 26),(R (R (R Z6855 u64 64) u68 68) u94 94),(R u26 Z1308 26),(R u26 Z1308 26)⟩,(R u113 Z2553 113),(R (R Z4102 u76 76) u112 112),(R Z5368 u112 112)⟩,⟨⟨Z1572,Z7593,Z1572,Z1572⟩,Z2830,(R Z4412 u87 87),(R Z5523 u87 87)⟩,⟨⟨(R (R Z1888 u68 68) u104 104),Z7843,(R (R Z1888 u68 68) u104 104),(R (R Z1888 u68 68) u104 104)⟩,Z3100,(R (R Z4933 u76 76) u79 79),(R Z5723 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5762 u96 96) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,Z2022,(R Z3232 u64 64),(R (R Z4972 u76 76) u87 87)⟩,⟨⟨Z1008,(R Z6304 u88 88),Z1008,Z1008⟩,(R u109 Z2323 109),Z3760,(R Z5254 u79 79)⟩,⟨⟨Z1381,(R (R Z7261 u74 74) u94 94),Z1381,Z1381⟩,Z2660,(R (R Z4236 u79 79) u112 112),(R (R Z5452 u86 86) u126 126)⟩,⟨⟨(R (R (R Z1619 u79 79) u87 87) u96 96),(R Z7668 u88 88),(R (R (R Z1619 u79 79) u87 87) u96 96),(R (R (R Z1619 u79 79) u87 87) u96 96)⟩,(R Z2887 u104 104),(R (R Z4570 u96 96) u112 112),(R Z5558 u87 87)⟩⟩,⟨⟨⟨Z318,(R (R Z5786 u96 96) u126 126),Z318,Z318⟩,(R u109 (R u107 Z2139 107) 109),Z3319,(R (R Z5014 u76 76) u96 96)⟩,⟨⟨Z1104,(R Z6586 u94 94),Z1104,Z1104⟩,(R Z2457 u16 16),Z3859,(R Z5284 u79 79)⟩,⟨⟨Z1420,Z7442,Z1420,Z1420⟩,(R u113 Z2719 113),(R Z4324 u86 86),(R (R Z5470 u86 86) u96 96)⟩,⟨⟨Z1755,(R (R Z7740 u64 64) u94 94),Z1755,Z1755⟩,Z2986,(R Z4616 u126 126),(R (R Z5664 u96 96) u102 102)⟩⟩,⟨⟨⟨(R Z590 u16 16),(R Z5808 u112 112),(R Z590 u16 16),(R Z590 u16 16)⟩,(R u43 Z2223 43),Z3462,(R Z5036 u76 76)⟩,⟨⟨Z1210,(R Z6813 u68 68),Z1210,Z1210⟩,(R u113 Z2517 113),Z3884,(R Z5320 u86 86)⟩,⟨⟨Z1503,(R Z7532 u94 94),Z1503,Z1503⟩,Z2795,(R Z4378 u87 87),(R (R Z5497 u86 86) u126 126)⟩,⟨⟨Z1850,(R Z7787 u94 94),Z1850,Z1850⟩,(R u107 Z3042 107),(R Z4700 u112 112),(R Z5699 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z930 u66 66) u86 86) u90 90),(R (R Z5828 u102 102) u112 112),(R (R (R Z930 u66 66) u86 86) u90 90),(R (R (R Z930 u66 66) u86 86) u90 90)⟩,(R u43 Z2244 43),Z3618,(R (R (R Z5212 u79 79) u86 86) u96 96)⟩,⟨⟨(R u26 Z1312 26),(R Z7150 u71 71),(R u26 Z1312 26),(R u26 Z1312 26)⟩,(R u113 Z2557 113),(R (R Z4114 u76 76) u126 126),(R (R Z5410 u112 112) u126 126)⟩,⟨⟨Z1577,(R Z7601 u94 94),Z1577,Z1577⟩,Z2840,(R Z4474 u96 96),(R (R Z5532 u87 87) u96 96)⟩,⟨(R (R Z1939 u69 69) u102 102),Z3104,(R Z4948 u76 76),(R (R Z5730 u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z5769 u96 96) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,Z2050,Z3237,(R (R Z4978 u76 76) u87 87)⟩,⟨⟨Z1024,Z6336,Z1024,Z1024⟩,(R u45 Z2331 45),Z3764,(R (R Z5266 u79 79) u126 126)⟩,⟨⟨Z1387,(R Z7414 u94 94),Z1387,Z1387⟩,Z2671,(R Z4244 u79 79),(R Z5458 u86 86)⟩,⟨⟨(R (R Z1649 u16 16) u64 64),(R (R (R Z7677 u64 64) u88 88) u104 104),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R (R Z2891 u88 88) u104 104),(R Z4580 u96 96),(R (R (R Z5564 u87 87) u102 102) u126 126)⟩⟩,⟨⟨⟨(R u26 Z462 26),(R Z5792 u102 102),(R u26 Z462 26),(R u26 Z462 26)⟩,Z2176,Z3352,(R (R (R Z5019 u76 76) u96 96) u126 126)⟩,⟨⟨Z1113,(R (R (R Z6739 u68 68) u71 71) u94 94),Z1113,Z1113⟩,(R u49 Z2490 49),Z3863,(R (R (R Z5290 u79 79) u102 102) u126 126)⟩,⟨⟨(R u26 Z1426 26),Z7449,(R u26 Z1426 26),(R u26 Z1426 26)⟩,Z2734,(R (R Z4332 u86 86) u96 96),(R (R Z5479 u86 86) u126 126)⟩,⟨⟨(R (R Z1780 u66 66) u102 102),(R Z7765 u64 64),(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,(R (R Z2997 u90 90) u126 126),(R Z4624 u102 102),(R Z5672 u102 102)⟩⟩,⟨⟨⟨(R Z746 u16 16),(R Z5814 u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,(R u107 Z2228 107),Z3495,(R (R Z5047 u76 76) u112 112)⟩,⟨⟨Z1219,(R (R (R Z6823 u68 68) u88 88) u104 104),Z1219,Z1219⟩,(R u49 Z2523 49),(R Z3918 u87 87),(R Z5324 u86 86)⟩,⟨⟨Z1523,(R (R Z7556 u64 64) u104 104),Z1523,Z1523⟩,Z2804,(R Z4385 u87 87),(R (R (R Z5501 u86 86) u112 112) u126 126)⟩,⟨⟨Z1859,(R (R Z7793 u64 64) u94 94),Z1859,Z1859⟩,(R Z3075 u64 64),Z4720,(R Z5708 u96 96)⟩⟩,⟨⟨⟨Z936,(R Z5838 u112 112),Z936,Z936⟩,(R u43 Z2249 43),Z3654,(R (R Z5219 u79 79) u86 86)⟩,⟨⟨(R u26 Z1316 26),(R Z7200 u74 74),(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R u49 Z2588 49),(R Z4192 u79 79),(R (R (R Z5421 u86 86) u87 87) u96 96)⟩,⟨⟨Z1581,(R Z7618 u104 104),Z1581,Z1581⟩,Z2846,Z4520,(R (R Z5542 u87 87) u96 96)⟩,⟨(R Z1966 u6 6),(R u45 Z3115 45),(R (R (R Z4956 u76 76) u86 86) u96 96),(R Z5744 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),(R (R Z5777 u96 96) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,Z2055,Z3261,(R Z4998 u76 76)⟩,⟨⟨Z1044,(R Z6414 u94 94),Z1044,Z1044⟩,(R u45 Z2337 45),Z3799,(R (R (R Z5275 u79 79) u96 96) u126 126)⟩,⟨⟨Z1407,(R Z7422 u64 64),Z1407,Z1407⟩,Z2676,(R Z4254 u86 86),(R (R Z5462 u86 86) u126 126)⟩,⟨⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7684 u64 64) u88 88),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2946,(R Z4588 u96 96),(R (R Z5575 u87 87) u126 126)⟩⟩,⟨⟨⟨(R u43 Z522 43),Z5798,(R u43 Z522 43),(R u43 Z522 43)⟩,(R (R Z2203 u74 74) u110 110),Z3384,(R (R Z5024 u76 76) u112 112)⟩,⟨⟨Z1156,(R (R Z6784 u68 68) u94 94),Z1156,Z1156⟩,(R u113 Z2508 113),Z3874,(R (R (R Z5305 u79 79) u112 112) u126 126)⟩,⟨⟨Z1432,(R Z7456 u94 94),Z1432,Z1432⟩,Z2751,(R (R Z4352 u86 86) u112 112),(R (R Z5487 u86 86) u102 102)⟩,⟨⟨(R u107 Z1815 107),(R Z7777 u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u43 Z3005 43),(R (R Z4644 u102 102) u126 126),Z5679⟩⟩,⟨⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5818 u102 102) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u107 Z2234 107),Z3547,(R Z5051 u76 76)⟩,⟨⟨(R u26 Z1255 26),(R (R (R Z6850 u68 68) u94 94) u104 104),(R u26 Z1255 26),(R u26 Z1255 26)⟩,(R u49 Z2532 49),(R (R Z4082 u76 76) u96 96),(R Z5333 u87 87)⟩,⟨⟨(R u26 Z1530 26),(R Z7573 u88 88),(R u26 Z1530 26),(R u26 Z1530 26)⟩,Z2818,(R (R Z4391 u87 87) u102 102),(R Z5507 u86 86)⟩,⟨⟨Z1877,(R Z7834 u104 104),Z1877,Z1877⟩,Z3091,(R (R Z4928 u76 76) u79 79),(R (R Z5715 u96 96) u126 126)⟩⟩,⟨⟨⟨(R Z985 u87 87),(R (R Z5855 u112 112) u126 126),(R Z985 u87 87),(R Z985 u87 87)⟩,(R u107 Z2271 107),Z3680,(R (R Z5224 u79 79) u87 87)⟩,⟨⟨(R u26 Z1320 26),(R Z7223 u74 74),(R u26 Z1320 26),(R u26 Z1320 26)⟩,Z2628,(R Z4212 u79 79),(R (R (R Z5429 u86 86) u87 87) u126 126)⟩,⟨⟨Z1586,(R Z7648 u88 88),Z1586,Z1586⟩,Z2853,(R Z4534 u112 112),(R (R (R Z5546 u87 87) u96 96) u112 112)⟩,⟨Z1996,(R u109 Z3150 109),(R (R Z4962 u76 76) u86 86),(R (R Z5753 u96 96) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5759 u96 96) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,Z2018,(R Z3182 u64 64),(R (R Z4968 u76 76) u87 87)⟩,⟨⟨Z1001,(R Z6182 u74 74),Z1001,Z1001⟩,(R u45 Z2309 45),Z3756,(R (R Z5248 u79 79) u96 96)⟩,⟨⟨(R u26 Z1325 26),(R Z7246 u74 74),(R u26 Z1325 26),(R u26 Z1325 26)⟩,Z2653,(R Z4228 u79 79),(R (R Z5449 u86 86) u112 112)⟩,⟨⟨Z1591,(R (R Z7657 u88 88) u94 94),Z1591,Z1591⟩,(R Z2866 u64 64),(R Z4556 u96 96),(R Z5555 u87 87)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5783 u96 96),(R Z164 u8 8),(R Z164 u8 8)⟩,Z2066,(R (R (R Z3314 u96 96) u112 112) u126 126),(R (R Z5010 u76 76) u126 126)⟩,⟨⟨Z1099,(R Z6480 u88 88),Z1099,Z1099⟩,(R u109 (R u107 Z2419 107) 109),Z3831,(R Z5281 u79 79)⟩,⟨⟨(R u26 Z1417 26),(R (R Z7433 u64 64) u88 88),(R u26 Z1417 26),(R u26 Z1417 26)⟩,(R u113 Z2713 113),(R Z4295 u112 112),(R (R Z5467 u86 86) u96 96)⟩,⟨⟨Z1742,(R Z7731 u64 64),Z1742,Z1742⟩,(R u26 Z2964 26),Z4609,(R (R Z5582 u87 87) u126 126)⟩⟩,⟨⟨⟨Z579,Z5803,Z579,Z579⟩,(R u43 Z2214 43),Z3437,(R (R (R Z5031 u76 76) u102 102) u112 112)⟩,⟨⟨Z1203,(R (R Z6809 u68 68) u94 94),Z1203,Z1203⟩,(R u113 Z2514 113),Z3881,(R Z5316 u86 86)⟩,⟨⟨(R (R (R Z1465 u76 76) u90 90) u96 96),Z7479,(R (R (R Z1465 u76 76) u90 90) u96 96),(R (R (R Z1465 u76 76) u90 90) u96 96)⟩,(R (R (R Z2785 u86 86) u102 102) u126 126),(R Z4367 u86 86),(R (R Z5494 u86 86) u112 112)⟩,⟨⟨Z1837,(R (R Z7783 u94 94) u104 104),Z1837,Z1837⟩,(R u43 Z3018 43),(R Z4676 u112 112),(R Z5693 u112 112)⟩⟩,⟨⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5825 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u107 Z2241 107),Z3614,(R (R (R Z5208 u79 79) u86 86) u87 87)⟩,⟨⟨(R u26 Z1309 26),(R (R Z6872 u68 68) u104 104),(R u26 Z1309 26),(R u26 Z1309 26)⟩,(R u113 Z2554 113),(R (R Z4104 u76 76) u112 112),(R (R Z5377 u96 96) u112 112)⟩,⟨⟨Z1573,(R Z7598 u94 94),Z1573,Z1573⟩,(R Z2835 u87 87),(R (R Z4414 u87 87) u126 126),(R (R Z5524 u87 87) u102 102)⟩,⟨(R (R Z1889 u68 68) u104 104),Z3101,(R (R Z4937 u76 76) u86 86),Z5724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R Z5763 u96 96) u102 102) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z2044 u71 71) u104 104),(R Z3234 u64 64),(R (R (R Z4974 u76 76) u87 87) u112 112)⟩,⟨⟨Z1009,(R Z6314 u94 94),Z1009,Z1009⟩,(R u109 Z2325 109),Z3761,(R (R Z5258 u79 79) u96 96)⟩,⟨⟨Z1382,(R (R Z7263 u74 74) u94 94),Z1382,Z1382⟩,Z2661,(R Z4238 u79 79),(R Z5453 u86 86)⟩,⟨⟨(R (R (R Z1622 u79 79) u87 87) u96 96),(R (R Z7673 u88 88) u104 104),(R (R (R Z1622 u79 79) u87 87) u96 96),(R (R (R Z1622 u79 79) u87 87) u96 96)⟩,(R Z2888 u88 88),(R (R Z4572 u96 96) u112 112),(R (R Z5559 u87 87) u102 102)⟩⟩,⟨⟨⟨Z320,(R (R Z5788 u96 96) u126 126),Z320,Z320⟩,(R u109 (R u107 Z2140 107) 109),Z3325,(R (R (R Z5016 u76 76) u96 96) u112 112)⟩,⟨⟨Z1106,(R Z6588 u94 94),Z1106,Z1106⟩,(R (R Z2458 u16 16) u64 64),Z3860,(R (R Z5286 u79 79) u102 102)⟩,⟨⟨Z1423,(R Z7443 u64 64),Z1423,Z1423⟩,(R u113 Z2720 113),(R (R Z4329 u86 86) u96 96),(R (R (R Z5471 u86 86) u96 96) u126 126)⟩,⟨⟨Z1771,(R Z7757 u104 104),Z1771,Z1771⟩,(R (R Z2994 u90 90) u126 126),Z4617,(R (R Z5667 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u45 Z631 45),(R (R Z5809 u112 112) u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,(R u43 Z2224 43),Z3464,(R (R Z5040 u76 76) u126 126)⟩,⟨⟨Z1212,(R Z6814 u68 68),Z1212,Z1212⟩,(R u113 Z2518 113),Z3885,(R Z5321 u86 86)⟩,⟨⟨(R (R Z1516 u77 77) u94 94),(R (R Z7533 u94 94) u104 104),(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,Z2796,(R Z4379 u87 87),(R Z5498 u86 86)⟩,⟨⟨Z1853,(R (R Z7790 u64 64) u94 94),Z1853,Z1853⟩,(R u107 Z3044 107),(R (R Z4704 u112 112) u126 126),(R (R Z5700 u112 112) u126 126)⟩⟩,⟨⟨⟨(R (R Z931 u86 86) u90 90),(R (R (R Z5830 u102 102) u112 112) u126 126),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,(R u43 Z2246 43),Z3619,(R (R (R Z5214 u79 79) u86 86) u102 102)⟩,⟨⟨(R u26 Z1313 26),(R Z7191 u74 74),(R u26 Z1313 26),(R u26 Z1313 26)⟩,(R u113 Z2558 113),(R (R Z4116 u76 76) u126 126),(R Z5411 u112 112)⟩,⟨⟨Z1578,(R (R Z7604 u64 64) u94 94),Z1578,Z1578⟩,Z2841,(R Z4484 u102 102),(R (R Z5534 u87 87) u102 102)⟩,⟨Z1955,Z3105,(R (R (R Z4952 u76 76) u86 86) u87 87),(R Z5733 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z5772 u96 96) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,Z2051,Z3255,(R Z4993 u76 76)⟩,⟨⟨Z1030,(R Z6404 u88 88),Z1030,Z1030⟩,(R u45 Z2332 45),Z3767,(R (R Z5268 u79 79) u96 96)⟩,⟨⟨Z1391,(R Z7417 u104 104),Z1391,Z1391⟩,Z2672,(R (R Z4246 u79 79) u126 126),(R (R Z5459 u86 86) u112 112)⟩,⟨⟨(R (R Z1650 u16 16) u64 64),(R Z7678 u88 88),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R (R Z2892 u88 88) u104 104),(R (R Z4582 u96 96) u126 126),(R (R Z5565 u87 87) u102 102)⟩⟩,⟨⟨⟨Z463,(R Z5793 u102 102),Z463,Z463⟩,Z2177,Z3353,(R (R Z5021 u76 76) u102 102)⟩,⟨⟨Z1151,(R (R (R Z6758 u68 68) u74 74) u104 104),Z1151,Z1151⟩,(R u49 Z2505 49),Z3866,(R (R Z5301 u79 79) u126 126)⟩,⟨⟨(R u26 Z1427 26),(R Z7452 u64 64),(R u26 Z1427 26),(R u26 Z1427 26)⟩,Z2748,(R Z4346 u86 86),(R (R (R Z5483 u86 86) u102 102) u112 112)⟩,⟨⟨(R (R Z1782 u66 66) u102 102),(R Z7774 u94 94),(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,(R (R Z2998 u90 90) u126 126),(R (R Z4632 u102 102) u112 112),(R Z5675 u112 112)⟩⟩,⟨⟨⟨(R Z747 u16 16),Z5815,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u107 Z2229 107),Z3498,(R (R Z5048 u76 76) u112 112)⟩,⟨⟨(R Z1224 u8 8),(R (R Z6824 u68 68) u88 88),(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u49 Z2525 49),(R (R Z4054 u76 76) u79 79),(R (R Z5325 u86 86) u126 126)⟩,⟨⟨(R u26 Z1524 26),(R Z7568 u88 88),(R u26 Z1524 26),(R u26 Z1524 26)⟩,Z2807,(R Z4387 u87 87),(R (R Z5502 u86 86) u112 112)⟩,⟨⟨Z1861,(R (R Z7795 u64 64) u94 94),Z1861,Z1861⟩,(R Z3077 u64 64),(R Z4730 u126 126),(R (R Z5709 u96 96) u102 102)⟩⟩,⟨⟨⟨Z941,(R Z5841 u126 126),Z941,Z941⟩,(R u43 Z2251 43),Z3656,(R (R (R Z5220 u79 79) u86 86) u126 126)⟩,⟨⟨(R u26 Z1317 26),(R (R Z7201 u64 64) u74 74),(R u26 Z1317 26),(R u26 Z1317 26)⟩,(R u113 Z2602 113),(R (R Z4200 u79 79) u87 87),(R (R Z5424 u86 86) u87 87)⟩,⟨⟨Z1582,(R Z7619 u104 104),Z1582,Z1582⟩,Z2847,(R Z4522 u102 102),(R (R (R Z5543 u87 87) u96 96) u102 102)⟩,⟨(R Z1967 u6 6),(R u109 Z3143 109),(R (R (R Z4958 u76 76) u86 86) u102 102),(R (R Z5745 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R Z139 u68 68) u71 71),(R (R Z5779 u96 96) u112 112),(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,Z2057,Z3262,(R Z5003 u76 76)⟩,⟨⟨(R (R (R Z1091 u69 69) u86 86) u87 87),(R Z6416 u94 94),(R (R (R Z1091 u69 69) u86 86) u87 87),(R (R (R Z1091 u69 69) u86 86) u87 87)⟩,(R u45 (R u43 Z2383 43) 45),Z3800,(R (R Z5277 u79 79) u102 102)⟩,⟨⟨Z1408,(R (R Z7425 u88 88) u94 94),Z1408,Z1408⟩,Z2677,(R Z4256 u86 86),(R Z5463 u86 86)⟩,⟨⟨(R u113 (R u65 Z1714 65) 113),(R Z7688 u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u26 Z2953 26),(R Z4592 u102 102),(R (R Z5577 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u43 Z531 43),Z5799,(R u43 Z531 43),(R u43 Z531 43)⟩,(R (R Z2204 u74 74) u110 110),Z3432,(R Z5026 u76 76)⟩,⟨⟨Z1158,(R (R Z6787 u68 68) u104 104),Z1158,Z1158⟩,(R u113 Z2509 113),Z3875,(R (R Z5306 u79 79) u112 112)⟩,⟨⟨Z1433,(R Z7457 u94 94),Z1433,Z1433⟩,Z2754,(R (R Z4361 u86 86) u126 126),(R (R Z5489 u86 86) u112 112)⟩,⟨⟨(R u107 Z1818 107),(R Z7778 u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u43 Z3007 43),(R Z4648 u102 102),(R (R Z5682 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5819 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u107 Z2235 107),Z3572,(R (R Z5052 u76 76) u126 126)⟩,⟨⟨Z1292,(R (R Z6851 u68 68) u94 94),Z1292,Z1292⟩,(R u113 Z2549 113),(R (R Z4084 u76 76) u96 96),(R Z5336 u87 87)⟩,⟨⟨(R u26 Z1532 26),(R Z7574 u88 88),(R u26 Z1532 26),(R u26 Z1532 26)⟩,Z2819,(R (R Z4392 u87 87) u102 102),(R (R Z5508 u86 86) u126 126)⟩,⟨⟨(R Z1884 u104 104),(R Z7837 u104 104),(R Z1884 u104 104),(R Z1884 u104 104)⟩,Z3093,(R (R (R Z4929 u76 76) u79 79) u102 102),(R Z5720 u112 112)⟩⟩,⟨⟨⟨Z989,(R Z5858 u126 126),Z989,Z989⟩,(R u107 Z2276 107),Z3684,(R (R (R Z5225 u79 79) u87 87) u96 96)⟩,⟨⟨(R u26 Z1321 26),(R (R (R Z7229 u74 74) u88 88) u94 94),(R u26 Z1321 26),(R u26 Z1321 26)⟩,Z2645,(R (R Z4214 u79 79) u96 96),(R Z5443 u86 86)⟩,⟨⟨Z1587,(R (R Z7653 u88 88) u94 94),Z1587,Z1587⟩,Z2856,(R Z4536 u112 112),(R (R Z5547 u87 87) u96 96)⟩,⟨Z2006,(R u109 Z3151 109),(R (R Z4963 u76 76) u86 86),(R Z5754 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14730 ok14730)
