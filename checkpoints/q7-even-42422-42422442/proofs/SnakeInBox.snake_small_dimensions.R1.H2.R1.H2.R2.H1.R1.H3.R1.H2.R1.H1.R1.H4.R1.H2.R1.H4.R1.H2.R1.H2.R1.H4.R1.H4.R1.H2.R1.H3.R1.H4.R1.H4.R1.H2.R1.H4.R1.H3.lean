import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1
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
private def s14731 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1004407182454145074) (lf 57349) (lf 57349)) (lf 69823350956091) (lf 141303419314353) (lf 7379409281792660979736)) (node (node (lf 1253401) (lf 7010564482205951082538) (lf 1253401) (lf 1253401)) (lf 129756332376260) (lf 70927023743073) (lf 8265096191712208519192)) (node (lf 828759099600830600) (lf 15101272277) (lf 3547567) (lf 8456241196)) (node (lf 7583703085) (lf 7047274535) (lf 3539327) (lf 113258154016832))) (node (node (node (lf 10134560903) (lf 1153055659991761012) (lf 10134560903) (lf 10134560903)) (lf 12819284126) (lf 16443662549) (lf 1080947480969183256)) (node (node (lf 122056462221454) (lf 9445795919713545322558) (lf 122056462221454) (lf 122056462221454)) (lf 7583965263) (lf 17248944352) (lf 86865713922078)) (node (lf 26941055131685) (lf 104576584825608356753915930) (lf 3490133) (lf 95665967857710)) (node (lf 2007225) (lf 9150666052579048063176) (lf 107212987432990) (lf 8265096221399022469198))) (node (node (node (lf 5301854223) (lf 9445525674049088651272) (lf 5301854223) (lf 5301854223)) (lf 11953940559313576148996) (lf 113643749955258445950812216) (lf 8855256894083166552088)) (node (lf 352291) (lf 1744981) (lf 3178789) (lf 927828389891932190)) (node (lf 61026049810447) (lf 140752589668560) (lf 3178857) (lf 8265069186607118663734)) (node (lf 100617327796375) (lf 1957999) (lf 123158389325882) (lf 131949852065904))) (node (node (node (lf 115460667523219) (lf 9445831922122285285390) (lf 115460667523219) (lf 115460667523219)) (lf 128106595147973) (lf 14020088513050675347548) (lf 1080947480969347096)) (node (lf 88859811120685952352403462) (lf 2023647) (lf 3178801) (lf 1008901980485435436)) (node (lf 105015105904783) (lf 1597603) (lf 3506553) (lf 1117015860944044090)) (node (lf 16711622839) (lf 1974385) (lf 1117002671837872200) (lf 1004403882979688484)))) (node (node (node (node (lf 155655) (lf 1099000916973879352) (lf 155655) (lf 155655)) (lf 69823350956063) (lf 8892402629997261095088) (lf 8855148807692109463576)) (node (node (lf 31337759285257) (lf 9445588743135569625130) (lf 31337759285257) (lf 31337759285257)) (lf 100949364644900102929465358) (lf 70926889590881) (lf 954846692342661144)) (node (lf 1044936280432214152) (lf 15101272265) (lf 3375433) (lf 1117015860944044076)) (node (lf 16107577518) (lf 1908841) (lf 900827138058944536) (lf 116556554731584))) (node (node (node (lf 4899020807) (lf 936823494652624904) (lf 4899020807) (lf 4899020807)) (lf 70922862583865) (lf 1117027414004498644) (lf 783709902341521432)) (node (lf 253977) (lf 7584096337) (lf 3219847) (lf 783713200876404766)) (node (lf 1351139265060642858) (lf 8389369941) (lf 3490135) (lf 1008901982364893230)) (node (lf 34638441930803) (lf 7449960491) (lf 1080971123556745246) (lf 9150593983432754987092))) (node (node (node (lf 113811198828687) (lf 8707691939896383438856) (lf 113811198828687) (lf 113811198828687)) (lf 1026937276696404162) (lf 9445854497302812229816) (lf 83567179153432)) (node (lf 1400995) (lf 102762974726248130400632852) (lf 3309861) (lf 1116979577060065310)) (node (lf 97318524510375) (lf 876647) (lf 3375473) (lf 1008906380411404342)) (node (lf 9076626847213796245654) (lf 69826438291535) (lf 116561319460928) (lf 122605076119566))) (node (node (node (lf 10182981044251920580612) (lf 1153018270220419092) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 8560262138234951729288) (lf 115457138711704186634616894) (lf 7822320290746845429784)) (node (lf 12416508069) (lf 9076798002143725928598) (lf 3227955) (lf 100059853537324)) (node (lf 131404458746023) (lf 7315693605) (lf 3391869) (lf 927851479636181056)) (node (lf 2039993) (lf 62129722695729) (lf 1117015863829921888) (lf 1004403883113906214)))) (node (node (node (node (lf 1335431) (lf 1062972120357503038) (lf 1335431) (lf 1335431)) (lf 69823216705583) (lf 16846332147) (lf 783709901133545496)) (node (node (lf 118759605084310) (lf 9445588746434104508464) (lf 118759605084310) (lf 118759605084310)) (lf 8781650092566125297806) (lf 70926889394241) (lf 1008889887871205400)) (node (lf 58827831877675) (lf 14564270233) (lf 3359055) (lf 95661807058990)) (node (lf 11289920813158002606098) (lf 13282196226605860044872) (lf 1080971123154092056) (lf 123153624596544))) (node (node (node (lf 13490135177) (lf 6494019600652427411464) (lf 13490135177) (lf 13490135177)) (lf 8657575985) (lf 16712130791) (lf 8855220865286147522584)) (node (lf 794655) (lf 15101206729) (lf 3514795) (lf 8855256897381701435422)) (node (lf 26941189349391) (lf 778271) (lf 3375457) (lf 100064014319670)) (node (lf 34638441930791) (lf 15906726059) (lf 13086752812) (lf 9150666047623862812768))) (node (node (node (lf 113261375897743) (lf 8560226073697495678984) (lf 113261375897743) (lf 113261375897743)) (lf 6912860231) (lf 8523849851) (lf 1080947480969297944)) (node (lf 10773348923200854310916) (lf 974919) (lf 3260711) (lf 8855392005370522796062)) (node (lf 105015240155303) (lf 1876163) (lf 3506545) (lf 113254932676666)) (node (lf 66524279136281) (lf 132507192090799) (lf 123158389325888) (lf 1153044109683851278))) (node (node (node (lf 10268893331) (lf 7010555471708161441828) (lf 10268893331) (lf 10268893331)) (lf 1695947) (lf 2105473) (lf 900803496679899160)) (node (lf 11879637129) (lf 8120901717) (lf 3178809) (lf 123151745237036)) (node (lf 1450033) (lf 15906709733) (lf 3506557) (lf 1117002666804314176)) (node (lf 11584834533905444192282) (lf 132507192107241) (lf 123156242088032) (lf 1153044111294464038)))) (node (node (node (node (lf 4630683653) (lf 1099000917779185732) (lf 4630683653) (lf 4630683653)) (lf 69823216607263) (lf 68727597867093) (lf 900803493190008856)) (node (node (lf 3959644171) (lf 9445831940813982957616) (lf 3959644171) (lf 3959644171)) (lf 62127843434569) (lf 70926084087873) (lf 1116976278794076184)) (node (lf 11678343330) (lf 680011) (lf 3490127) (lf 1008901980485582894)) (node (lf 1515699) (lf 136905372803273) (lf 1116999920173121560) (lf 131949851967552))) (node (node (node (lf 9814001136677396004875) (lf 9445498652451324379144) (lf 9814001136677396004875) (lf 9814001136677396004875)) (lf 1614019) (lf 70926621122617) (lf 819738699360550936)) (node (lf 6510092313) (lf 696403) (lf 3408159) (lf 1008893184392511518)) (node (lf 61027123601455) (lf 106390194929471084095537232) (lf 3162467) (lf 1080963973643763766)) (node (lf 93696104730989123407855638) (lf 1941613) (lf 107214598045750) (lf 1117015861346893920))) (node (node (node (lf 663567) (lf 9445669789237164769288) (lf 663567) (lf 663567)) (lf 57729796874309) (lf 114852675792889672658419804) (lf 900803493190172696)) (node (lf 10846928735012479320070) (lf 1777863) (lf 3260715) (lf 1008893186406088734)) (node (lf 131404458762415) (lf 1990891) (lf 3375481) (lf 136347495432250)) (node (lf 1405189058262908952) (lf 1080995317913796782) (lf 10939760704) (lf 122608297689108))) (node (node (node (lf 10671546515) (lf 8707664934791293583398) (lf 10671546515) (lf 10671546515)) (lf 15906513093) (lf 70927023841345) (lf 8855364980474223640600)) (node (lf 12416491657) (lf 6510288921) (lf 3162431) (lf 123151745286188)) (node (lf 4362477615) (lf 15906676933) (lf 3408255) (lf 1008919572671742016)) (node (lf 1564735) (lf 141303419363505) (lf 711652306961285144) (lf 1071979318672736304))))) (node (node (node (node (node (lf 90117) (lf 1153044112099770418) (lf 90117) (lf 90117)) (lf 35738356211743) (lf 141303419117745) (lf 7600770210677578252312)) (node (node (lf 31337759301653) (lf 7010591503803715354666) (lf 31337759301653) (lf 31337759301653)) (lf 61028197556239) (lf 70927023743041) (lf 8855392002071987912728)) (node (lf 1044936280432230564) (lf 14564368585) (lf 3178821) (lf 1080973869248479276)) (node (lf 7583834161) (lf 7449927719) (lf 878288798956634136) (lf 1008922871206674496))) (node (node (node (lf 11208302727) (lf 7674485120582419595272) (lf 11208302727) (lf 11208302727)) (lf 12819218590) (lf 16712114405) (lf 1116976278525018136)) (node (node (lf 122058542669974) (lf 9445804950002544263272) (lf 122058542669974) (lf 122058542669974)) (lf 62128917192777) (lf 141303889133792) (lf 900806791724892190)) (node (lf 59926672416811) (lf 137453853360330) (lf 3359063) (lf 8265096203806836424750)) (node (lf 2007205) (lf 1925227) (lf 900827138461597726) (lf 9150593980134220103758))) (node (node (node (lf 5301985295) (lf 7674647250169005228040) (lf 5301985295) (lf 5301985295)) (lf 11953940565910645915652) (lf 113643749955258445145505848) (lf 9150404799263056248856)) (node (lf 417827) (lf 64327135043605) (lf 3195173) (lf 954849988058808350)) (node (lf 61027123585063) (lf 1153045214564909264) (lf 3211625) (lf 8265096208204882935862)) (node (lf 135801968418983) (lf 69826572574799) (lf 136352529055802) (lf 136347898577016))) (node (node (node (lf 46730922074131) (lf 828755793682972692) (lf 46730922074131) (lf 46730922074131)) (lf 128106595147913) (lf 14020102025498824900700) (lf 1116976278525181976)) (node (lf 12282355879) (lf 1826967) (lf 3211569) (lf 1080959575597105196)) (node (lf 131404458746027) (lf 8929278100447367282850) (lf 3187075) (lf 123153624596538)) (node (lf 16711622839) (lf 62129856946225) (lf 1008919579315667022) (lf 1004407181514620964)))) (node (node (node (node (lf 548875) (lf 1153044112502423608) (lf 548875) (lf 548875)) (lf 34638576148527) (lf 9445818464107209818288) (lf 9150296712871999160344)) (node (node (lf 3825410057) (lf 8707664940288851722288) (lf 3825410057) (lf 3825410057)) (lf 100949364644900102929432590) (lf 70926889590849) (lf 8855446045267516456984)) (node (lf 1400875) (lf 16711950553) (lf 3424585) (lf 123153624596524)) (node (lf 1466419) (lf 66528037642313) (lf 927848735823216664) (lf 116556688949312))) (node (node (node (lf 4899020805) (lf 1062924286098046984) (lf 4899020805) (lf 4899020805)) (lf 8657575999) (lf 8523817079) (lf 7600842268271616311320)) (node (lf 4362330137) (lf 14027448521) (lf 3252619) (lf 819741997492781086)) (node (lf 1433647) (lf 794719) (lf 3391835) (lf 1008901982499110958)) (node (lf 31339772796967) (lf 16040960235) (lf 1116999920575774750) (lf 1008922873085821012))) (node (node (node (lf 95668115988614) (lf 7674701293364533772296) (lf 95668115988614) (lf 95668115988614)) (lf 1630279) (lf 9187586568371679461560) (lf 927825091356999704)) (node (lf 1466531) (lf 118761551708356) (lf 3162407) (lf 86869740617758)) (node (lf 105015240155307) (lf 942183) (lf 3441009) (lf 1008906380545622070)) (node (lf 1515577) (lf 69826438094895) (lf 123151745286179) (lf 1004399483456716814))) (node (node (node (lf 1237015) (lf 855785088431357972) (lf 1237015) (lf 1237015)) (lf 1663051) (lf 115457138711704186097745982) (lf 8265042148516679974936)) (node (lf 11208532105) (lf 1777753) (lf 3277107) (lf 1008906378532012076)) (node (lf 131403384938639) (lf 7852564549) (lf 3416479) (lf 954873077803057216)) (node (lf 16711622809) (lf 111225898279995991998988336) (lf 1117015865977405536) (lf 1044957720237375526)))) (node (node (node (node (lf 1597575) (lf 1071979319612260414) (lf 1597575) (lf 1597575)) (lf 69823216705567) (lf 16846315699) (lf 819738698689380376)) (node (node (lf 972878684850667656) (lf 9445615768031868780592) (lf 972878684850667656) (lf 972878684850667656)) (lf 8781650092566125265038) (lf 70926621089889) (lf 9150666008041444212760)) (node (lf 90068884532267570048622626) (lf 16711884953) (lf 3408207) (lf 1008901980485533742)) (node (lf 11289920815357025861650) (lf 13282196226605860028488) (lf 1116976278524944408) (lf 123153758814272))) (node (node (node (lf 109961364447366) (lf 6789167505832317108232) (lf 109961364447366) (lf 109961364447366)) (lf 11806492703664705568816) (lf 16712130743) (lf 9150368770466037219352)) (node (lf 6510092319) (lf 16174948553) (lf 3457291) (lf 819742002056183838)) (node (lf 61026184060971) (lf 1843423) (lf 3408225) (lf 900819985864589366)) (node (lf 31339772698647) (lf 16040943787) (lf 123158389325868) (lf 1080987064193646688))) (node (node (node (lf 122889) (lf 8707800026287440527368) (lf 122889) (lf 122889)) (lf 5302181895) (lf 8389615675) (lf 1116976278525132824)) (node (lf 1315106069256880132) (lf 974871) (lf 3162411) (lf 8855446048566051340318)) (node (lf 97318524477583) (lf 1925351) (lf 3178869) (lf 116553870213178)) (node (lf 66524816023577) (lf 132507192058031) (lf 131952334995520) (lf 122606955347988))) (node (node (node (lf 10671562903) (lf 8707718976887310499876) (lf 10671562903) (lf 10671562903)) (lf 15772278987) (lf 70927023841401) (lf 900803496814116888)) (node (lf 15637815463) (lf 5973385241) (lf 3211577) (lf 109955995140140)) (node (lf 35737416622125) (lf 16443580645) (lf 3539325) (lf 109959484866624)) (node (lf 11585104751532957909034) (lf 141303419363565) (lf 123158389571680) (lf 1004407181917274154)))) (node (node (node (node (lf 4630814725) (lf 1099008066416705644) (lf 4630814725) (lf 4630814725)) (lf 96111964126363120197550110) (lf 68727329300565) (lf 927825091356885016)) (node (node (lf 1302559) (lf 8707718984583891894322) (lf 1302559) (lf 1302559)) (lf 5436465225) (lf 141303956250849) (lf 1116976278928293912)) (node (lf 128654538793122) (lf 1007691) (lf 3391829) (lf 1080959575597252654)) (node (lf 1466533) (lf 16712081641) (lf 89620399243288) (lf 136347764326464))) (node (node (node (lf 1171471) (lf 6789194527430081380360) (lf 1171471) (lf 1171471)) (lf 1630403) (lf 66528306077753) (lf 7600878297068635340824)) (node (lf 794689) (lf 1745107) (lf 3440927) (lf 1080950779504181278)) (node (lf 34637770743847) (lf 141302345441489) (lf 3195235) (lf 1116992771199598646)) (node (lf 93696104730989123407757334) (lf 68726792478765) (lf 927848737836482614) (lf 123153759043680))) (node (node (node (lf 663561) (lf 8707691943194918322190) (lf 663561) (lf 663561)) (lf 57729259970569) (lf 14020102025499227619436) (lf 927825091357048856)) (node (lf 10847144912193109418018) (lf 2023641) (lf 3391789) (lf 9150666011339979096094)) (node (lf 131403519221903) (lf 1925315) (lf 3408249) (lf 8322023482)) (node (lf 1405189058732695576) (lf 8855513644349823500462) (lf 13087244352) (lf 129757338238996))) (node (node (node (lf 12282159251) (lf 7010555475006696325162) (lf 12282159251) (lf 12282159251)) (lf 1712325) (lf 70927023808625) (lf 9150512885654113337368)) (node (lf 15637880997) (lf 8120901705) (lf 3375425) (lf 131948912050220)) (node (lf 62126769446959) (lf 15369543845) (lf 3441023) (lf 1080977167783411776)) (node (lf 35738356244535) (lf 141303419347177) (lf 6420178589958019465240) (lf 1099000916437008432))))) (node (node (node (node (node (lf 155653) (lf 1004407182856798264) (lf 155653) (lf 155653)) (lf 69823350956087) (lf 9445818464107210014928) (lf 7822131139562495524888)) (node (node (lf 1677893641) (lf 8560145027595900534826) (lf 1677893641) (lf 1677893641)) (lf 100949364644900102929465414) (lf 70927023611969) (lf 9150539907251877609496)) (node (lf 1044936279761125512) (lf 16711885013) (lf 3260741) (lf 1008922871206674476)) (node (lf 11216124835161333678124) (lf 15638257831) (lf 89620398735384) (lf 1080980466318344256))) (node (node (node (lf 11208351879) (lf 8781289765007005958152) (lf 11208351879) (lf 11208351879)) (lf 35738356228145) (lf 16712114389) (lf 83571205570584)) (node (lf 122058542669966) (lf 6510223433) (lf 141303889133792) (lf 1008893184392396830)) (node (lf 59926403964965) (lf 6510321749) (lf 3408215) (lf 8855446057362144362542)) (node (lf 134152768077988) (lf 7315742795) (lf 927848736225869854) (lf 1008919574550937678))) (node (node (node (lf 96217938911367) (lf 7010591485112017682440) (lf 96217938911367) (lf 96217938911367)) (lf 14295834821) (lf 141303956283625) (lf 819738703387082776)) (node (lf 1351843) (lf 102762974726248130400632900) (lf 3227941) (lf 1008893184392560670)) (node (lf 91276186993368266130636814) (lf 843877) (lf 3244399) (lf 8855446061760190873654)) (node (lf 7010591510958326464662) (lf 69826572574767) (lf 109964249595968) (lf 950373879711924232))) (node (node (node (lf 46730922074117) (lf 855777391849848852) (lf 46730922074117) (lf 46730922074117)) (lf 128107668906181) (lf 70927023726655) (lf 83571205734424)) (node (lf 8486322024707295297670) (lf 1630359) (lf 3162419) (lf 1116988373152940076)) (node (lf 131403384971407) (lf 7852597349) (lf 3219847) (lf 123153758814266)) (node (lf 136901614297241) (lf 62129856913457) (lf 1008922875703066708) (lf 1153044111160246308)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1004417078864248894) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 34638576148511) (lf 9445818464106941382832) (lf 711652312329994264)) (node (node (lf 101165338640520) (lf 8707691961886615994416) (lf 101165338640520) (lf 101165338640520)) (lf 8781650092566125297862) (lf 70926889525345) (lf 9150593950447406153752)) (node (lf 32438747504683) (lf 15101272217) (lf 3457353) (lf 123153758814252)) (node (lf 63225878470707) (lf 13282196226605860044900) (lf 1008895936929988632) (lf 1080987063388209216))) (node (node (node (lf 4899151881) (lf 7674584199774221926408) (lf 4899151881) (lf 4899151881)) (lf 4362543153) (lf 8121147447) (lf 7822203197156533583896)) (node (lf 6509813785) (lf 15101206735) (lf 3285391) (lf 819741997895434270)) (node (lf 26941189349415) (lf 778319) (lf 3440987) (lf 100059853570102)) (node (lf 31339772796951) (lf 16846266603) (lf 107212987940894) (lf 1008922873220038740))) (node (node (node (lf 113260302033030) (lf 7674728314962298044424) (lf 113260302033030) (lf 113260302033030)) (lf 5302198343) (lf 9445854497302006923448) (lf 954846689523875864)) (node (lf 1315075282931302404) (lf 134154915848402) (lf 3211559) (lf 86869874835486)) (node (lf 97318524510351) (lf 106994141370981130044981282) (lf 3457393) (lf 9150666024534118629430)) (node (lf 35737953558553) (lf 110621361578709332567834670) (lf 123156241842240) (lf 1004407180038225934))) (node (node (node (lf 3691192343) (lf 1062950674377408532) (lf 3691192343) (lf 3691192343)) (lf 5302214667) (lf 115457138711701987074490430) (lf 8855337958876459368472)) (node (lf 15637733541) (lf 6510288981) (lf 3359031) (lf 1080963973643681836)) (node (lf 131404458745999) (lf 7852564517) (lf 3441021) (lf 1008916274136809536)) (node (lf 16711622809) (lf 111225898279995991730552880) (lf 123156242071648) (lf 1062972118746890278)))) (node (node (node (node (lf 106663500726406) (lf 1099000917376532542) (lf 106663500726406) (lf 106663500726406)) (lf 69823216672815) (lf 2007157) (lf 83566776385560)) (node (node (lf 118759605084296) (lf 8781587024572645507120) (lf 118759605084296) (lf 118759605084296)) (lf 1712209) (lf 70926621089857) (lf 1080947481775046680)) (node (lf 90068884478223274941366282) (lf 1007709) (lf 3440975) (lf 927837185984954414)) (node (lf 12282388627) (lf 136905372803303) (lf 1116982327987077144) (lf 1117024657037197376))) (node (node (node (lf 2885804043) (lf 7010528434717234380808) (lf 2885804043) (lf 2885804043)) (lf 565315) (lf 1117028513516142774) (lf 783709906368053272)) (node (lf 532505) (lf 16175079633) (lf 3195157) (lf 86865714036766)) (node (lf 34637904994343) (lf 1827023) (lf 3490145) (lf 927841584031465526)) (node (lf 65424767508519) (lf 16846250155) (lf 107214061174830) (lf 1080987064327864416))) (node (node (node (lf 3288457225) (lf 8781587002582412951560) (lf 3288457225) (lf 3288457225)) (lf 13893181639) (lf 8523833403) (lf 83571205685272)) (node (lf 10773348923200854310916) (lf 103367511432038938879508502) (lf 3195179) (lf 9150593953745941037086)) (node (lf 131403519221927) (lf 1990887) (lf 3277173) (lf 123151745286202)) (node (lf 1405158271937331224) (lf 132507191861423) (lf 131954482479168) (lf 122607358050324))) (node (node (node (lf 10268893319) (lf 7010528451209908797478) (lf 10268893319) (lf 10268893319)) (lf 1712331) (lf 70927023841393) (lf 7822347312344609701912)) (node (lf 12416589989) (lf 6510288969) (lf 3277113) (lf 113254932676652)) (node (lf 3288719405) (lf 15638241477) (lf 3359103) (lf 109959619084352)) (node (lf 11585104751532957909018) (lf 132507192107185) (lf 136352529105016) (lf 1153044111562899498)))) (node (node (node (node (lf 2617368583) (lf 1153051261945249900) (lf 2617368583) (lf 2617368583)) (lf 105015642808479) (lf 13724918087124272316500) (lf 954846689523761176)) (node (node (lf 86441664369572064459407374) (lf 8707718987882426777656) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 62128917192783) (lf 17249009904) (lf 83571340443672)) (node (lf 15704875170) (lf 614427) (lf 3424597) (lf 1116988373153087534)) (node (lf 2007219) (lf 16175145161) (lf 107212585287704) (lf 136347898544192))) (node (node (node (lf 5301723147) (lf 7674638242969750470664) (lf 5301723147) (lf 5301723147)) (lf 1663171) (lf 70926621024313) (lf 7822239225953552613400)) (node (lf 303139) (lf 1728707) (lf 3473695) (lf 86869874786334)) (node (lf 25841409253391) (lf 123709958062288) (lf 3228003) (lf 100063880151094)) (node (lf 105015777091751) (lf 68727060930605) (lf 1008913531129298998) (lf 1117024657305698416))) (node (node (node (lf 1204243) (lf 8781587005880947834894) (lf 1204243) (lf 1204243)) (lf 99135754527527676485877828) (lf 14020102025499227619420) (lf 954846689523925016)) (node (lf 10847144907794593103878) (lf 1777815) (lf 3408175) (lf 1080950780444147742)) (node (lf 105015105904807) (lf 1925283) (lf 3424633) (lf 8456241210)) (node (lf 1515703) (lf 1080995317913600174) (lf 13087260736) (lf 140752454680596))) (node (node (node (lf 10671546503) (lf 7674638261661448142890) (lf 10671546503) (lf 10671546503)) (lf 1941713) (lf 70927023808609) (lf 927825094444171288)) (node (lf 15637717129) (lf 5973286937) (lf 3440961) (lf 136347495432236)) (node (lf 4362477613) (lf 7449944167) (lf 3473791) (lf 1117005965339246656)) (node (lf 35738356244527) (lf 132507057856689) (lf 711652307900809240) (lf 1153037514895786032))))) (node (node (node (node (node (lf 90119) (lf 1062972119954849848) (lf 90119) (lf 90119)) (lf 69823350956079) (lf 9445818464107210014896) (lf 8264852997332330070040)) (node (node (lf 3825410069) (lf 8707718980185845383210) (lf 3825410069) (lf 3825410069)) (lf 100948774286038799349235726) (lf 70926889590897) (lf 954846692208443416)) (node (lf 1044936280432230536) (lf 14564368537) (lf 3293509) (lf 1080987063388209196)) (node (lf 16174686383) (lf 16040911015) (lf 107212584779800) (lf 1117009263874179136))) (node (node (node (lf 13356032135) (lf 765686706262409224) (lf 13356032135) (lf 13356032135)) (lf 4362592313) (lf 16443547861) (lf 83571339788312)) (node (lf 999903581552427150) (lf 7583965257) (lf 3187075) (lf 86869740453918)) (node (lf 59926672416805) (lf 8389402717) (lf 3424599) (lf 9150593962542034059310)) (node (lf 1499191) (lf 7315742763) (lf 1008913529518686238) (lf 8855446078252865290324))) (node (node (node (lf 113810124955783) (lf 7674674271766769500168) (lf 113810124955783) (lf 113810124955783)) (lf 15369674949) (lf 9445854497302812360888) (lf 819738703521300504)) (node (lf 1368227) (lf 102762089264516544363790356) (lf 3260709) (lf 1080950779504230430)) (node (lf 91277957943850287122169870) (lf 876645) (lf 3285391) (lf 9150593966940080570422)) (node (lf 9076653869361651925158) (lf 62129856700463) (lf 113262784528448) (lf 1004417075240370184))) (node (node (node (lf 1243006692703223812) (lf 828759092217905172) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 8560262142083443769540) (lf 115457138711704186634747998) (lf 83571339952152)) (node (lf 11879637157) (lf 2023575) (lf 3195187) (lf 95665967710252)) (node (lf 105015105872015) (lf 7047258149) (lf 3375485) (lf 131949851967546)) (node (lf 1515673) (lf 70926084202545) (lf 1080987068958376032) (lf 1004399485067329574)))) (node (node (node (node (lf 1204359) (lf 1044957721847988286) (lf 1204359) (lf 1204359)) (lf 69823216705591) (lf 7852679219) (lf 711652312464211992)) (node (node (lf 118757524684936) (lf 8707718983484380266544) (lf 118757524684936) (lf 118757524684936)) (lf 8191291231262545068174) (lf 70926889525313) (lf 1008889887736987672)) (node (lf 32438613270539) (lf 16711885001) (lf 3244363) (lf 8264961095818015064110)) (node (lf 11289920815357227327522) (lf 13282196222757368004680) (lf 1008913529116033048) (lf 1117015860944044096))) (node (node (node (lf 10268778631) (lf 7674593206973476683784) (lf 10268778631) (lf 10268778631)) (lf 8657575993) (lf 8523800631) (lf 8264925054926368129048)) (node (lf 532511) (lf 16174948559) (lf 3293443) (lf 8264961087021922041886)) (node (lf 34637904994347) (lf 1040479) (lf 3318163) (lf 1008906378532044854)) (node (lf 65424767508531) (lf 15906726091) (lf 10939269164) (lf 116556689277012))) (node (node (node (lf 113261375774854) (lf 9002893888271801679880) (lf 113261375774854) (lf 113261375774854)) (lf 6912811079) (lf 9445854496202495295672) (lf 1008889885857628184)) (node (lf 1315106069726666786) (lf 134154714497220) (lf 3227943) (lf 8265096195010743402526)) (node (lf 131403519221931) (lf 1925349) (lf 3482023) (lf 109955995140154)) (node (lf 66524816023607) (lf 132507192090831) (lf 123151745310784) (lf 1071979316391034894))) (node (node (node (lf 3691241495) (lf 7010528450110397169700) (lf 3691241495) (lf 3691241495)) (lf 12175328513094792527882) (lf 115457101795695841518534718) (lf 9150485864056349065240)) (node (lf 12416589991) (lf 5973385289) (lf 3424567) (lf 4295442476)) (node (lf 8781505959783715651750) (lf 6778560549) (lf 3473789) (lf 1080973869248479296)) (node (lf 34638576115755) (lf 111225898279994892218925104) (lf 123158389555296) (lf 1099000915765919782)))) (node (node (node (node (lf 2483200005) (lf 1153044112905076798) (lf 2483200005) (lf 2483200005)) (lf 69823216672799) (lf 68727329415253) (lf 83567179038744)) (node (node (lf 3959676955) (lf 9445777897618454413360) (lf 3959676955) (lf 3959676955)) (lf 53331750412361) (lf 70926620958785) (lf 1080947481909264408)) (node (lf 90068884532267569981440010) (lf 761883) (lf 3457359) (lf 954858784151830574)) (node (lf 1089971177395601554) (lf 16712016101) (lf 1116976278525206552) (lf 131949717749824))) (node (node (node (lf 5033517067) (lf 7674611221371986198536) (lf 5033517067) (lf 5033517067)) (lf 614467) (lf 2039929) (lf 783709906502271000)) (node (lf 794649) (lf 132506252353737) (lf 3277077) (lf 954849988058759198)) (node (lf 61026184060967) (lf 1826975) (lf 3514795) (lf 1008906378532094006)) (node (lf 34638307680295) (lf 15772246187) (lf 1008913530592428078) (lf 1117015861212676192))) (node (node (node (lf 401423) (lf 9002947931467330224136) (lf 401423) (lf 401423)) (lf 1646665) (lf 16846307562) (lf 83571339903000)) (node (lf 1368103) (lf 1827033) (lf 3244331) (lf 1008893186271871006)) (node (lf 105015240155279) (lf 1892547) (lf 3252619) (lf 131948912050234)) (node (lf 1405189058732695606) (lf 1080995317913796814) (lf 136352529055808) (lf 122607894986772))) (node (node (node (lf 12282175639) (lf 6567833615037838524454) (lf 12282175639) (lf 12282175639)) (lf 1941707) (lf 70927023841377) (lf 8265069170114444247064)) (node (lf 15637815461) (lf 8120967257) (lf 3391803) (lf 116553870213164)) (node (lf 62125695688749) (lf 16443613413) (lf 3383707) (lf 954876376337989696)) (node (lf 11585104751532957843482) (lf 132507192074417) (lf 13087260796) (lf 1004407182319927344)))) (node (node (node (node (lf 9597689991) (lf 1153052361456877678) (lf 9597689991) (lf 9597689991)) (lf 12819284142) (lf 16712114419) (lf 1008889885857513496)) (node (node (lf 105014031999119) (lf 9445588750832151019576) (lf 105014031999119) (lf 105014031999119)) (lf 6510223439) (lf 17249009888) (lf 783713199668428830)) (node (lf 128654538793122) (lf 1007643) (lf 3473749) (lf 95665833639982)) (node (lf 1515685) (lf 16712016073) (lf 107212987383838) (lf 8456732736))) (node (node (node (lf 3154370575) (lf 8781442887394336833544) (lf 3154370575) (lf 3154370575)) (lf 1613893) (lf 113643749955258445950943320) (lf 8264961083723387158552)) (node (lf 319523) (lf 1728659) (lf 3522847) (lf 900806791725056030)) (node (lf 61026049810471) (lf 140752589668568) (lf 3309923) (lf 100064014368822)) (node (lf 105015642841255) (lf 131957302051044) (lf 13086752826) (lf 1117024657439916144))) (node (node (node (lf 3422724115) (lf 9002947934765865107470) (lf 3422724115) (lf 3422724115)) (lf 99135754527527676485877768) (lf 14020102025499227553884) (lf 1008889885857677336)) (node (lf 10847144912192639614982) (lf 1728663) (lf 3457327) (lf 95661806960684)) (node (lf 131403384971431) (lf 1990851) (lf 3449251) (lf 1008922871206674490)) (node (lf 12416639129) (lf 1080995317645164718) (lf 1008916280780783688) (lf 1004399484933111844))) (node (node (node (lf 12282224791) (lf 9445525692740786323498) (lf 12282224791) (lf 12282224791)) (lf 1941701) (lf 70927023808577) (lf 927825094578389016)) (node (lf 15637815433) (lf 8120901657) (lf 3522881) (lf 8322023468)) (node (lf 62126769446957) (lf 7047274567) (lf 3506559) (lf 113258019799104)) (node (lf 35738356244511) (lf 141303419347121) (lf 711652308303462424) (lf 1153044111965552688))))))
set_option maxRecDepth 524288 in
private def p14731 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3641c1801d10aa208c0ad818886f3132c2b184c106cb006441680bd033a215c414836d002e034a1a9c02501c90d160cc88470452076c21c8352800302f427884f50ac6151c26584c701b603641a2800101a50d6600c882d024a20dc0a4811886a7067442b42c1875204d20a0c855104604fe1d48141027b00d408a40cd803220b405e80cc81ef208c06ec01d027a02f416080dd068a0d2406780f7027d0b0605e84cb099a158c2b284c109aa033c1a3813e819b033c06683690036214a0eac199108e22940ea413f806a04f408a4135827e0e0c09a40698292052c41780691095065e2b184c101a5050e1a480e08267213c42640f781ee1302098c019105a215c1b683bf06f20dc4426884f10a104b613b83228237090c429411389ae155c26280ce801f032c1a9835901ca003c0cb40e98256032c08980e5001e00940cb882306b204c4074411382560d4c1c3811f10aa04cc41b40fb819600644168121024e20dc07ac8c510a503b600b882880370064416801b048503a608f88368033044c1a4811b01ea006409681a7119a0e04421401981f6046c41b8113075221541c383a710a60e8c1a480ed10a203a442380190336068c4218857070210ec0d4884b02d2234437186e507e60e3a089c36506960d1407d80ed10a203a4423811b106e03040cd81a3108620a442b805f0876044c09681a70286064427284a70a82154c1608390822703ec074884701da21440d188570876066c421836506fa215400c80f5107a044c4258169045a1b7a1c7c44705b6113a089c0fb01d2211c08d88370182006407a883d044a23240d4811303ae231c26943658336210c1b2812d034e0e0608d88370182068c414885700be103c281838086cb066c42180fb01da214408d8837018200640d1882910ae103c1b28381094e134c29c811500160d321c0c0fb01d2211c076885108760d942a08553071e0b0620e8257058104b607d811b106e03d441e80c50259050e07d811b106e03d441e813310aa0e1c09580ed10a20fa446588d0825b04cc098885510460e1c01288ac81f7067c08d80f5025a20bc41b80c1108e03ec0cd88430356036c26684a909ce046c41b80c11052017c0c8840f028504d606084cb09a60374003811481f70d2c07a811b025a20bc41b80c10702066c421882901f6017c0038134876702a40ea4381908e0ecc417413990aa05b441140fb823603d4096882f106e030400c834906960e0408a885109aa135c07d84a90956211c26684e9035622fc06c41378752215209ac1911182036202bc0571079046e07a883d018a067c423811b044a212c0d1819b1052215c421805f081e030c09a882f026e06ac0c884e70952133406d838310aa058c1ef4135833e211c07a883d0236089409a884a8237046c4258139105e04d60ae8134876706ac4614139817e046c425819f108e006407a883d026a04ac0b1816110460ed426584a709c2061446d83e2826b031408c411b833e211c07a883d018a237425384cb023620bc05f8135036201a406d8383116d046e09c83b3003203d441e80c502361bb428280e311bd046e076885101ea20f406283e907ca214c42a83b102be046a282c6e301c61bb21d9c19f108e06a4461413991ba129c2658505033e211c07a883d07620ecc42a8409027203b441780bf03620e0c06d48dd803203d441e80c509c223741f081850256237e09c88b691bb006407a80c50df6236c1f183b30239236e06288c4876b04ac034801d10960ed406e4505818a04721dbc0bf0256036c06e81b7003a212c0b08822876b0e0c0b1885482cb08f41914069825602fc0d880db01b20e0c00e885502ca208a00cc0f5107a03143e287c7105201a400c884d04fe0ed2034c0f5107a03143e287c700d20ed64298123106e0dae1db811d076a0c8a034c8290346066c0cf88571086211c282827f109a0dac03482348aab015c41145058586090e13f884c846b08d41b582c30485140e25384e5032112b62b184e480d3017c20780c30a06141425384ad09ca12dc2aa8191083a074403448d98aca138a09bc12b01ea20f40628137116d235e2b184ca91ab12ac26748d3874e044a468c3e107b10ebe1d683af0645233e1d583d8919b20dc41e812d025e06fc42548cb8756214a07ac0e701e923260f788c281eb03d40a1c1a310ad04ee09d88370256050c45b48c78ac613c21bdc15703110b0616082c3109a08e41bd8248918b0ec408e40f5905e03d4461c19b108503de2b184d281eb03d442381ab017e103c414805f0322139425384f101ee214421d88a503b12306266856509cd22fe0048190917b0c0c16648bb8296046245cc55709890ede1db811c8a7b12ac29e834c916f0f7c42a48b586020cf2459c0c1003a04f406e48b1890e11cc2458798909f08d400d82430482213c12c82c31051213e42b8259109d13f62ae855f09f914362a7850c825b20bc41e812d106d1466199830b09360cfa147c333055a0996138828e84c3099413082e881bf0e0406f43938ad6146a1c8c393068a0e42258c4b10a3122be12a829287bf0ecc08f43dd87be0d4c1ee409583ca0c4c049408d812a0b7404648ad82d60392455c373074109a6018826891530bfc0e88440914f229c05d80af0da9229e36480b10f1d22964148087108d0f8e42a885307c620f2068c0bd01a1) (q (ReplayFast.packedGroup 6 0x7bc41b80c90f8a1f1c1b540058006212c09580011086006441680bd0016215c1b6840f000e07bc41b814d0292053c411882f10aa00740db838301c2132c26685630aca13042738191000a034a003c0011086002c42b840f003220b4001884b025602f40078837000e20bc0a9801b104600d408b84d70aae13a40c781a901de211a003c00f106e0004421800b10ae103c00c882d0006212c09580bd036e063c275854709a2136402b882302b621541d48383000d015e01a801d0286045a007c0011086002c42b840f003220b4001884b025602f40a68149029e208c4178855036e00741c1818f11820382005c019105a003c005836f06d2046a007c3a30692015c42a800f10a60ddc1fa83be80af0e8c1d48837004b032408e401b8292055409b88368017000c42580011086002c00d81b7105e055442a837d01e6214200dc003109604ac0008843003220b405e801b10aa053c0aa815b106e20bc41181ef003a00d408b84d70aae133c06c401b8696000c425812b0002210c00c882d017a0e0c417814902a620dc41181ef006a045c26b855709d2063a007c003109604ac0008843003220b405e814f02aa056c41b882f1046006c0db801d09ae2354070400b8016214c001884b025600044218019105a1f143e3800f0aca135400d883701920daa00dc0bd03de0494469400f899a002c429800f0342211a007c003109604ac0008843003220b405e8069106e07bc092811311a5002e001884b025600044218019105a02f400d837700162144007883703de00944178153104600d408b84d70aae131400c882d004f02f406940258006212c0008843003604ac00c882d017a06dc09980da801f000c425812b0002210c00c882d017a05340a4814f0762208c4178855077e00740db83e107fe037c42c84cf08ca155c2a283cc80170ff41bb83bf075a1f143e3812c800f038400381168007006441680bd000620bc0a8815d02d2059c41e883710aa208c0908131027d000e00c882d001620dc0078853024a000a007c00f0007002c0018836801f002c41b8019105a048441e815702b2208c42a83831166132c2b184c1003220b405e801b01a60dbc121400b8002210c00c882d0192052c0b1883d10aa0e0c1db84cb0ac61304066812701e9000e06684c10ac6006441682c101ba04e2000c0030332006400081008007002c06684c30aca150c260856309a6000441e81990196006441680bd0f8e000c42581bf01d2015c0078025023e208c41b8035027e045442a834706920e9c1c3885301ca03dc013826507b5015e001884b00160334260856309a6006441680bd02ba05a40b38141106d009609a81088007066400c8001107a00940d3800b0196000c08481350aa9002e00080fb1079000e000883d004a069c0748199108e089400c882d017a033426084c30992158c2b2852f09a6138c283818501da20dc02b882302d621541f1800b07520f941f3811510a22164001844510ae09fc09d882880af000402b40ed8002032c0af88c507c500960cc8847000220f41128019105a032c05e8025025603b441b815f118a214c1f18369024e061409e80ce81db00940958199108e000441e8225003220b409080cd0982130c26485630aca14bc26984f309c6141c0eb8185086e002c0b5855480170f8441e8019105a048405e885507c60ea41f2811510a2000c005838506e20e8412b827f109a0dbc12040258332211c000883d044a006441680bd0f8e03b441b8121025e033426084c30ac6159426984f309c6075c0c2843707c2065c42a83e3027e0f944118851004a013c1c283710742095413b828c832f06644238019105a000441e80ed106e04bc1128121019a130c2b284e3030a0f8427981d7086e132429785070982158c26980cb017a1f143e38387032e214c1b483e9074e214408a8003001600d441181350382070c1ec834f0742095c13082411099065e1c38001107a03b441b812f0332211c1128019105a048406684c30aca138c0c283e1119d04f646c84c2826b0e141a9413189ae155c26280cc81ef066442383e107e60fc442c8851087a0e32000c0010332211c0658019105a22ec41b80f7024a214c0ce836510ae130c26485650a5e13cc283813110b210e409a413b846a213209ac847114a08bc0ed40f78196000445d8837003220b409a815102ae03dc4174135827604d442a413b8332006409d818907ee041209dc13d000104d600080cb117620dc0c483a9003220b405e813b10a60da406784c10ac604d4417813d837e087a09dc199108e0ffc1fe885910a208bc21e86fd033a0e3a099c197099503b6065811880030064425800103320414099813b10a606644238851033a215c21d8019105a0d9c07684c10ac6134c09e84c30aca150c0c481b110b20e3c11486fc827b006441680bd025605240a9883710460e9c09e41b1803220b41b383e107f20e341be885482770064416884b000221441b380ed099214bc283819d027604c63e287c707fe0ebc0984133803220b4425800110a20d9c07684c90a5e141c0cc810501960d64429819d04fe04ca09dc84b033221640008851003220b41b380ed0986159427988a5068903b600c882d017a03b406940018332211c0658019105a03cc41781b1027600041bc8859045207521bcc40106f2006441680bd01b6) (ReplayFast.packedGroup 6 0xf9e37b86ff00ea09843798245061a0b3c15686f5049a0cb417782b902ba079c37486a10e020a360378143042b10bc16a857a83cf01cc0f3809080eb091410a85af0b620c1c03a81e7012201c400a427783ce023212ac255051901d60178075011d085613b82150df10f360538045808a005213bc3cd0de61be415286ff0df21bdc19282ed065614c429980ef01be0f9c13b86fe87cf091420c86fd0626015c0f580910dd201cc38081430d410f9603981ed862607b404843e3851601541f64385885e0e121efc07301410f3612286f900620f321edc07301250f361228311011e01cc05886a0876b03bc0db845107860d9c168828a86e707ac04640238046040a160c2b50679091630b86ff016e02a437c86a1048a0a541e68007067a0b3c37d86f708e2126c16e82eb06521bf438080a308320b02122c617016e1be412282eb05e60bf416786f70de60adc1b942458c2e02dc37c86ff048a0ed437b83d9856a001a1dac617016e1be428c86fd01521a841948419056a0cf4167847105ba1c0405182c188a210ac0fc83310af215ec1c983530592021c22042458c2e02dc37c82450dee0c040ea849d048a0b021b9c617016e1be418081d5058e1272122c6fb0c2e02dc37c86ff06520f64379837306161bf41c582450e010dce30b80b70df207541ec86f30df6127430b80b70df2075423882cf0dfe02a435081e90e0211441b98415076a144c2bc83db049a0f0c145836b007607e405243738dfe185c05b86f903aa1c042288471059e0ae405486a106e60f6e15686f486e7185c016824d07860d0c374843300fe112c051838903f2097c1b9836a86870cbc036842f068615fc1b343b581be0ed21ecc617016e098437c43cd852a0aa415386f9079a1bca1e7c285026e0d9a1e6c309059d0ede01d807f01410ed61948276875b121c228842b07590ece09a84bc87630f141b543ad87860d9a1b9c0ef0a110d5618d8366866b0c0419a427384e60f3c146419586e622ac1aa842880f701ec0ca4287849a0a1a1a3c38d068e150a1bbc37708950ea6145813706d50e8e2588550831f09340c7439180f200521c3c42b070b1144198438185ba02821bcc2d50af60d920cac19500c10ce6138828c85830b1c37b425d80f2018210ac2c10dfd064622a8330822b10fc168825c81c30f1410a824881b3038c0b540bf817e0362061c0c30321036e05f80e0819f02fc06d40c18182045205ec0bd019d0a1e196828685930ae416442c585720b12195c32b06710cc61978468813b0cc404e436b865e11aa1b3c32f08cd0d96197846e85170cb41454285865a0a12144c32d05110d0e29b8342868f15941a343598aca12d201cc54f00710b562af82d486a7157c2ae43458ad60d121a7c56b09b50d362a384f48697151c25b43498a7e0d321a3c53b06990c862968320868b14ac19042d58a4e0b521a1c52905a90d0629282d484df143c1374039896600e2099c32b02650afe03980a284930cbc23641e5885a22a202bc1e500ad046611c824880c30afc03040c98192046219ec33306810b3e199833c85770aec16742cb85760b2a19ac33306850a4619a8290851b0cd41464293866a0a4a04ac0770129028619b80a084c30c24130433f86660c2419f430586660c2415b833c859b01fc10e80a7866e029a051c33701450b1e18282bb084a0b32160c4770e01029619b80a484ef09dc22e42b188e21144250845d0732105422542a3829212e2130c33304c109de22986ee838b07142854265838615c2130c2b10679095e0c2845c848b10ac2398451065e0ae41788419087e15642ad85770ad615d428d856908ce0b1422c83c3047e0ee437a8271055a0a02121c55b087d05a60ef8168848313f41194235803208ca114c55f0a1505be1e0816e844b110c2ac821b8aee0cbc2ba846883df1154197820f085e11a2066c0cd09ed076e19b8049115d075e15c82c683ab0ccc19f41c7849a097a0e2c55f0a950036006852f095d070e29b852083830ccc186833e836f15dc2884005857600120d8c54f0a9906a62be81978a9e137a0c9c441030b06142b4415582aa11020c7c38b04bd04ee15d813a830b15ac2ad416b838a0b9c0e3416980ee058e183809082bf0ae420c82c882bb0c340adc07703be02420aac3930ab5054e215800e829f0aec45e41498ad613da0a1c45101d105062bb84ec827f03bc2ac413d8aee148c16a413b860e0b3209cc50109fd04de2be81358a9e145a099c2f505460ce2098c313089204be1738090825b0ccc185833e823f140425f411d8abe13ba00cc0190ae9046e15d82cc822f0dc41df41138a6e14d207dc41f08460d8a07bc45308b9015e189805681eb0c3c1cc844c81e7033428d40ef8aee15d2076c32f085e081423440e9865e10bc10b846881cb10bc102800e81bf15ac2b440d58a3a11742af856c801f0cbc2288479001e11a4069c569019b15ac2bc406980e6024202bc0770121006e29a85370ac100662bb84fa801f11e4005c45108b9001e19988b4800b09141654001803220b4002883d00020484093883710a6000e06488c48003001c002883d0006212c09580011086002c42381a9044a033426084c30ac6159427c84f30766086a005c0070002210c00c882d017a068442b836d081e20a400b805f01aa064c25684c0800f000c42580011086))) (q (ReplayFast.packedGroup 6 0x10ee15282a90edd10d6193800a885b114c1de845e873b0e741334427855e0f5419c429184e20a42155c3bd03020fba12ac27105560952208c1cf03a618fa112c42b0449057e2bd8353087d03ce1ba80f302bd103e0a48197006a05140c580d703910fde17883f682b3056401343fb861a0fea15dc41901ed091e21382470575102615a82ce82bf0ca40af43fb83820f4e16782b509390f4619480f6876b0ab41138338874f0ab416743a387da0e8c14543a1836215ba10bc217094d045617d8114871b064c00cc019045906a60d48146822b0b1428f83930a1a156c08a4383873a10221bec45108a61d721b7c42d039e11021b6c36d02f605fc370436d8e4a05cc3834369883211721b1c3630eaa08243b2436383fe084c3c9423d86ae0d7c21a827681b70d7c1ad823d01b50d661a883570741012e00f804a86430b541904109869604220acc1590add057e178815e869b104422b434b810e022c415433188a611443b3410990da021442440238046042206ac08701a90c7e0fc8374862b084410d4023804600ca181c21303210b8e05b866085c302c436342cb821a07da14bc0a90d7d09fe36580a90cc909de11d82bd05d109a6330823181521b1a097c6cd0152199a065c2db025d031e06580c7039108be05780bb0d9d00c60188276845b05fc119422b815e1832113c2d9059d080e03f821d014507ce05785f883e305f411941d9815e02ec30341c588ea0ed20dfc20508cd038621780e0832711fc0c9405f864a017a02cc45100b106f617f8442832711541008192833f0f0c053836a832710ac198415983620fba0aac41902aa0b120a5c297049a0a12095c42b0326002a093c41d0ae1035617683290832122406a82c881bb08e418082ca81b7115c19140d18716019a067c3030bcd030e188823904760e7413440bf860e0b2a05ec0bd092e12142fa40bd8bae11f42ee409186c6024424684810bed02e618982bd047610cc03b82e881230d8c2e884830be5019e14c81c7038a0fba02fc2ed0655016623c80ec806b07cc18f81f0803b060400e402788b60c54231401d877a0faa00bc3d307a20d8a004c0b10d99000e19b80030122017c0cd819d00ce08840d38223025606fc065801700121f5c116822f0faa1f7423288bb09521f243e987db074e049401a40178fc208b411787df095a1f92004c12b002e030c01384c1098e235c1a5834d01a2007400480ce803b0ccc3f4822d045e021c0ec87e70fe210dc21d84a308021faa004c017025602fc1c18009003a016405e80db046208b409380b907f6201a06dc0bd0ff205b43e540d1825620243f7822d017e033c3fd801d070602f2061c36f06da0da440c827f1035019e402822d044e12b43fb405f8122000c19980c3100a1f64400822700be08b4043849f09421fdc21b83e1095a12a420083f90346204440788130fc60da41be8017071a019c1ac854281870b8c00182e1066e088c11080e3039102e6405822d0ffd024600180910171000e001820303be02e619980b9018602cc104869081870cdc2fe82010c1d02e61998337017202ac35c82010db1000e19983370006030c11081df095d030e00181a10332067c3f187d91002205400b805f06da0344263834b00b30ccc19b8067017202ac35240038186000c40b81e901b9000e061819f0fc6000c3fb84a90956204440681250fe603240a680590f99000e09381211022000c3f940c3833e0ccc19b8223044207840a580030186037424f87e50fea04843ff40c3866e088c11081bd03c2052c0d3812b034206642328159095203743ee880310421fc43e8881f00be103c00e83830186230406d414b833e08ac06e87e5103a049c09287ff02961fd2115c333093d089e1138805045e205a113c2270456202a257c4af0bf202e435244af815602cc30f43fb85c20ccc16b849f09420fec22544ad85c20ccc16b849f0942100422544ab8666100c25044a986660ffc250446d8f8212143d9409185c60b5c04840dd86660374236849108f21ee2101c337040612a4233845988b21b32254c203066e1ab439f84a784261cb2237c1bf037a0692236c33308da03743e184850f6d11b6199879f0f2211f43cd446b81621b2a234c0410e29080e19b82030412081410086aa84070cdc101873103fe1aca101c33703f6080c35e4467842e083c35a4465866e055c1114459841a1d72227c4990906123c3dd40dd866611fc060c49709161eea05ec15902ae1f3a01ac03501ba03043f684d706d222e405e444986261132223c3cb06d50e1e215847b06cd0dd6239838682330dd408c42f585ea0a5c195439f829e19621cbc455073d0c6e1cb844a860717ac1c585de805f00bc00a419188560642023c0470029029e18d8284800b0c0c002407d80f2029c03e8014888b049c437407980f2028a1c8c07d0721110e17882fb0cd10ece1d9809c887b082c08688888873082c086888086f309341bc4425885e086e10d832a84cb0994005441d82260caa1fec42b085a1d2a09fc1e5027e07ba10dc21b0a610fde20c844087eb0f14124426f8a7a09ba1d9c3b305150fce22a821106610a461ea82af05210f9e1cb838e873f08441d842c3873e1132122c893058621a203ac07507ce11c40e0824487e30e6c1c743e9807602821f3c24500ea0f9c186800704f60b2a1a0c0df0681) (q (ReplayFast.packedGroup 6 0x11f42398790838f07143df848f0f85071623c84830f79069e060848508fe11e43db413183d604c20aac32902a9061624182d082df05e40ba807482ab0bc40aa413788ee10d208fc209042d03761b38137095902e6122889881371b2c36184190d910136247820707610096012809b017210dc0d3835f06a2004c08f816f0bb6174406e84290b92177420c8473009a0104430849d056a217c11d829b0b8905be057802482cb14542bd80a6817302e4012c2bd004a167a05cc0af0bba02bc0b780b9034e0614238849b0bb617541e18041054207142a48164830b02e4096816f823e00942e04165803a01d20a5c3c3085e0d9a08fc025017616fa05ec0bd090a12442fb40bd823e176a05cc0250b85013e21582f708aa11f418a40258172009402780bd015e02d40b285a70b1e09dc188814a82cb0984027414b866e052a061c0c30575033e20c816e818706141fb4091890612da027c0b9004a013c06183590176033c1af836106a20d6c1ab85e70122069c2f983d709460f0c451414b80e608f2061c04f004a059406180b9029602d42cc40c3838e02e40d38495029607f40c983c30af615f41148135036202d4061858883fb02d42ce41c7817202d40a5859082cb013c0128165015e16a20b2c0250172069c0b285e10bea16ac1268299090612dc1e1857d026a01041454165804a069c24a81650b4616b40c983c30af615f411481350362030a0b2c0af0049013e012804f06be0d6c22b8165056a0e3c05a80af0b05052e186807306a9013e02780bd81760092027c0bd017217ac0128239009e071c27d404f817217ac009814b0b6e013c0fe82b7039e16f403b80af0142169a0a5c14b0bd617cc10082430b7a073c15bc1f10b65090e10e82be847302d42c741c781de064c2f9414b815e169a05ec0b9004a052c05e85ea8297125c23f85f2804b00940a5416f88ba037c121414b834e175415080b90bae08e42ee845508f60f0c1c3857f0226052c2e8805f02dd052e2ea81a70172175c2ee847b078611541c3857b045215f409a81b1018609842e240c385420bec1c5824d038d009605c81a70972175c2ee842b04720d6c2e8829f05ee02f401280c30b8a052c192816f8b9202fc21240c3818610920a5c45504360bd40a581f9041e14c42da85b901de061c071816f06cd08ee11c823b06120adc1ce40b9817212fc1b28425816e161a05cc4bf017217421b2c0b9097e069c11c85d1053e10942d080bf0b920bb41b285da884b02c42e84365864e114c18984b30b7217741078424823f11dc2ee40b9897e069c1b284bd0bb6114c19980b90b72010404e85190baa0a8408f85dc86cb12fc1b284bd857a16821b2c4bf0152161a08fc11f0b0212f409a83c304260d9414544bf857a02bc05d85a709730ccc06d44b784020daa25ac3cb0086209210ac06d042a07ba1b5c45507860daa13bc01300fe080c02780a0834f171c0d380b50b15069e2e381a7015e16920d3c4b50bc60c34199807304ee069c2dd843306a9069e25a85e3061a01cc19981a707ca08f21e8c0df07a112d605d85c6896710cc19b807f04ed1226071818887c71cac0fe876484df1e041e387208183030422087b883ff07fc3b340c181821e7c2448792822f0ebc08b424f849a093c1374323855a0cf20e3c3e3038d0a7614e83c3051108961c58224814f093414c83c3014e0e1a148c049052109d613a8322889b11342338624889b01d422680bb0e1512c6183813b034201a2226c44d07f512be1868408889b01d405786a7016a0f94312419f81de06dc1e182a1033d10c6226803108611136218830d089a1024381444d886211341f08262889b01d422683e50861113605786a2886309842338618882702bc03a414d829a03221cac431072a11321a6c045043d0b0e1a68457082606920f1c30f0866078c16144ad849a0a6c14543a987960ea2144c28900bd0d560508337002608f4101804e857b0cdc06dc2bd01b5052e17a83cb0a6206dc077835502950a1e14d828689570c2c24e42e985d21d3439c80b5015e19041f286b0894f0e4402280a085d31ce421b82e90c82098c05d874485d302d439c4263893a0702049c2e904c6024a0a9c3290832054a038c07103d90fc60f483f082bb1b840ae807482bf10ac0af83028767093414d80410765006e240842b0035124e06f842c819b084416580cd07e50b2e22982ca876311441d8438f861a0b3a144c2890a610dc62118371071d116e03f80a28887110c3c6879308ea1e4221fc43f08b6129c249847b0f2512a623c8462884b11dc21242cd80920b320f9c0b503e512660ec85ff0162197a21fc43f0952120c24c87b889531ec424287be894f116c3cc847d0f19116e23f8495092e1ed221fc45b0f1d0fd61e1828880370bdc1c58133003610fa04ec09700de083404e4165866e0592144c1b701de0a22168c20707e90a26145828905a20d52233c0b500e9057605780b50d3e184415f815d043d1196232848509221eba232c78908ee1e2a220c44109221192206c327091a10b21f1c2a107c50a36197828c84f3103413c840686cb0b441b244658f3612143e1446388a2117a124c4150015067e12482d1033d116e3ce84810f29110e221879f091a1e62221c48108ee1e5a220c79d08ee1e6a158c0f5061e0ac21a4c41708360d220b2c2bd02c9) (ReplayFast.packedGroup 6 0x16e15a838300020a6c3bf4045805210ac0218471056a011402d86cb0bfe1aa417f816f060a001c35f86c3005a0ca4028883d019e021c12c815480b7011415a802908e2001c0548629043206f2022c2b5005201142ff830508121afc16c802d0706000414d86c0808b0ad40148471000e02a4015c209037900a6257849b00b606dc2578179028a016c021849b08e202d415a80070d0a089c1c083050cde16642ca86230ca60584014867b0522011c03d821e805305f4194822703f20e042cc85930b2e1654228824d0536091441e887d0c6600ac014810f0222080c022816d0c86017444a80e5001a0f241a4417980b6053624d8292828b12bc02d849b016a1a6202dc145011e051402184710666053402d80db060a0ad420482eb016a089c1c08161000e195c2cd86730c4e1a2415d84190ada0d4c1b7864700f6080c0bc8637008e043433f829b10f9016e0a68145008611c415a8007044e07e41ba85810272054c05a8381044e05840fc861d0c9a05f40f881cf0c7a080c02d862c829b10940a2804308e20ad42268381044e058405a817d044e07e432a83f7039e1914101863500b70434418805b10f9051625780af07c6041618a80af07b2039e082820102a6039a082c5fd047a1ada073c0b50c090146178841906520992021c49b0806010c0738051071e198c04f822702ae087c03a8759029a051438e409f81521b22028c0e70086100c200847100a20e3c003822703f206f416782db013e055c01d817100ea0414390875d029a087c0a2c10d03ba0b42082c07503f2087c0ee810501ae0a041ba84510af215f406f8197025e1c5c3a9810d02890a0638f875b0322043415b857c837b199c332865d08a205661ba80d3025d039e02183f90806100424d847102b20e3c07381b7816a1a6a073c1bd060a02d41c780070d0a19bc11381570c660b3c16d809f03f200ec0b881b70466072c31186990c6607e40b8821f0ca6043408280d701ce051423784dd082a0f42082c1c9033604120dbc4fb036e0d5c1da867a837b0e3c14941598806010c1ff83f908e2061c02882cf05b20e3c1828007037a089c04f803b081e109405a86730d1210a420c83290ace15c40db81c3058a08fc19c828102b219fa214c6890576195a212c0b50d39103e1c78305000e089c0fc840f02a60dd405a862d0cd215f409a8357076a19d2207c171071e089c0fc82cf05b6113405a863507ee072c0e786450caa04340c98579081e15f21fbc23309f603bc0c9865480a3061c02183f9076a01421f6c0af07c702d43074315816a08aa113c0a305ba0b3a021c40307f2126c238818707da010a097c32906d1010e1c7838100861b24054866280870e041c78043025d037605486cc80870e3c1c0842b060a089c021831501521b2c35f83e30d82114406e43158cca18a432c865b08a20c521c0c381059d0fb60c3840307f20e3c1f68227059e0b74050805b00a602d4057885d0c0617ec1e5860e87db100c1c7818707f2089c16782dd014202d405786030bf612d43074293816a02bc3054227844e0a4a1f1c6c10d9a0f2c35443d783f2054a095c32908320bc409543af85e2033a0e8c65f03a21cda184c3090f1d04961d7812487ab02dc33343cf815219820fec43303c203d20e3c391014102f605e85f30bde11e405e85d0838b07f40e281c709161f02114c45504510e2e05a868a86c30d843b281fb0e950c2605a868c854f1c6405a862e8087010c01f846880871b0402186a885331d841e787268413084c32441ff853208240ff879885331b1c36e82010d75082610482130ead0a1e10982090eb5033e2158451019d09ae3a9875908321d6a12fc25f078a0f0c38a425f8ef60f2c38d42298532059617e842f07860934184405587160bec153842b06aa059412680a70452015412f42418742117a103c221113d029e1c580a6830b073c120836e82b309ac143411588320e2c1538115047e0a041dc815882f705ec0c282070469029e1e183ed0a9206dc07780a686b705ec0c283c50351030e19480c2842f108c10b42bb86520aea127c35b088508de11b824e81270c4404940c38916030a1afc35f07c50aee24582ba82c704ec0d0816286af0f2c1ab43cf821a1c221e6c2010d710ebe1d7846508f21eaa1d8c43303c2112a1d7c4650f590e763b2872b021a1c321c3c3af077d0e0e1ea833886cb081c102870e86c30814100872e82f305e40be86e685130f2c144435f840e0804389427785420f0c0cf827686730ab419c426584ca0b221adc44f08da124423c87b486b30a6c3bb4357808612b20c7c2a702ca08a417f802d031d0d561e180dc86a3124c2bc40e1890203821a1c2b307050c6e17382dd03d20e6c22541e7861a079a18ac3cb01b90c261e783190685023e186808e824b11943c1401787aa009400b407d808a01f2090c12102490b461688085010e20ca168c8270116218a15bc19702890496438888f024a21ea090c2b710e6048444342b78246111213bc54907d5095e1548126848b010c1d44243859e12ac19e402f805e0232047c073011d08f6194845108f2074c215841904ae0fda11dc499047602dc05486c4847702d424c423980fe08741e6416182c2032210bc1e9063507f63cc879708e61e520e2c47f0389069e05d8074818303040d384410f1d030621b80c1034e)))) (q (q (ReplayFast.packedGroup 6 0x12c05480508107021c0954051865e1b2435f86c30d820bfc2158051025604bc15c824d01060d02042c0d9030e038c0cd810280670004040805d0202001e0488007010a00ca003c007000201741f64091895e000404880c5860a0042048c00707d9022e07c80eb0391004e22a81f6800f001c0098085861a0e9a038c1a301fa112a009c007002600ce0128021893a0e3c00081ed00e207ac16f8021066609d400a80c506ba0b0a009c4af000f02d4042801300661274185814508e20e9c003403380661272009c0850025012e147838300950216000805d84c20042019c471016a0172009c14d00260c3421b83d2802710dc24e8105086e019a008c011002600ca033c0010666127406d830503ce00460198011003e071a029c6610936198a021c0ef0709010620d841705720bbc11b828c805315f40d8801c800300a40298043000211c4121829506160e9c13082c706e6010403387970cc21d5c3cc87850ede1dec1be82b905e6093403582e908b6080c0fc82450e3501ae197821480cf01d41638373022a06040338203031202141ee808b107d019e03a82c706e60454033879f0eb61dcc3bf82290e79019e03a8181058e0dcc08a8243052a0c2c0e5833306fa0ef408f81f9043e01ac3ba8781005a0bf4033838901220b7c1738117021101ae1de818100d609dc3bb873506520d440f7411f8616072c19980a305be0b9c08b834a822b199c33286490cb6197422a81ac80830dcc134837306160e9c130804100ea090c08f813d077a09f41a540418cce0454020411f830204041de80a90d9a09dc36040418cce192422a8040820302a4365408f8c9207bc31c4053808600040298101093a090c13e81e9011e19842e985d50212047c0c4807902ae071a08fc5d30baa01d413081c707221dbc051802d02c220ec09188328203000402980430d8e1274000804306e60f3a04ac3bd04ed021612f826e80a7014c00081e90939014e0008043010a025424e82bd04860c2c1ed833300ea04040c4815701420b7c173811700a60ef42ec81c6812b02141108001093a088c0218095048501062ff86590cb6047c02082d306a9047e32485ff012e047a04ac09504fe01d41de8075012a04040ab827d00a72124029885a823f17fc32c865b07860eca042c11f044e0cec15f804300021274042879f0cce01d41de827d0211021619980db00ea028c17382df08b6089c15f8333042e0e1c042815102120ef42ec839082a319241078638819f033c22c873e827b05443cf4085908a09f40468084822f045c1bb8386823f000424e82c70086047c366875d08e2000409e849d02d61cfc106816e82d71e7c3c583290eba090c14a830b02e201d41de816b0859047e000849d058e000424e813d008611c408f816f908a090c03a837304fa021643580851139047e1218295061605c4067811f00ea05441de832908c605ae2b781b107de0e241d8819d091205aa0b2c3a108c5054614386ca823f1b0c1098752819f047c067413d8086000424e824300ea0dcc08041158c92084c2ff4101830220ec13e8867111a021604283bd0cc901f6002865880f301e403e40cf837e1ab2035c72d0e9e05943a8404d86520452021c001093a010c000847102020c2c13083a702de02d4121829506e60b1c18583330306013431386570d1219cc33f83bd05720ca4177824d065a10b42b3856f0ae606c409c83eb05560f1c1c48637040607a432381fb045a024403582df05ce04f42258217036a06bc0ce838710f2226c0a8888a81230284051816702ae041a026c32f08a206dc100804d0862187430d82ef049a0ae41e18091048a15ec2be819f026a10bc14580cf05a90136100845103060ef413b8675065210b42b380ef009a03b431582030c7506de22886150c9a192c0d6c3bd035905be1b980b502de001e0c18007040207cc05783bd04ee180a0d9c329085906b6194824100390406021800108e20cc4163830b06e6090c13083a7052a02d434b86830ca218843368679065e0ae4100817d05de09341228631028a080c1748385085e15ec2c082d5027201ac11980a10146072c0d981ad02ce055c43b819b0201067e30982030c2105e603f80c7008e02820b7c0af0c1d055602c8205039a08d200ec3c3054200720a2c0af016a1822021c04300020dcc131411185420fd2067c06b07d1010e05a8043000211c434c805d8d3a090c34a8655052a0c2c115845504020cbc13083a70ce219f40c183c3033e0dac12684fb0af215ec2be82450466052409a8635050a080c18e83190c8a07d421781ad05aa0b1c177868680b704341ad404584020e32021c4370053000424e4007815e17f2000c029000e126c2388043008a1b2418287710f3a1e6c22882b507f6089c1c0866303f200ec3ac816100ea00b4000877d0522016c38e40018536093400083a90e39011624d8029000e02a42578662800f00a40218471008a001c2578666800f1e7c15a80a90d9a0c141138381000e1dd43c58419065201d43ae816101ee15b41a981e50e7e080c390805b821a00b40b78830808b12bc2388029008a010c15a8227000e07e40de82b5044e07e420482d9000e0e04182807502c2016c22883750af2037c09787530ed600b4067805d0e2d033e15a838306b2000202dc0750ee61d6c016805b0e3e01760b7810d1061) (q (ReplayFast.packedGroup 6 0x1aba010c0090002008403980250f1a0f9415f81630f6207e40a987a6804b00840398009000211d41f283df057e058c0fc805b004a080c024802900861e84382817f01290096004802107ca01cc0b182bf03f2016c1ef81610049016e00087550ebe054c3b0402588ea0024000802506da014414c8153010500a6194847508a2000402d857901be00a202dc47503de1d1c1d68740805310b41b4870880430024000802107161e32010c001001200843aa80b50c9d0086000824f0012008402d80010052080c02a800102fe029434681550e8d02962088044805301d43c780a5059a1de401483ac814b197c17f845100861cdc0e8820f027e089420a814f0ed9016e0108001049e12840048025040202cc056821f014a032401d888900b602a414c40b38002187c0ae87090856074c0bd40ad80fe028401d80250002016c18480a983a6011202dc2010d1a18bc215805a804b000403a8719077a04340bb83970af20d3c0944021858e00041278009004a008410180b5008702b439b8567041e010a010c0090002093c1638025094202a410f80c901660db410081551112008437540b380ea1c6421e873681530024000824f058e009403f80a3014207e401d80a9072e0f142bc857d01be065c056836d028e043423340ad80ea06cc3c140a980020a9a012c0010c3e1a0432f83bd0652118c2b380ef00b20e5c31f82030c5d00260128009017611aa012c009004a00c605d879e804b002401280bb0f2d0096004802501761d6a012c001049e0024012807307ca0f7c0b1803b0152012405d8030815302ec3c4871f0f360aa4192804e80631e2414e877e804b002400dc0b701761992004c0090062006c012805702b605a418880a903fe0b8405986db02a61b42054c327040602ec3ab87950e3610ec0274025803602ec171401b80620024054832700ae056c0b48311004a02ec3ac826b00361d3a012c15b05d611dc05d802500e902a605480bb013502a605d8477000201d4206856701de08ec1cb8203016e18a2053c45108ee03540954031806202ec3cc40318012000425080bb091a0c9c03a875d081a15c408981330eea00c40f1879c80631234018400981760022018c2f700490026004875700620024000824f0eba114404f83270e5a01d41de84630ace03bc07486b4813f0f9404dc0b70c910026018832700021284127809f0442033c004809b0d8e0ba405681430cc215e409880df0491026e03a8327013610341de81eb0ace15c445080ef02260dc41df81ef06d604cc1d5873504aa1cca04fc001049e00c41f2807507aa0b8c04dc40d0ace03bc04782f9004900c604d803100e1026e0188001087e033c03a8009000e15e406f840d0f2a1b1c05680330cc100c60188001087e0c9c03a875d0eb20df43968757077a10bc17b84630ace15c40778113029603841b3813306561d4438883c10e9e0a540ed4031800210fc05b807500620ba431c873f081a0afc2b381f901de001a018c0750136114c193809f0f3219843ca820f085e00c417b843b0435027e193840d0266159c07781ef0cce00c43ba409b8a6214cc07780df03de10343cc409180021bc2041c705021a1c8a040c1e908460f9a038c0b10d69019e1898071011901761bf834680ab119c30f405380021a92028c4a5031221fa026c0010611012e15c8329068900ce17b80b1006200ae193803300561afa019c6b5006603da01fc415083204ec3c14033882a04ec04d401d841a025c01f801d059500ae2b882a508390096193825708190086086870e803b0a8c04e400180020704000812d004a008400e86630cce11ec000833f0cb2199422880550056196a012c001003a0084160866080430004096802103060074000833f004a00cc028804b015e182c3068603055a09c419a804d0c090146012818300020cfc150804b015e183c053860a809702bc300403380420074000833f067a075402e82ad05ba0c0405180a103f200cc33d867d0cfe054c33a403383f200cc01d802503060f841bd824d052a0f84420827b1126096c1d188970786065405c8688806719cc338866f02a619a2012c0250d36122c34e402588fe11e434c4021803a000401080250a320512012c01d015e0004010860b0c1a183c30482b5066a039a010c33d03aa0ad416e83010616028c34a86970d060f5c349401d800204b4012801d016a00840808487013d0096000812d004202d400e8025005a00ac08082fd00ea06041de80a90d920344360402580020cfc14b401d803a00040ea830b067a0ab405a8021067e0f8401288b108ea1e7200ec00103aa0b7405180a100ba02d4010801d005a0f8403a837b03022102012c0250f3d007600081d505ba028401d833d055a02d4010833f0ed21dd408885490ee6007403a402b80020c8a010c02b004202d4118402b8002075416e80a306160c0419e82b503f2071405a87950f321e143cb808301e50096332879b0f2e1dfc0c7877280430004160400786ea0e1439d40018056001c03a8001093a10dc18582c7074e00940108471022a014a015c007000211c424d82b500ce0e3c33185ff0cce0f6401540018002020402e804b0066001c238807500a20c2c16383a701521b1c36686c30d820ef419481650039014624e804b87b200cc003837d00020204062849b08e20374182840905b2) (ReplayFast.packedGroup 6 0x1fc00880a0802700040e9823302e60a9a008c58d0c5e19ac02383570ced003e00080b50d01002e000800d093e030400380090b9a17443c780450cbe10ac005873703a204fc036820f03de04ac20a857b0f06046c08e82dd0372062c03080a3069a0282005c42b000201142e885cd00f6003c3c1823900fe000432f804500ea1c64108810d019a0fcc18b85790292037c002803500161db40c58415005a077408d81a5019220e416d808a801f10ac2288001065204bc09583af0ace072c1c480ef03220fcc0fc80850e310036003800d001e0f9402280af0129003e0078011058e0034000800700520c4c0f5800903da032c172801308e211e405e812502620e5407a85cd0e6e1b1407d876d05de00843bc82af04e5004e0f580cb03da0b1c0098001045e0ca405780010d5e039420a831a8027114419780010b961cdc362878303de025c19485790292037c025801308be002c15883a5006e01043b6401180ae0032007c3e5001b001c019801d0046001c0048001001a0d8405a82c70002163c2c6863f0d0210bc02c8329001e15e40ec841501be009425483b900f20e6c0c3831b014205b40b383430022041a006c009000e007403a80010cbe008c39b82c70f06003423882f30652083c036842f0b9a11441cd81e9030e0fc40408415083e068c00b8103080e035c1dc84610ace15c40a081c30376021c164402583320974253400d85e60ca415c8451000207bc03585790afa092c1c980df0016117c1dd800d084e1de2006c24b05e60ca42e585cf049a0944129876d06920e6418782b304ce08fc0eb806500c6003401e8099021e09b401c401d8046001c00e802f013900760038023004a002410f80b5058e00041b2861f0c7e1a04317842f065200740078607082a0c6c05140258046001c004800100ea011432f87190e6e00ac0ba821f00aa11c4064802480ab0004163878305e60ca415c8719021a172c2e7843708a20f840f7806b0af2052406f80350016117c0c6841b077603241cd805d1109008e0118001040608ea011c007004600ce02280b50139008e00380090002008c1af804f006608ea027c00100a900ce21981e1016a11e422880010c5e05f4086858f00fe01ec050803b02f2006433b402383c210cc00080750cbe1c6411d810d00fe0e6c019847103fa0fc40ce81a30392008c07880c905a100ce0008719047604340ba821103c210cc228807f0ba201ec050803b02f200643bc402f808a11e404880010e5e1c4c0b981548057083c1af873680530d8c10086c48043084c228832900de10bc15c832f00520de2003c0bb0042001c038402181760084003875c804302ec01084b1000e026a010c45108ee001c01087530eb2029c09786490ace0afc077831e8043027c003c1a7000200bc0608021000e00ac027845307be0afc039821f02c6012405d83270f161e743c082ed025e0a7c093402b80ce013a003c02f0042001c05d8001018200cc453400780560004017849f0182008400483df057e01cc0fc821f02c6055c0b680bb064e001c2bc857f01be044c23183b908160a54195805f05ee1e1a015c001005e0304010815b05d60c4403b80bb016200aa03bc02100cf077c03b80cb018e056c16b808d00f60f7c028c01f002b036c00a402f80420f94017804f816202ec366402f804207ac065806707ca0c4c0ad82210012013c058802e809f11dc0f580cb06260c9c10781ef0af2052406f813708c610541dc8131089606940c580350802042c090402f81761ab2012c20b021a219443d83f103d206744418439011206ac41a80f110e9008605b80210176199a010c05b016e00bc0108477064e00240128137082a02ec047857f0522044c32d829f05ea017c1cf865c804b11dc2b380ef004900be05b8021043e02ec2c380a30b0a0e42012c0bb011d008602d80b70406008403f8477064e028c0fc80bb0c52198c02781bd054a01f2010c0bb00fe028401d81e108660b1c03d84770b0e18a432e81790cb60a7c1444019879606a422340098002002401087630002002401087b30f76115412787910402113400c80250e9203b42c08139045a02bc0e786d707ca1eda012c0010012008403d801903be17bc2f6802e8033008400080090f2211343dd8201049e11543d9868f004a1d240e6801901d9009601080010012093c3c887b3089a1a3c3dd800101561b5c01282030e5100960bf800104020f141cb810d0afa02ac0cb86d7076e051a010c001001200843da8025049e1e4c386817f01061ee405786d9057e01cc0b181f90f5a106417881850e961ed43c9870d02fe093c1ef82bf040605841ce805081070004029c3e5008702bc36c4025800200240108691016a1e4a010c0090002008401286d3015e1e32012c00900860084000824f01060094057804580021d52021c009004200041278083004a010c05780010f1e01d401f8303077a034c013404380120084000824f01060094209808303d6002401080010942093c0128213008605fc02b83730196088422480ff1121010e0418001058e002412780570085009600086c5012a080402980250daa054c02286cf014b073c0b486ae804b0b1c3678329085a159c077805700490276000864e812b000435c40838042016e000823a805301bc15c809705de093416a832109760a0c04e402583de))) (q (ReplayFast.packedGroup 4 0xc3a58361001a1ee4060849f07fa073c06187ad02760c1c0d08069040d0036000800700120014029800a800700240038001000a000c10180428007002c0028001000e002405786d9057e087c0028001000e002403d800b03be000c2f883df00a20232005c0050002001c34880b50013001400380010f25001600380010016001400480af0d4900260008007001a03040058013000a229c008815306ea160409c80af0d9e02940f840058026002c000800d093e030400380090b9a1e3c03a80450d8a10ac01f8029012e0c0c00780cd0af202fc09d8247000a1c6406f84210eda009c00b82fb0772057c1c4827b0809004e005805a80230d8c1e6400b800200340608007066e002c03983df057e058c0fc800f0022054c1ba87050bca160409c81f10396073c0468743003e01ec00a4011800e003400080c1001601cc0b182bf03f2003c1ef8337093e114400487090bd217ac3d4832902fa00443a3821f01ca055c0b684150ffa02e401282790196024c08c40118bd617a415f81f907be00ec03d821d05321c9c00c80470f45003e22880010f1e05643c1400b80020034060800700160134007841106c20dd40278581027207c2007c203000e003400080c10016013419b835f01b6013c0a9800f06ea160409c857d026a0004009800500f6) (q (ReplayFast.packedGroup 2 0x1ca40b9810d015e1b5c1f283df057e030401d821f003201ec02387a4800f00040028003016a1e42002c005000600c2002c0bb000611ac001875b08aa001400083e500e60f7c15f879b018207e40b1842b05ee1e24192821b053e0a943bf877300920c440ad821e800b006c001c001000e001400487650016) (ReplayFast.packedGroup 1 0x18001000a1eec3c8876304021134003868f001205f405786d707ca080c3db80c10e92064c0e7823480131eec3c887630402115422685ef0bda)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14731 : (runProg 6 (evenMask 217) (s14731,get4 s14731 0) p14731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h78 h84 h90 h94 h102 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u102 (R u78 (R u70 Z282 70) 78) 102)
  have u72 := (R u102 (R u78 (R u70 Z288 70) 78) 102)
  have u66 := (R u102 (R u78 (R u70 Z291 70) 78) 102)
  have u86 := (R u102 (R u78 (R u70 Z293 70) 78) 102)
  have u14 := (R u78 Z671 78)
  have u77 := (R u94 (R u78 (R u70 Z705 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 Z711 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 Z714 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 Z717 70) 78) 94)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u94 (R u90 (R u78 Z1551 78) 90) 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u126 := (R u94 (R u90 (R u78 Z1564 78) 90) 94)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s14731 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6504,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1576,Z2884,Z4928⟩,⟨⟨Z565,Z7580,Z565,Z565⟩,(R (R u102 Z1990 102) u110 110),Z3272,Z5042⟩,⟨(R u84 Z1036 84),(R u107 Z2269 107),Z3620,(R (R (R Z5472 u86 86) u96 96) u127 127)⟩,⟨(R u8 Z1217 8),(R u49 Z2579 49),Z3886,(R (R Z5773 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6712,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R (R Z1621 u93 93) u96 96) u127 127),(R u90 Z2982 90),(R Z4962 u86 86)⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z7814,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,(R u8 Z2059 8),(R (R (R Z3314 u96 96) u126 126) u127 127),(R (R Z5212 u86 86) u96 96)⟩,⟨Z1096,(R u45 Z2312 45),Z3713,(R (R Z5550 u96 96) u127 127)⟩,⟨(R u94 (R u90 Z1346 90) 94),Z2675,(R Z4216 u96 96),Z5838⟩⟩,⟨⟨⟨(R u8 Z309 8),Z6828,(R u8 Z309 8),(R u8 Z309 8)⟩,(R Z1754 u38 38),Z3075,Z4998⟩,⟨(R u49 (R u1 Z849 1) 49),Z2155,Z3488,(R Z5270 u96 96)⟩,⟨Z1164,(R (R Z2485 u80 80) u110 110),Z3793,Z5688⟩,⟨Z1400,Z2787,(R Z4536 u93 93),(R (R Z5871 u126 126) u127 127)⟩⟩,⟨⟨⟨(R (R Z455 u74 74) u77 77),Z7172,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,Z1866,(R Z3183 u30 30),(R Z5017 u96 96)⟩,⟨Z962,(R u107 Z2236 107),Z3545,(R Z5426 u86 86)⟩,⟨Z1188,(R u113 Z2520 113),Z3863,(R Z5744 u93 93)⟩,⟨(R u90 Z1443 90),Z2840,Z4612,Z6312⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z6564,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1582,Z2889,Z4933⟩,⟨⟨Z579,Z7611,Z579,Z579⟩,Z2020,Z3276,(R Z5046 u127 127)⟩,⟨(R u84 Z1041 84),(R u107 Z2273 107),Z3652,(R Z5500 u86 86)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u96 96),Z2628,Z4088,(R (R Z5777 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u8 Z148 8),(R Z6758 u74 74),(R u8 Z148 8),(R u8 Z148 8)⟩,Z1632,(R Z2993 u126 126),(R Z4969 u96 96)⟩,⟨(R u16 (R u8 Z782 8) 16),(R u8 Z2069 8),Z3320,(R Z5225 u96 96)⟩,⟨(R (R Z1119 u6 6) u30 30),(R u45 Z2335 45),Z3722,(R Z5579 u126 126)⟩,⟨Z1361,(R u49 Z2694 49),Z4240,Z5854⟩⟩,⟨⟨⟨Z346,Z6844,Z346,Z346⟩,(R Z1781 u66 66),Z3101,(R (R Z5002 u93 93) u96 96)⟩,⟨(R u113 (R u65 Z875 65) 113),Z2178,Z3495,(R Z5274 u96 96)⟩,⟨Z1175,(R u49 Z2495 49),Z3826,(R Z5700 u126 126)⟩,⟨Z1410,Z2804,(R Z4568 u96 96),(R Z6104 u74 74)⟩⟩,⟨⟨⟨(R Z483 u26 26),(R Z7237 u74 74),(R Z483 u26 26),(R Z483 u26 26)⟩,Z1887,Z3234,Z5023⟩,⟨(R u84 Z1017 84),(R u107 Z2241 107),Z3557,(R (R Z5444 u86 86) u96 96)⟩,⟨Z1192,(R u49 Z2529 49),Z3874,(R Z5754 u96 96)⟩,⟨(R u90 (R u84 Z1454 84) 90),Z2853,Z4698,Z6364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6616,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1587,(R u113 Z2924 113),(R Z4952 u86 86)⟩,⟨⟨(R (R Z614 u74 74) u80 80),Z7666,(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,Z2046,Z3280,(R Z5050 u127 127)⟩,⟨Z1051,(R u107 Z2277 107),Z3680,(R (R Z5532 u93 93) u96 96)⟩,⟨(R Z1278 u26 26),(R Z2653 u20 20),Z4108,(R (R Z5781 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z6806,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u16 Z1645 16),(R u107 Z3033 107),Z4975⟩,⟨(R u16 (R u8 Z786 8) 16),(R u102 Z2086 102),Z3337,Z5254⟩,⟨Z1151,(R u45 (R u43 Z2395 43) 45),Z3758,(R (R Z5662 u93 93) u127 127)⟩,⟨Z1365,(R u113 Z2714 113),(R (R Z4332 u86 86) u96 96),Z5863⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z6869,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,(R u43 Z1801 43),(R u45 Z3108 45),(R Z5008 u93 93)⟩,⟨(R Z906 u20 20),(R u43 Z2222 43),Z3503,Z5299⟩,⟨Z1179,(R u113 Z2509 113),Z3831,(R (R Z5710 u93 93) u96 96)⟩,⟨Z1423,Z2817,(R Z4572 u96 96),Z6168⟩⟩,⟨⟨⟨(R u107 Z542 107),Z7426,(R u107 Z542 107),(R u107 Z542 107)⟩,(R u109 (R u102 Z1918 102) 109),Z3264,(R Z5027 u126 126)⟩,⟨(R u84 Z1021 84),(R u43 Z2245 43),Z3581,(R (R Z5459 u86 86) u93 93)⟩,⟨Z1201,(R u113 Z2549 113),Z3878,(R Z5758 u96 96)⟩,⟨(R Z1487 u30 30),Z2867,(R Z4706 u127 127),Z6400⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z6648,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1592,Z2958,(R Z4957 u86 86)⟩,⟨⟨(R u45 Z638 45),Z7687,(R u45 Z638 45),(R u45 Z638 45)⟩,Z2055,Z3284,(R Z5054 u126 126)⟩,⟨(R (R (R Z1089 u69 69) u86 86) u93 93),(R u45 Z2306 45),Z3686,(R Z5546 u96 96)⟩,⟨(R u94 (R u90 Z1334 90) 94),Z2671,Z4112,(R (R Z5785 u96 96) u127 127)⟩⟩,⟨⟨⟨(R Z218 u6 6),Z6817,(R Z218 u6 6),(R Z218 u6 6)⟩,(R u113 (R u65 Z1714 65) 113),Z3065,(R Z4992 u96 96)⟩,⟨(R u16 Z796 16),(R u45 (R u43 Z2103 43) 45),Z3462,(R Z5263 u93 93)⟩,⟨Z1157,Z2456,Z3765,(R Z5668 u96 96)⟩,⟨Z1383,Z2734,(R Z4476 u96 96),(R Z5867 u127 127)⟩⟩,⟨⟨⟨(R u16 (R u8 Z362 8) 16),Z6873,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,Z1849,Z3179,(R Z5012 u96 96)⟩,⟨(R Z957 u20 20),(R u107 Z2228 107),Z3522,(R Z5306 u127 127)⟩,⟨Z1183,(R u113 Z2515 113),Z3858,(R (R Z5714 u93 93) u96 96)⟩,⟨(R (R Z1437 u20 20) u26 26),(R Z2835 u127 127),(R (R Z4582 u96 96) u126 126),(R Z6204 u74 74)⟩⟩,⟨⟨⟨(R u107 Z551 107),Z7518,(R u107 Z551 107),(R u107 Z551 107)⟩,(R u102 Z1981 102),Z3268,Z5038⟩,⟨(R u84 Z1029 84),(R u43 Z2249 43),Z3606,(R (R Z5468 u86 86) u96 96)⟩,⟨(R u8 Z1209 8),(R u113 Z2554 113),Z3882,(R Z5769 u96 96)⟩,⟨Z1572,Z2875,(R Z4922 u86 86),Z6484⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6532,(R u1 Z4 1),(R u1 Z4 1)⟩,Z1578,Z2886,Z4930⟩,⟨⟨Z568,Z7589,Z568,Z568⟩,Z2012,Z3273,Z5043⟩,⟨(R u84 Z1037 84),(R u107 Z2270 107),Z3632,(R Z5477 u86 86)⟩,⟨(R u8 Z1221 8),(R u49 Z2588 49),Z4056,(R Z5774 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6742,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R Z1622 u93 93) u96 96) u127 127),(R u90 Z2987 90),(R Z4963 u86 86)⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z7847,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,Z2066,(R (R Z3315 u96 96) u127 127),(R Z5213 u86 86)⟩,⟨Z1099,(R (R u109 (R Z2328 u77 77) 109) u110 110),Z3716,Z5572⟩,⟨(R u94 (R u90 Z1351 90) 94),Z2681,Z4220,Z5844⟩⟩,⟨⟨⟨(R u8 Z310 8),Z6833,(R u8 Z310 8),(R u8 Z310 8)⟩,(R Z1756 u38 38),Z3077,Z4999⟩,⟨(R u49 (R u1 Z850 1) 49),Z2175,Z3489,(R Z5271 u96 96)⟩,⟨Z1166,(R Z2486 u80 80),Z3794,Z5693⟩,⟨Z1401,Z2795,(R Z4544 u93 93),(R (R Z5872 u126 126) u127 127)⟩⟩,⟨⟨⟨Z463,(R Z7217 u74 74),Z463,Z463⟩,Z1873,(R Z3184 u30 30),(R Z5018 u96 96)⟩,⟨(R u84 Z967 84),(R u107 Z2237 107),Z3546,(R Z5427 u86 86)⟩,⟨Z1189,(R u113 Z2521 113),Z3866,(R (R Z5745 u93 93) u126 126)⟩,⟨(R u84 Z1448 84),Z2844,Z4656,Z6320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z6568,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1583,Z2890,Z4934⟩,⟨⟨(R u16 Z582 16),Z7639,(R u16 Z582 16),(R u16 Z582 16)⟩,Z2021,Z3277,Z5047⟩,⟨Z1042,(R u107 Z2274 107),Z3654,(R (R Z5501 u86 86) u126 126)⟩,⟨Z1254,Z2645,Z4096,(R (R Z5778 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u8 Z154 8),(R Z6760 u74 74),(R u8 Z154 8),(R u8 Z154 8)⟩,(R u16 Z1635 16),(R u43 Z3005 43),Z4972⟩,⟨(R u16 Z783 16),(R u102 Z2076 102),Z3322,(R Z5247 u93 93)⟩,⟨Z1148,(R u45 (R u43 Z2383 43) 45),Z3735,(R Z5580 u127 127)⟩,⟨Z1362,(R u113 Z2708 113),Z4244,(R Z5855 u126 126)⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z6857,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,Z1784,Z3102,(R Z5005 u93 93)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z2203 u74 74) u110 110),Z3498,(R (R Z5275 u96 96) u126 126)⟩,⟨Z1176,(R u49 Z2496 49),Z3828,(R Z5701 u127 127)⟩,⟨Z1413,Z2807,(R Z4569 u96 96),Z6124⟩⟩,⟨⟨⟨Z512,(R Z7249 u74 74),Z512,Z512⟩,Z1890,Z3235,Z5024⟩,⟨(R u84 Z1018 84),Z2242,Z3559,(R Z5449 u86 86)⟩,⟨Z1193,(R u49 Z2530 49),Z3875,(R Z5755 u96 96)⟩,⟨(R u90 Z1455 90),Z2864,Z4700,Z6384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6620,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1588,(R u113 Z2937 113),(R Z4954 u86 86)⟩,⟨⟨(R Z616 u80 80),Z7672,(R Z616 u80 80),(R Z616 u80 80)⟩,Z2047,Z3281,Z5051⟩,⟨Z1064,(R u107 Z2278 107),Z3682,(R Z5537 u93 93)⟩,⟨(R Z1279 u26 26),(R Z2654 u20 20),Z4109,(R (R Z5782 u96 96) u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z6808,(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,(R Z1647 u30 30),(R u107 Z3035 107),Z4976⟩,⟨(R u16 Z787 16),(R u102 Z2087 102),Z3366,(R Z5257 u127 127)⟩,⟨Z1152,(R u109 (R u107 Z2409 107) 109),Z3759,(R Z5663 u96 96)⟩,⟨Z1368,(R u113 Z2720 113),(R Z4352 u86 86),(R Z5864 u126 126)⟩⟩,⟨⟨⟨(R u16 (R u8 Z358 8) 16),Z6870,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,(R u43 Z1802 43),(R u45 Z3115 45),(R Z5009 u93 93)⟩,⟨(R (R Z907 u20 20) u26 26),(R u43 Z2224 43),Z3517,Z5303⟩,⟨Z1180,(R u113 Z2511 113),Z3842,(R (R Z5711 u93 93) u96 96)⟩,⟨Z1432,Z2820,(R Z4574 u96 96),(R Z6184 u74 74)⟩⟩,⟨⟨⟨(R u107 Z545 107),Z7464,(R u107 Z545 107),(R u107 Z545 107)⟩,(R u109 Z1930 109),Z3265,(R Z5028 u127 127)⟩,⟨(R u84 Z1022 84),(R u43 Z2246 43),Z3582,(R (R Z5464 u86 86) u96 96)⟩,⟨Z1203,(R u113 Z2550 113),Z3879,(R (R Z5759 u96 96) u126 126)⟩,⟨(R Z1488 u30 30),Z2868,(R Z4708 u127 127),Z6420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z6696,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1593,Z2963,(R Z4959 u86 86)⟩,⟨⟨Z724,Z7708,Z724,Z724⟩,(R u8 Z2056 8),Z3307,(R Z5055 u127 127)⟩,⟨(R (R Z1091 u69 69) u86 86),(R u45 Z2309 45),Z3708,(R Z5547 u96 96)⟩,⟨(R u94 (R u90 Z1338 90) 94),(R u84 Z2672 84),(R Z4118 u127 127),(R (R Z5786 u96 96) u126 126)⟩⟩,⟨⟨⟨Z300,Z6819,Z300,Z300⟩,(R u113 (R u65 Z1720 65) 113),Z3067,Z4995⟩,⟨(R u16 (R u8 Z797 8) 16),(R u109 (R u107 Z2129 107) 109),Z3463,(R Z5264 u93 93)⟩,⟨Z1159,Z2478,Z3767,(R Z5669 u96 96)⟩,⟨Z1385,Z2743,Z4488,(R (R Z5868 u126 126) u127 127)⟩⟩,⟨⟨⟨(R u16 (R u8 Z371 8) 16),Z7133,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,Z1853,(R Z3180 u30 30),(R Z5014 u96 96)⟩,⟨(R Z958 u20 20),(R u107 Z2229 107),Z3528,Z5307⟩,⟨Z1184,(R u113 Z2516 113),Z3859,(R (R (R Z5715 u93 93) u96 96) u126 126)⟩,⟨(R (R Z1439 u20 20) u26 26),Z2836,(R (R Z4584 u96 96) u126 126),(R Z6220 u74 74)⟩⟩,⟨⟨⟨(R u107 Z554 107),Z7570,(R u107 Z554 107),(R u107 Z554 107)⟩,(R u102 (R u70 Z1982 70) 102),Z3269,Z5039⟩,⟨(R u84 Z1030 84),(R u43 Z2250 43),Z3614,(R (R Z5469 u86 86) u96 96)⟩,⟨Z1210,(R u113 Z2558 113),Z3883,(R Z5770 u96 96)⟩,⟨Z1573,Z2877,Z4923,Z6488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6540,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1579,Z2887,Z4931⟩,⟨⟨(R u16 Z576 16),Z7607,(R u16 Z576 16),(R u16 Z576 16)⟩,Z2017,Z3274,Z5044⟩,⟨(R u84 Z1039 84),(R u107 Z2271 107),Z3637,(R Z5494 u86 86)⟩,⟨(R Z1223 u20 20),(R u113 Z2605 113),(R Z4082 u96 96),(R Z5775 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6745,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1630,(R u90 Z2988 90),(R (R Z4964 u86 86) u126 126)⟩,⟨(R (R Z774 u77 77) u80 80),(R u8 Z2067 8),(R (R Z3316 u96 96) u126 126),(R Z5217 u86 86)⟩,⟨Z1102,(R u45 Z2330 45),Z3718,Z5577⟩,⟨(R u90 (R Z1357 u74 74) 90),(R u49 Z2687 49),Z4228,(R Z5845 u126 126)⟩⟩,⟨⟨⟨Z343,Z6840,Z343,Z343⟩,(R u102 Z1768 102),Z3089,(R Z5000 u126 126)⟩,⟨(R u113 (R u65 Z866 65) 113),Z2176,Z3491,(R Z5272 u96 96)⟩,⟨Z1169,(R u49 Z2490 49),Z3821,Z5698⟩,⟨Z1407,Z2796,(R Z4556 u96 96),Z6006⟩⟩,⟨⟨⟨Z474,(R Z7219 u74 74),Z474,Z474⟩,Z1877,Z3220,(R (R Z5019 u96 96) u126 126)⟩,⟨Z988,(R u107 Z2239 107),Z3553,(R Z5428 u86 86)⟩,⟨Z1190,(R u49 Z2524 49),Z3868,(R (R Z5746 u93 93) u127 127)⟩,⟨Z1449,Z2847,Z4674,Z6348⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6608,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1584,Z2891,(R Z4935 u126 126)⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z7648,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,Z2043,Z3278,Z5048⟩,⟨Z1044,(R u107 Z2275 107),Z3656,(R (R Z5502 u86 86) u127 127)⟩,⟨Z1267,(R Z2650 u20 20),Z4102,(R Z5779 u96 96)⟩⟩,⟨⟨⟨(R u8 Z159 8),Z6787,(R u8 Z159 8),(R u8 Z159 8)⟩,(R u16 Z1642 16),(R u43 Z3009 43),Z4973⟩,⟨(R u16 Z784 16),(R u102 Z2077 102),Z3324,(R Z5248 u96 96)⟩,⟨Z1149,(R u45 (R u43 Z2393 43) 45),Z3737,(R (R Z5653 u93 93) u96 96)⟩,⟨Z1363,(R u113 Z2712 113),(R Z4252 u127 127),(R Z5856 u127 127)⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z6863,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,(R u43 Z1789 43),Z3103,(R Z5006 u93 93)⟩,⟨(R (R Z904 u20 20) u26 26),(R (R Z2204 u74 74) u110 110),Z3500,(R (R Z5276 u96 96) u127 127)⟩,⟨Z1177,(R u49 Z2505 49),Z3829,Z5702⟩,⟨Z1419,Z2809,(R Z4570 u96 96),Z6140⟩⟩,⟨⟨⟨(R u43 Z522 43),(R Z7253 u74 74),(R u43 Z522 43),(R u43 Z522 43)⟩,(R u45 Z1905 45),Z3236,Z5025⟩,⟨(R u84 Z1019 84),(R u43 Z2243 43),Z3572,(R Z5450 u86 86)⟩,⟨Z1194,(R u49 Z2531 49),Z3876,(R Z5756 u96 96)⟩,⟨(R u84 Z1459 84),Z2865,(R Z4702 u126 126),Z6388⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z6624,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1590,Z2946,(R (R Z4955 u86 86) u93 93)⟩,⟨⟨(R (R Z617 u74 74) u80 80),Z7675,(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,Z2049,Z3282,(R Z5052 u126 126)⟩,⟨Z1065,(R u45 Z2300 45),Z3683,(R Z5544 u96 96)⟩,⟨(R u90 Z1283 90),Z2659,Z4110,(R Z5783 u96 96)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z6810,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u49 (R u1 Z1688 1) 49),(R Z3047 u127 127),(R Z4977 u126 126)⟩,⟨(R u16 (R u8 Z794 8) 16),(R u102 Z2089 102),Z3413,(R (R Z5258 u93 93) u96 96)⟩,⟨Z1153,(R u109 (R u107 Z2419 107) 109),Z3762,(R Z5665 u96 96)⟩,⟨Z1369,(R u113 Z2725 113),(R Z4384 u96 96),(R Z5865 u127 127)⟩⟩,⟨⟨⟨(R u8 Z359 8),Z6871,(R u8 Z359 8),(R u8 Z359 8)⟩,(R u107 Z1815 107),(R u45 Z3121 45),(R (R Z5010 u93 93) u126 126)⟩,⟨(R Z908 u26 26),(R u43 Z2225 43),Z3519,Z5304⟩,⟨Z1181,(R u113 Z2512 113),Z3847,(R (R Z5712 u93 93) u96 96)⟩,⟨(R (R Z1434 u20 20) u26 26),Z2823,(R Z4576 u96 96),(R Z6188 u74 74)⟩⟩,⟨⟨⟨(R u107 Z547 107),Z7493,(R u107 Z547 107),(R u107 Z547 107)⟩,(R u102 (R u70 Z1973 70) 102),Z3266,Z5036⟩,⟨(R u84 Z1026 84),(R u43 Z2247 43),Z3585,(R (R Z5466 u86 86) u96 96)⟩,⟨(R u8 Z1204 8),(R u113 Z2551 113),Z3880,(R (R Z5760 u96 96) u127 127)⟩,⟨(R Z1489 u30 30),Z2870,(R Z4728 u127 127),Z6448⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z6700,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1615,(R Z2970 u26 26),(R Z4960 u86 86)⟩,⟨⟨Z750,Z7744,Z750,Z750⟩,Z2057,(R (R (R Z3312 u96 96) u126 126) u127 127),(R (R Z5056 u126 126) u127 127)⟩,⟨(R (R (R Z1093 u69 69) u86 86) u93 93),(R u45 Z2310 45),Z3710,(R Z5548 u96 96)⟩,⟨(R u94 (R u90 Z1340 90) 94),(R u84 Z2673 84),(R Z4120 u127 127),(R (R Z5787 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u8 Z304 8),Z6823,(R u8 Z304 8),(R u8 Z304 8)⟩,(R u113 (R u65 Z1723 65) 113),Z3070,Z4996⟩,⟨(R u49 (R u1 Z840 1) 49),(R u109 (R u107 Z2139 107) 109),Z3464,(R (R Z5267 u93 93) u127 127)⟩,⟨Z1160,(R (R Z2483 u80 80) u110 110),Z3769,(R (R Z5670 u96 96) u126 126)⟩,⟨Z1391,Z2749,Z4496,(R Z5869 u126 126)⟩⟩,⟨⟨⟨Z406,Z7160,Z406,Z406⟩,Z1858,(R Z3181 u30 30),(R Z5015 u96 96)⟩,⟨(R Z959 u20 20),(R u107 Z2230 107),Z3538,(R Z5309 u127 127)⟩,⟨Z1185,(R u113 Z2517 113),Z3860,(R (R (R Z5716 u93 93) u96 96) u127 127)⟩,⟨(R u90 (R u84 Z1441 84) 90),(R Z2837 u127 127),(R (R Z4588 u96 96) u127 127),(R Z6232 u74 74)⟩⟩,⟨⟨⟨(R u107 Z556 107),Z7572,(R u107 Z556 107),(R u107 Z556 107)⟩,(R u102 (R u70 Z1985 70) 102),Z3270,(R Z5040 u126 126)⟩,⟨(R u84 Z1031 84),(R u43 Z2251 43),Z3616,(R (R Z5470 u86 86) u96 96)⟩,⟨(R u8 Z1215 8),(R u49 Z2576 49),Z3884,(R Z5771 u96 96)⟩,⟨Z1574,Z2879,(R Z4926 u93 93),Z6490⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6556,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1581,Z2888,Z4932⟩,⟨⟨(R u16 Z577 16),Z7608,(R u16 Z577 16),(R u16 Z577 16)⟩,Z2018,Z3275,(R Z5045 u126 126)⟩,⟨(R u84 Z1040 84),(R u107 Z2272 107),Z3639,(R Z5499 u86 86)⟩,⟨(R u84 Z1234 84),(R u113 Z2614 113),(R Z4084 u96 96),(R Z5776 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6751 u74 74),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u16 Z1631 16),(R u90 Z2992 90),(R (R Z4965 u86 86) u127 127)⟩,⟨(R Z776 u77 77),(R u8 Z2068 8),Z3318,(R (R Z5220 u86 86) u126 126)⟩,⟨Z1108,(R u45 Z2332 45),Z3719,Z5578⟩,⟨Z1360,(R u49 Z2688 49),Z4236,Z5853⟩⟩,⟨⟨⟨Z344,Z6842,Z344,Z344⟩,(R u102 Z1774 102),Z3100,(R Z5001 u127 127)⟩,⟨(R u113 (R u65 Z872 65) 113),Z2177,Z3493,(R Z5273 u96 96)⟩,⟨Z1172,(R u49 Z2491 49),Z3823,Z5699⟩,⟨Z1408,Z2797,(R Z4564 u96 96),Z6008⟩⟩,⟨⟨⟨(R (R Z480 u14 14) u26 26),(R Z7228 u74 74),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,Z1884,Z3232,(R (R Z5020 u96 96) u127 127)⟩,⟨(R u84 Z1016 84),(R u107 Z2240 107),Z3555,(R (R Z5430 u86 86) u127 127)⟩,⟨Z1191,(R u49 Z2526 49),Z3873,(R (R Z5749 u93 93) u127 127)⟩,⟨(R u90 (R u84 Z1453 84) 90),Z2849,Z4696,Z6356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6612,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1585,(R u49 Z2902 49),(R Z4936 u127 127)⟩,⟨⟨(R (R Z613 u74 74) u80 80),Z7663,(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,Z2044,Z3279,(R Z5049 u126 126)⟩,⟨Z1050,(R u107 Z2276 107),Z3665,Z5527⟩,⟨(R Z1276 u26 26),(R Z2652 u20 20),Z4104,(R Z5780 u96 96)⟩⟩,⟨⟨⟨(R u84 Z175 84),Z6800,(R u84 Z175 84),(R u84 Z175 84)⟩,(R u16 Z1644 16),(R u43 Z3018 43),Z4974⟩,⟨(R u16 (R u8 Z785 8) 16),(R u102 Z2078 102),Z3325,Z5253⟩,⟨Z1150,(R u45 (R u43 Z2394 43) 45),Z3756,(R Z5658 u93 93)⟩,⟨Z1364,(R u113 Z2713 113),(R (R Z4330 u86 86) u96 96),(R (R Z5862 u126 126) u127 127)⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z6867,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,(R u43 Z1792 43),Z3104,(R Z5007 u93 93)⟩,⟨(R (R Z905 u20 20) u26 26),(R (R Z2206 u74 74) u110 110),Z3501,Z5298⟩,⟨Z1178,(R u113 Z2507 113),Z3830,(R (R Z5708 u93 93) u96 96)⟩,⟨Z1420,Z2816,(R Z4571 u96 96),Z6160⟩⟩,⟨⟨⟨(R u43 Z531 43),Z7415,(R u43 Z531 43),(R u43 Z531 43)⟩,(R Z1913 u38 38),Z3237,Z5026⟩,⟨(R u84 Z1020 84),(R u43 Z2244 43),Z3575,(R (R (R Z5454 u86 86) u93 93) u96 96)⟩,⟨Z1196,(R u49 Z2532 49),Z3877,(R Z5757 u96 96)⟩,⟨Z1477,Z2866,(R Z4704 u126 126),Z6396⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z6628,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1591,Z2952,(R (R Z4956 u86 86) u96 96)⟩,⟨⟨(R u45 Z634 45),Z7681,(R u45 Z634 45),(R u45 Z634 45)⟩,Z2054,Z3283,(R Z5053 u127 127)⟩,⟨Z1068,(R u45 Z2301 45),Z3684,(R Z5545 u96 96)⟩,⟨(R Z1306 u93 93),(R u84 Z2669 84),Z4111,(R (R Z5784 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6812,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u49 (R u1 Z1697 1) 49),Z3052,(R Z4978 u127 127)⟩,⟨(R u16 (R u8 Z795 8) 16),Z2092,Z3417,(R Z5262 u93 93)⟩,⟨Z1155,(R u109 (R u107 Z2421 107) 109),Z3763,(R Z5667 u96 96)⟩,⟨Z1371,(R u113 Z2726 113),Z4404,(R Z5866 u126 126)⟩⟩,⟨⟨⟨(R u16 (R u8 Z361 8) 16),Z6872,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,Z1837,(R (R (R Z3153 u93 93) u126 126) u127 127),(R (R Z5011 u93 93) u127 127)⟩,⟨Z936,(R u107 Z2227 107),Z3521,(R Z5305 u126 126)⟩,⟨Z1182,(R u113 Z2513 113),Z3854,(R (R Z5713 u93 93) u96 96)⟩,⟨(R (R Z1435 u20 20) u26 26),(R Z2834 u127 127),(R Z4580 u96 96),(R Z6196 u74 74)⟩⟩,⟨⟨⟨(R u107 Z548 107),Z7501,(R u107 Z548 107),(R u107 Z548 107)⟩,(R u102 (R u70 Z1979 70) 102),Z3267,Z5037⟩,⟨(R u84 Z1028 84),(R u43 Z2248 43),Z3591,(R (R Z5467 u86 86) u96 96)⟩,⟨Z1205,(R u113 Z2553 113),Z3881,(R Z5768 u96 96)⟩,⟨(R Z1490 u30 30),Z2873,(R (R Z4732 u126 126) u127 127),Z6464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z6708,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R (R Z1620 u93 93) u96 96) u127 127),(R u90 Z2976 90),(R Z4961 u86 86)⟩,⟨⟨Z767,Z7747,Z767,Z767⟩,(R u8 Z2058 8),(R (R (R Z3313 u96 96) u126 126) u127 127),(R Z5208 u86 86)⟩,⟨(R (R Z1094 u69 69) u93 93),(R u45 Z2311 45),Z3712,(R (R Z5549 u96 96) u126 126)⟩,⟨(R u94 (R u90 Z1344 90) 94),(R u84 Z2674 84),(R Z4212 u93 93),(R (R (R Z5788 u96 96) u126 126) u127 127)⟩⟩,⟨⟨⟨(R u8 Z308 8),Z6826,(R u8 Z308 8),(R u8 Z308 8)⟩,Z1731,Z3073,Z4997⟩,⟨(R u49 (R u1 Z846 1) 49),(R u109 (R u107 Z2141 107) 109),Z3467,(R Z5268 u96 96)⟩,⟨Z1161,(R (R Z2484 u80 80) u110 110),Z3773,(R (R Z5671 u96 96) u127 127)⟩,⟨Z1397,(R (R Z2782 u86 86) u126 126),(R (R Z4516 u93 93) u96 96),(R Z5870 u127 127)⟩⟩,⟨⟨⟨(R u1 Z414 1),Z7161,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1862,(R Z3182 u30 30),(R Z5016 u96 96)⟩,⟨(R Z960 u20 20),(R u107 Z2234 107),Z3540,(R (R Z5421 u86 86) u96 96)⟩,⟨Z1187,(R u113 Z2518 113),Z3861,(R Z5738 u93 93)⟩,⟨(R u90 Z1442 90),(R Z2838 u127 127),Z4604,Z6304⟩⟩,⟨⟨⟨(R u107 Z557 107),Z7577,(R u107 Z557 107),(R u107 Z557 107)⟩,(R u102 (R u70 Z1988 70) 102),Z3271,(R Z5041 u127 127)⟩,⟨(R u84 Z1034 84),(R u43 Z2252 43),Z3619,(R (R (R Z5471 u86 86) u96 96) u126 126)⟩,⟨Z1216,(R u49 Z2578 49),Z3885,(R (R Z5772 u96 96) u126 126)⟩,⟨Z1575,Z2881,(R Z4927 u96 96),Z6492⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14731 ok14731)
