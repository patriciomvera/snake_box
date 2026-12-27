import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s28017 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490145) (lf 8707800044979138199594) (lf 155653)) (node (lf 90068884478223274941366282) (lf 837753097870065688) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560262138234951729288) (lf 1008906378532012078) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16712016103) (lf 7674476113383164837896) (lf 16712016103) (lf 16712016103))) (node (node (lf 1006739467) (lf 112161125400604) (lf 1006739467) (lf 1006739467)) (node (lf 31339638464533) (lf 819754091852234780) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027448521) (lf 9371864823832450269238) (lf 14027448521) (lf 14027448521)) (node (lf 2023543) (lf 882793497290637324) (lf 2023543) (lf 2023543))) (node (node (lf 83417800140907063963435012) (lf 123158389325870) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638576115755) (lf 900806791724908574) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973286937) (lf 1004392885984198664) (lf 5973286937) (lf 5973286937)) (node (lf 3187075) (lf 1044923084413141012) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 1117015863829921888) (lf 1302559) (lf 1302559)) (node (lf 140200551866527) (lf 918844280247222312) (lf 140200551866527) (lf 140200551866527)) (node (lf 1013431976714764448) (lf 1062972118612672548) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326259) (lf 1098981673909780540) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1335443) (lf 3424633) (lf 1098981670956531768) (lf 1335443)) (node (lf 59926403915789) (lf 9371846792941266337816) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 1008922871206674478) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 7010501413119470108680) (lf 16040943787) (lf 16040943787))) (node (node (lf 81000834017453136196747268) (lf 107212987432990) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 134702859460757) (lf 1116992771199516700) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728707) (lf 9150539925943575281722) (lf 1728707) (lf 1728707)) (node (lf 66528306077753) (lf 6936741460621285212172) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 2080579607) (lf 918841538581725238) (lf 2080579607) (lf 2080579607)) (node (lf 9224227824150619963546) (lf 7822257243650597011486) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778267) (lf 116007872430092) (lf 778267) (lf 778267)) (node (lf 3195149) (lf 7674692292762348781588) (lf 3195149) (lf 3195149))) (node (node (lf 15100813471) (lf 1116976278524887064) (lf 15100813471) (lf 15100813471)) (node (lf 1663171) (lf 102258474074156) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 950373881993625642) (lf 1990887) (lf 1990887)) (node (lf 3408193) (lf 6936777502612443775012) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221568645) (lf 107212584632344) (lf 8781532987974186729532) (lf 13221568645)) (node (lf 30240126951443) (lf 819741997224149020) (lf 30240126951443) (lf 30240126951443)) (node (lf 8707854109071898132676) (lf 927840484519837748) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718415) (lf 1044909887320424456) (lf 17114718415) (lf 17114718415))) (node (node (lf 1171597) (lf 107214597963816) (lf 1171597) (lf 1171597)) (node (lf 105015642841255) (lf 927851479636181020) (lf 105015642841255) (lf 105015642841255)) (node (lf 729159) (lf 1008919572671742016) (lf 729159) (lf 729159)) (node (lf 16846315707) (lf 8707718963693170966540) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330573011789929414664) (lf 109964249595968) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4094074925) (lf 9371900839435329765406) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 1071979316391034894) (lf 2056395) (lf 2056395)) (node (lf 3440925) (lf 1098968479770247204) (lf 3440925) (lf 3440925))) (node (node (lf 98967120789636) (lf 900803493189976088) (lf 98967120789636) (lf 98967120789636)) (node (lf 8412634141899923931268) (lf 102258876825644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 116011630624824) (lf 7852564517) (lf 7852564517)) (node (lf 3457357) (lf 8560172045895129923620) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13355835527) (lf 1116999920173121560) (lf 13355835527) (lf 13355835527)) (node (lf 8929061900174174208146) (lf 139646432772124) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8781650092566125297862) (lf 7379535399074901999670) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121131061) (lf 8707800026287440527368) (lf 8121131061) (lf 8121131061))) (node (node (lf 1543675923) (lf 112161125400620) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136281) (lf 86864371712030) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728663) (lf 9371900864724097204300) (lf 1728663) (lf 1728663)) (node (lf 1148555360443678942) (lf 7010564466812788293646) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 3959660571) (lf 1117002671837872200) (lf 3959660571) (lf 3959660571)) (node (lf 69823350956087) (lf 1008905279020367912) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305037) (lf 103364831207484) (lf 15101305037) (lf 15101305037)) (node (lf 3211559) (lf 1098971778305130538) (lf 3211559) (lf 3211559))) (node (node (lf 1035927981061849222) (lf 1116976278525034520) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874309) (lf 1008919572671741996) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 1062972120357503038) (lf 16040927463) (lf 16040927463)) (node (lf 3359063) (lf 8707709970787567370278) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1106053) (lf 3178857) (lf 1098976173398360114) (lf 1106053)) (node (lf 128655344099490) (lf 9150422813661565763608) (lf 128655344099490) (lf 128655344099490)) (node (lf 5302231115) (lf 1116994970222805038) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899593) (lf 720657313366704136) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10403029131) (lf 116559171977244) (lf 10403029131) (lf 10403029131)) (node (lf 64325524299813) (lf 918833285130780700) (lf 64325524299813) (lf 64325524299813)) (node (lf 123709085556937) (lf 9150593966940080570422) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114800375) (lf 1071944681640542220) (lf 17114800375) (lf 17114800375))) (node (node (lf 117108257235091) (lf 98966985769012) (lf 117108257235091) (lf 117108257235091)) (node (lf 94905178124558541550600218) (lf 6715425577628246376478) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711885013) (lf 950362884595482632) (lf 16711885013) (lf 16711885013)) (node (lf 3285391) (lf 738671706507608084) (lf 3285391) (lf 3285391))) (node (node (lf 10551960982613777367054) (lf 1144050657881211000) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1144019321196298398) (lf 954875276826345512) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 827459) (lf 950362886608748582) (lf 827459) (lf 827459)) (node (lf 3408183) (lf 1062977066146562152) (lf 3408183) (lf 3408183)))) (node (node (node (lf 872488965) (lf 3219847) (lf 1062953972912341048) (lf 872488965)) (node (lf 25841409253391) (lf 8265069170114444247064) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947140) (lf 1144037459110920238) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 6936723444023752441864) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 918841536971112478) (lf 1171471) (lf 1171471)) (node (lf 1098981675319574676) (lf 954865381221548060) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 64327135043605) (lf 918844280247222336) (lf 64327135043605) (lf 64327135043605)) (node (lf 1121531563521933528) (lf 8707628891700623392780) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10671562903) (lf 1116999922186387510) (lf 10671562903) (lf 10671562903)) (node (lf 35738222026781) (lf 900806791725056030) (lf 35738222026781) (lf 35738222026781)) (node (lf 1007643) (lf 950367282910494732) (lf 1007643) (lf 1007643)) (node (lf 3326223) (lf 7674728321559367811092) (lf 3326223) (lf 3326223))) (node (node (lf 319523) (lf 6641539518842936737816) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 113254932529196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 1071972721200316458) (lf 1925283) (lf 1925283)) (node (lf 3547567) (lf 936838887815708708) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 89620398735384) (lf 8781695117560772362300) (lf 11074183301)) (node (lf 92487031319406406334308386) (lf 927828389891653660) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8707854107422429315212) (lf 1144013269854847028) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958097) (lf 7674692286165279014920) (lf 1958097) (lf 1958097))) (node (node (lf 14027071631) (lf 13086752808) (lf 14027071631) (lf 14027071631)) (node (lf 1107986125593821334) (lf 954875276826345500) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 679959) (lf 1117009263874179136) (lf 679959) (lf 679959)) (node (lf 8255348797) (lf 738678309348737038) (lf 8255348797) (lf 8255348797))) (node (node (lf 10330573028832560971784) (lf 113262784528448) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12685099188) (lf 98959536521256) (lf 12685099188) (lf 12685099188)) (node (lf 1810525) (lf 950362885400789012) (lf 1810525) (lf 1810525)) (node (lf 3359007) (lf 855775199403425830) (lf 3359007) (lf 3359007))) (node (node (lf 1026919682161262724) (lf 1143997876691861528) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5302198343) (lf 112155286831148) (lf 5302198343) (lf 5302198343)) (node (lf 15638241477) (lf 129757338239032) (lf 15638241477) (lf 15638241477)) (node (lf 3457359) (lf 6936741474914936373286) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1122313) (lf 107212987154460) (lf 1122313) (lf 1122313)) (node (lf 31339638579237) (lf 123151745122332) (lf 31339638579237) (lf 31339638579237)) (node (lf 8781650092016033906830) (lf 9371783759039157452854) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641320629) (lf 720654015100207116) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12013707411) (lf 116559171977260) (lf 12013707411) (lf 12013707411)) (node (lf 31339638497305) (lf 1008893184392364062) (lf 31339638497305) (lf 31339638497305)) (node (lf 2023623) (lf 8265096221399022469198) (lf 2023623) (lf 2023623)) (node (lf 9408965512754617893054) (lf 7231970431693979353102) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12550660251) (lf 954875284275494988) (lf 12550660251) (lf 12550660251)) (node (lf 34638576148527) (lf 1144014369366392872) (lf 34638576148527) (lf 34638576148527)) (node (lf 778319) (lf 122609506451536) (lf 778319) (lf 778319)) (node (lf 3162411) (lf 1098976176351641650) (lf 3162411) (lf 3162411))) (node (node (lf 31338833174537) (lf 7600869289869380583448) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135754527527676485877828) (lf 1117009263874179116) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911047) (lf 1062965524495695952) (lf 16040911047) (lf 16040911047)) (node (lf 3539287) (lf 6936777505910978658346) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 8781496953679609561138) (lf 1597573)) (node (lf 33538124898341) (lf 927825091357048856) (lf 33538124898341) (lf 33538124898341)) (node (lf 13758980235) (lf 113254932676654) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 87970057486344) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476787339) (lf 136352529055772) (lf 11476787339) (lf 11476787339)) (node (lf 103915996995749) (lf 1116991671687872540) (lf 103915996995749) (lf 103915996995749)) (node (lf 15101206733) (lf 918836583665762362) (lf 15101206733) (lf 15101206733)) (node (lf 16577880247) (lf 738667308461096972) (lf 16577880247) (lf 16577880247))) (node (node (lf 117110136283269) (lf 1116991671687872547) (lf 117110136283269) (lf 117110136283269)) (node (lf 103916399648939) (lf 8264952079822667284510) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101272217) (lf 1062965519663857672) (lf 15101272217) (lf 15101272217)) (node (lf 3350935) (lf 801722101290909716) (lf 3350935) (lf 3350935))) (node (node (lf 105014166282383) (lf 810731499300290584) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356260921) (lf 1008922871206674472) (lf 35738356260921) (lf 35738356260921)) (node (lf 942147) (lf 1062972118746890278) (lf 942147) (lf 942147)) (node (lf 3359035) (lf 7010510435711887654948) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409392645) (lf 3441021) (lf 1099008059235991608) (lf 1409392645)) (node (lf 34637770711055) (lf 9150539907251877609496) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886871749) (lf 7527091336166825705524) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307833233612) (lf 6936741458422261956616) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 9961593105863866925062) (lf 1008895937332641822) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 34638441930803) (lf 109955995140124) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762974708232082422267924) (lf 1117002666804314176) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 136905708339416) (lf 936825693676175372) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 12282159251) (lf 900827140340645946) (lf 12282159251) (lf 12282159251)) (node (lf 33539064438813) (lf 1008893184392560670) (lf 33539064438813) (lf 33539064438813)) (node (lf 1810635) (lf 1071979316256817164) (lf 1810635) (lf 1810635)) (node (lf 3375385) (lf 801730904363253796) (lf 3375385) (lf 3375385))) (node (node (lf 1368227) (lf 7822131139562495524888) (lf 1368227) (lf 1368227)) (node (lf 125907840344261) (lf 139646432821292) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 950362887414054962) (lf 1876069) (lf 1876069)) (node (lf 3260741) (lf 7231970443788607258660) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1105927) (lf 900827138058944536) (lf 7674728344649111994430) (lf 1105927)) (node (lf 100617462112403) (lf 1144001175226662940) (lf 100617462112403) (lf 100617462112403)) (node (lf 61028197556239) (lf 8265069185507607035956) (lf 61028197556239) (lf 61028197556239)) (node (lf 130857723298000) (lf 9002857859474782650376) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1319053) (lf 139651063988264) (lf 1319053) (lf 1319053)) (node (lf 31339772813353) (lf 1008919572671741980) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511432038938879508502) (lf 1144050653250650176) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 7852630077) (lf 1062937482520002574) (lf 7852630077) (lf 7852630077))) (node (node (lf 720660063086346376) (lf 123158389325888) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1548468) (lf 123151745122344) (lf 1548468) (lf 1548468)) (node (lf 6510321693) (lf 1098994317488193556) (lf 6510321693) (lf 6510321693)) (node (lf 3490079) (lf 801734202898137130) (lf 3490079) (lf 3490079))) (node (node (lf 88859811084653856798556166) (lf 927825091356885016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503843527) (lf 136347495432236) (lf 15503843527) (lf 15503843527)) (node (lf 15906676901) (lf 1044951124644003900) (lf 15906676901) (lf 15906676901)) (node (lf 3244369) (lf 936839987327336486) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9740205152082650513412) (lf 98966985670684) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 33538661834773) (lf 100059182383132) (lf 33538661834773) (lf 33538661834773)) (node (lf 53331750412361) (lf 954863182198341686) (lf 53331750412361) (lf 53331750412361)) (node (lf 136905641074869) (lf 720657313635139596) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 46730922074131) (lf 136352529055788) (lf 46730922074131) (lf 46730922074131)) (node (lf 66524816023593) (lf 86865713922078) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777753) (lf 9150593983432754987092) (lf 1777753) (lf 1777753)) (node (lf 8523817057) (lf 8781505941087655018510) (lf 8523817057) (lf 8523817057))) (node (node (lf 15944730714125) (lf 954876383787122766) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705583) (lf 1144016568389681192) (lf 69823216705583) (lf 69823216705583)) (node (lf 1827023) (lf 130856850292846) (lf 1827023) (lf 1827023)) (node (lf 3457325) (lf 129753110380600) (lf 3457325) (lf 3457325))) (node (node (lf 57728185999397) (lf 9371756720948718764056) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135754527527676485861384) (lf 1144050653250650156) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9076870068535266164902) (lf 1071986467847127148) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473755) (lf 7010609518202224869418) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597575) (lf 3277173) (lf 936852081955274808) (lf 1597575)) (node (lf 59927477723179) (lf 1143997876692058136) (lf 59927477723179) (lf 59927477723179)) (node (lf 1679437) (lf 139646432968750) (lf 1679437) (lf 1679437)) (node (lf 16846266603) (lf 1062937482117349384) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155085) (lf 107212987236382) (lf 1155085) (lf 1155085)) (node (lf 134702322573477) (lf 900819985864507420) (lf 134702322573477) (lf 134702322573477)) (node (lf 1712329) (lf 1116994970222854202) (lf 1712329) (lf 1712329)) (node (lf 9372063017957968363702) (lf 8560027917512914272268) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 7822230218758660702340) (lf 878304194132918326) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 102816351084699) (lf 8264961087021922041886) (lf 102816351084699) (lf 102816351084699)) (node (lf 778333) (lf 1004392886252634124) (lf 778333) (lf 778333)) (node (lf 3211529) (lf 936830091722686484) (lf 3211529) (lf 3211529))) (node (node (lf 8191210140627843072142) (lf 918817891967795224) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1441187619047702584) (lf 1144037459110920232) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 1004406082405629994) (lf 1990885) (lf 1990885)) (node (lf 3522875) (lf 7674611236765148987428) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630683653) (lf 3506559) (lf 9002866895261339729980) (lf 4630683653)) (node (lf 11142328850567594852366) (lf 9372062965723380514840) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306960629957) (lf 8264979113515059462196) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718443) (lf 7674647250169005228040) (lf 17114718443) (lf 17114718443))) (node (node (lf 13892706439) (lf 10939105320) (lf 13892706439) (lf 13892706439)) (node (lf 65424633258023) (lf 123151745286172) (lf 65424633258023) (lf 65424633258023)) (node (lf 9003002018649834406036) (lf 1008918473160097856) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1007675) (lf 7674692288364302270476) (lf 1007675) (lf 1007675))) (node (node (lf 6715326495144419672198) (lf 1008908582051905594) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362575925) (lf 7822338308443889827870) (lf 4362575925) (lf 4362575925)) (node (lf 1826971) (lf 122605076414478) (lf 1826971) (lf 1826971)) (node (lf 3490073) (lf 936838893184614436) (lf 3490073) (lf 3490073))) (node (node (lf 29140078370853) (lf 83565836828696) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907571875973) (lf 1116991671687872556) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258149) (lf 1098994319501459506) (lf 7047258149) (lf 7047258149)) (node (lf 3424585) (lf 8781496945983028166692) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9597689991) (lf 927848735823216664) (lf 8781713133058793504830) (lf 9597689991)) (node (lf 133603213631667) (lf 4295295004) (lf 133603213631667) (lf 133603213631667)) (node (lf 100949364644900102929432590) (lf 9371900851529957670964) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315699) (lf 7674728314962298044424) (lf 16846315699) (lf 16846315699))) (node (node (lf 1712265) (lf 10939269164) (lf 1712265) (lf 1712265)) (node (lf 35737953558553) (lf 1144030862041055260) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023641) (lf 9371954905720602493000) (lf 2023641) (lf 2023641)) (node (lf 115457101795695841518534718) (lf 6936723447322287325198) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 972865490711134344) (lf 139651063988288) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 35738356244511) (lf 4295344168) (lf 35738356244511) (lf 35738356244511)) (node (lf 761933) (lf 122606956314666) (lf 761933) (lf 761933)) (node (lf 3260709) (lf 882798996190953514) (lf 3260709) (lf 3260709))) (node (node (lf 100066766635142) (lf 810731499300438040) (lf 100066766635142) (lf 100066766635142)) (node (lf 57729259987013) (lf 1144024264971190316) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 1098981670956720188) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 7010609516003201613862) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10268778629) (lf 107214866432028) (lf 10268778629) (lf 10268778629)) (node (lf 64324987412501) (lf 116553870065692) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709085573325) (lf 7527172402059630149686) (lf 123709085573325) (lf 123709085573325)) (node (lf 1117027414004367540) (lf 765699906978791436) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 46730922074117) (lf 10939269166) (lf 46730922074117) (lf 46730922074117)) (node (lf 1531963) (lf 810734797835321374) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 14966587475) (lf 5973385241) (lf 5973385241)) (node (lf 991297) (lf 801728704534691860) (lf 991297) (lf 991297))) (node (node (lf 10478164998020038606868) (lf 1008922875703066708) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 69823216672799) (lf 116553870213160) (lf 69823216672799) (lf 69823216672799)) (node (lf 12986944728738600517712) (lf 950362886474530852) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162419) (lf 936852087324147772) (lf 3162419) (lf 3162419))) (node (node (lf 1400875) (lf 7527091320773662916632) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 1116991671687872558) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282196222757368004648) (lf 720652915320127496) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3375457) (lf 8707709972986590625834) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 8707908131370195288106) (lf 90119)) (node (lf 90068884532266470469812234) (lf 7379535382582227583000) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8560262142083443769480) (lf 1116992771199516718) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835915977) (lf 8707493781512778776584) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 2885787659) (lf 112163272884252) (lf 2885787659) (lf 2885787659)) (node (lf 64325255864357) (lf 837768490630152220) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101206735) (lf 8265069186607118663734) (lf 15101206735) (lf 15101206735)) (node (lf 8121147447) (lf 936836692819181580) (lf 8121147447) (lf 8121147447))) (node (node (lf 83418980840614172431630340) (lf 136352529055790) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94902964506261946789871642) (lf 1008893184392413214) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8120901657) (lf 1004393985495842824) (lf 8120901657) (lf 8120901657)) (node (lf 3195139) (lf 1062937482922655764) (lf 3195139) (lf 3195139))) (node (node (lf 10551960965571011592206) (lf 1117015865977405536) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140200551833759) (lf 927851479636181032) (lf 140200551833759) (lf 140200551833759)) (node (lf 1013431976714698912) (lf 1071979317867429924) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3424565) (lf 1062957274937262148) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597587) (lf 3449251) (lf 882809985133166648) (lf 1597587)) (node (lf 59927477723149) (lf 7822338305145354944536) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535388872717) (lf 1117009263874179118) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846250155) (lf 7231862342004387381256) (lf 16846250155) (lf 16846250155))) (node (node (lf 13758472331) (lf 900809546275553310) (lf 13758472331) (lf 13758472331)) (node (lf 134702322458773) (lf 1144014369366392860) (lf 134702322458773) (lf 134702322458773)) (node (lf 1990867) (lf 9150593969139103825978) (lf 1990867) (lf 1990867)) (node (lf 8121032761) (lf 7010528436916257636364) (lf 8121032761) (lf 8121032761))) (node (node (lf 3691192343) (lf 927848737836482614) (lf 3691192343) (lf 3691192343)) (node (lf 9224218816401005428890) (lf 8264979101420431556638) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 680011) (lf 950362884863918092) (lf 680011) (lf 680011)) (node (lf 3244301) (lf 8560136008302017871892) (lf 3244301) (lf 3244301))) (node (node (lf 15100813465) (lf 1143997876691763224) (lf 15100813465) (lf 15100813465)) (node (lf 1613893) (lf 4295344172) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 1044951123436044330) (lf 1892547) (lf 1892547)) (node (lf 3440961) (lf 9002812838871671652388) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000375941) (lf 819744752580083736) (lf 8560226102284798001212) (lf 10000375941)) (node (lf 32439284424723) (lf 86865713807388) (lf 32439284424723) (lf 32439284424723)) (node (lf 8117504253868195217548) (lf 954862082686713908) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144045712696983758) (lf 1062924286098341896) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10805698697) (lf 102265520603176) (lf 10805698697) (lf 10805698697)) (node (lf 855784546461073558) (lf 1008916274136809500) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 974937) (lf 1117005965339246656) (lf 974937) (lf 974937)) (node (lf 16846250171) (lf 8707800028486463782924) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330573028832560988180) (lf 112161125400640) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4094074909) (lf 9150593953745941037086) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 950352989795991572) (lf 1663131) (lf 1663131)) (node (lf 3473693) (lf 765703206855852070) (lf 3473693) (lf 3473693))) (node (node (lf 125356406513826) (lf 954846689523728408) (lf 125356406513826) (lf 125356406513826)) (node (lf 8412670170696942895236) (lf 1008908577555300396) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 114354779979832) (lf 6778560549) (lf 6778560549)) (node (lf 3359055) (lf 8707800041680603316260) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208417415) (lf 1144003925751349272) (lf 11208417415) (lf 11208417415)) (node (lf 8929061901273685835922) (lf 3087368220) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8191291231262545068174) (lf 7600896327959819272246) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7852433461) (lf 8781587002582412951560) (lf 7852433461) (lf 7852433461))) (node (node (lf 3422724115) (lf 112163272884268) (lf 3422724115) (lf 3422724115)) (node (lf 35737953542185) (lf 86864505929758) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827015) (lf 9150593979034708475980) (lf 1827015) (lf 1827015)) (node (lf 1148555360443547838) (lf 846754799298215950) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 3959676955) (lf 1144024269602144328) (lf 3959676955) (lf 3959676955)) (node (lf 35738356146207) (lf 100059853537320) (lf 35738356146207) (lf 35738356146207)) (node (lf 14832804045) (lf 122608164274236) (lf 14832804045) (lf 14832804045)) (node (lf 3260711) (lf 97867272749106) (lf 3260711) (lf 3260711))) (node (node (lf 31338833174565) (lf 6715425574329711493144) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120437257) (lf 1117005965339246636) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 950373883738456132) (lf 16577798375) (lf 16577798375)) (node (lf 3408215) (lf 8781496947082539794470) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138821) (lf 3211625) (lf 7010609522600271380530) (lf 1138821)) (node (lf 128654337392778) (lf 9371783742546483036184) (lf 128654337392778) (lf 128654337392778)) (node (lf 7181295691) (lf 1144016568389681198) (lf 7181295691) (lf 7181295691)) (node (lf 16712016073) (lf 7674512142180183867400) (lf 16712016073) (lf 16712016073))) (node (node (lf 11476770955) (lf 116561319460892) (lf 11476770955) (lf 11476770955)) (node (lf 64325524299797) (lf 927840484519739420) (lf 64325524299797) (lf 64325524299797)) (node (lf 14027432137) (lf 9371954895824997842998) (lf 14027432137) (lf 14027432137)) (node (lf 16712130791) (lf 1098966279404814348) (lf 16712130791) (lf 16712130791))) (node (node (lf 117110136283283) (lf 107214463828020) (lf 117110136283283) (lf 117110136283283)) (node (lf 105016045559987) (lf 6862999530218191224862) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564368537) (lf 1004406080123928584) (lf 14564368537) (lf 14564368537)) (node (lf 3293443) (lf 6936714443421567451156) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572064459407374) (lf 711652306021744664) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 139650796044446) (lf 1117004865827602472) (lf 139650796044446) (lf 139650796044446)) (node (lf 827427) (lf 1004406082137194534) (lf 827427) (lf 827427)) (node (lf 3424567) (lf 1099005863165591656) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409359877) (lf 3375485) (lf 936856480001851448) (lf 1409359877)) (node (lf 61026049810471) (lf 9150512885654113337368) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344237589254090412032012) (lf 1144050653250650158) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315497005) (lf 7010510420318724866056) (lf 7315497005) (lf 7315497005))) (node (node (lf 43432789794823) (lf 927848736225869854) (lf 43432789794823) (lf 43432789794823)) (node (lf 1098977826827436180) (lf 1008908577555300380) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 102762974726248130400632900) (lf 927851479636181056) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905708437736) (lf 846753699786588172) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10268893319) (lf 1144021519950659638) (lf 10268893319) (lf 10268893319)) (node (lf 4362575931) (lf 918821190502973470) (lf 4362575931) (lf 4362575931)) (node (lf 104576584825608356753915930) (lf 950373879980359692) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3178773) (lf 9002947938064399990804) (lf 3178773) (lf 3178773))) (node (node (lf 352291) (lf 6715326495137909162008) (lf 352291) (lf 352291)) (node (lf 97926681115941660810297348) (lf 116553870065708) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 1071979318270083114) (lf 1990851) (lf 1990851)) (node (lf 3178821) (lf 1062939679261130788) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221666949) (lf 83567380529176) (lf 8781713131959281877052) (lf 13221666949)) (node (lf 92487031301390908245950482) (lf 954849988058529820) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707854109071898083468) (lf 9150485879449511854132) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941737) (lf 8560136001704948105224) (lf 1941737) (lf 1941737))) (node (node (lf 1712271) (lf 109964249595944) (lf 1712271) (lf 1712271)) (node (lf 1107989974220062870) (lf 1117004865827602460) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 974919) (lf 1144030862041055296) (lf 974919) (lf 974919)) (node (lf 958573) (lf 765699907113009166) (lf 958573) (lf 958573))) (node (node (lf 88520954929301) (lf 116559171977280) (lf 88520954929301) (lf 88520954929301)) (node (lf 12685099188) (lf 100059182366760) (lf 12685099188) (lf 12685099188)) (node (lf 6510321749) (lf 846758100181942292) (lf 6510321749) (lf 6510321749)) (node (lf 3408159) (lf 936839992696242214) (lf 3408159) (lf 3408159))) (node (node (lf 1368103) (lf 83565971079192) (lf 1368103) (lf 1368103)) (node (lf 13893181639) (lf 113254932676652) (lf 13893181639) (lf 13893181639)) (node (lf 15638241445) (lf 134154579509304) (lf 15638241445) (lf 15638241445)) (node (lf 3490127) (lf 6936777503711955402790) (lf 3490127) (lf 3490127)))) (node (node (node (lf 40134926082057) (lf 10939072540) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339638579221) (lf 136347495268380) (lf 31339638579221) (lf 31339638579221)) (node (lf 1712209) (lf 900819985864589366) (lf 1712209) (lf 1712209)) (node (lf 134706483601589) (lf 6051171644292049518604) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12013723795) (lf 116561319460908) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119913) (lf 1116979577059868702) (lf 66524279119913) (lf 66524279119913)) (node (lf 1630359) (lf 9150539936938691559502) (lf 1630359) (lf 1630359)) (node (lf 1040505) (lf 8560136005003482988558) (lf 1040505) (lf 1040505))) (node (node (lf 12550627475) (lf 1008918479804039244) (lf 12550627475) (lf 12550627475)) (node (lf 34638576148511) (lf 102258876825640) (lf 34638576148511) (lf 34638576148511)) (node (lf 1040479) (lf 127558315409512) (lf 1040479) (lf 1040479)) (node (lf 3244331) (lf 103364830920760) (lf 3244331) (lf 3244331))) (node (node (lf 57728185999399) (lf 7822230218754297856024) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135164195684672269221896) (lf 1144030862041055276) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911015) (lf 1062977069569114216) (lf 16040911015) (lf 16040911015)) (node (lf 3359067) (lf 846770192461004842) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138823) (lf 3342703) (lf 9002857882564526833714) (lf 1138823)) (node (lf 24741897609229) (lf 954846689523925016) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772278987) (lf 116553870213166) (lf 15772278987) (lf 15772278987)) (node (lf 7315742763) (lf 846764700003172360) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476885643) (lf 139648916504604) (lf 11476885643) (lf 11476885643)) (node (lf 103915996995733) (lf 1144013269854748700) (lf 103915996995733) (lf 103915996995733)) (node (lf 1712333) (lf 927843783054721082) (lf 1712333) (lf 1712333)) (node (lf 17114783975) (lf 6936714439023520940044) (lf 17114783975) (lf 17114783975))) (node (node (lf 810731505810817156) (lf 1116991671687995444) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015911276715) (lf 9150395795362336374814) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711885001) (lf 950340894631034892) (lf 16711885001) (lf 16711885001)) (node (lf 3514795) (lf 6936777493816350752788) (lf 3514795) (lf 3514795))) (node (node (lf 8191075032088930599054) (lf 819738698689249304) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592317) (lf 1117009263874179112) (lf 4362592317) (lf 4362592317)) (node (lf 106994141370981130044981282) (lf 950357389318963242) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391803) (lf 8707610890496253411364) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483134469) (lf 3539325) (lf 7231979464182001549372) (lf 2483134469)) (node (lf 61027123585063) (lf 9371900836136794882072) (lf 61027123585063) (lf 61027123585063)) (node (lf 112713566560397) (lf 8264961099116549947444) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 7231889363602151653384) (lf 1957999) (lf 1957999))) (node (node (lf 10671480971) (lf 1008913529518686238) (lf 10671480971) (lf 10671480971)) (node (lf 31339772796967) (lf 112155286831132) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470204565) (lf 1144024264971190336) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905574121688) (lf 1062926485121597452) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10671546503) (lf 918841538850160698) (lf 10671546503) (lf 10671546503)) (node (lf 4094124077) (lf 1116979577060065310) (lf 4094124077) (lf 4094124077)) (node (lf 2056413) (lf 1098994316951322636) (lf 2056413) (lf 2056413)) (node (lf 3408153) (lf 90170691354660) (lf 3408153) (lf 3408153))) (node (node (lf 1400995) (lf 8264852997332330070040) (lf 1400995) (lf 1400995)) (node (lf 112713432342661) (lf 98960341893164) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315726437) (lf 846774592856358962) (lf 7315726437) (lf 7315726437)) (node (lf 3293509) (lf 7674692301558441803812) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1006706695) (lf 918823944382414872) (lf 8560172060188781084734) (lf 1006706695)) (node (lf 133602945179827) (lf 2953117724) (lf 133602945179827) (lf 133602945179827)) (node (lf 100949364644900102929465414) (lf 9150512901047276126260) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7852679219) (lf 7231979435594699227144) (lf 7852679219) (lf 7852679219))) (node (node (lf 1712269) (lf 98966985670700) (lf 1712269) (lf 1712269)) (node (lf 31339772813337) (lf 1117005965339246620) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777875) (lf 8265060189303468556360) (lf 1777875) (lf 1777875)) (node (lf 14020074998952721350716) (lf 1098966279539032078) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 7969714099905612644488) (lf 136350381572160) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1564735) (lf 136347495268392) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 116009483894820) (lf 6241820749) (lf 6241820749)) (node (lf 3522847) (lf 93469226237994) (lf 3522847) (lf 3522847))) (node (node (lf 88859811120682653817520134) (lf 1008889885857513496) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893165191) (lf 139646432968748) (lf 13893165191) (lf 13893165191)) (node (lf 16443547845) (lf 1062965523153518652) (lf 16443547845) (lf 16443547845)) (node (lf 3342673) (lf 1044926379994841126) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79791760605869319544422404) (lf 100066497314844) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 64325524299827) (lf 102258474074140) (lf 64325524299827) (lf 64325524299827)) (node (lf 53331750395977) (lf 1008906378532094006) (lf 53331750395977) (lf 53331750395977)) (node (lf 134705544077493) (lf 6936642381429482881036) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46731190509587) (lf 107214597963822) (lf 46731190509587) (lf 46731190509587)) (node (lf 66524816023577) (lf 918821190502809630) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510288981) (lf 9371954912317672259668) (lf 6510288981) (lf 6510288981)) (node (lf 8523817025) (lf 738678309751390228) (lf 8523817025) (lf 8523817025))) (node (node (lf 33537050976269) (lf 1008919579315667022) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823216705567) (lf 109955995140136) (lf 69823216705567) (lf 69823216705567)) (node (lf 2089183) (lf 1004393987374891044) (lf 2089183) (lf 2089183)) (node (lf 3440943) (lf 134151156957240) (lf 3440943) (lf 3440943))) (node (node (lf 57727112224777) (lf 6863008534118911098904) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614661) (lf 837768490630152238) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 1071986468652433516) (lf 1908841) (lf 1908841)) (node (lf 3490139) (lf 7231970447087142141994) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 1044938474622779448) (lf 1204363)) (node (lf 59926403964941) (lf 7527172385566955733016) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388921869) (lf 927851479636181038) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726059) (lf 1098966279136378888) (lf 15906726059) (lf 15906726059))) (node (node (lf 42333143932939) (lf 878301993499017246) (lf 42333143932939) (lf 42333143932939)) (node (lf 134702322573461) (lf 918834384642424860) (lf 134702322573461) (lf 134702322573461)) (node (lf 1843409) (lf 1144016568389730362) (lf 1843409) (lf 1843409)) (node (lf 2039929) (lf 8707601870102859120652) (lf 2039929) (lf 2039929))) (node (node (lf 954862087049461892) (lf 100066497396790) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 7010609527555859234970) (lf 9150404802561591132190) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 761931) (lf 950350790235832332) (lf 761931) (lf 761931)) (node (lf 3293449) (lf 1098959680723943444) (lf 3293449) (lf 3293449))) (node (node (lf 8191210140077751713934) (lf 927825091356753944) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 565315) (lf 1144050653250650152) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 950363986388828202) (lf 1876163) (lf 1876163)) (node (lf 3178813) (lf 8560054952304818077732) (lf 3178813) (lf 3178813)))) (node (node (node (lf 4630814725) (lf 89620398440472) (lf 7674728343549600366652) (lf 4630814725)) (node (lf 11142328850567594819598) (lf 86864103194652) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121509793800333) (lf 9150422829054728552500) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943823) (lf 846751500763332616) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892837519) (lf 13086588968) (lf 13892837519) (lf 13892837519)) (node (lf 93694038668630720082395158) (lf 136347495432220) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9002984002601856041108) (lf 1117004865827602496) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114816755) (lf 8560136003903971360780) (lf 17114816755) (lf 17114816755))) (node (node (lf 1253401) (lf 1008913531397734458) (lf 1253401) (lf 1253401)) (node (lf 35738221912093) (lf 9371864810638310735902) (lf 35738221912093) (lf 35738221912093)) (node (lf 1728715) (lf 1004406080526581774) (lf 1728715) (lf 1728715)) (node (lf 3522841) (lf 1044925284241702948) (lf 3522841) (lf 3522841))) (node (node (lf 88255274378863047984037892) (lf 810731499300388888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377247941) (lf 100059853537324) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693637) (lf 116011093688376) (lf 7315693637) (lf 7315693637)) (node (lf 3457353) (lf 9002857874867945439268) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11208302727) (lf 1008895936929988632) (lf 8707908145663846449220) (lf 11208302727)) (node (lf 6863008549520194945170) (lf 112155286634524) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 100949364644899552838074382) (lf 9150593965840568942644) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9224480056519836713138) (lf 8560172030501967134728) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1712289) (lf 13086752812) (lf 1712289) (lf 1712289)) (node (lf 66524816023607) (lf 1117015860944044060) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777815) (lf 9372062992111659581512) (lf 1777815) (lf 1777815)) (node (lf 140204578889919) (lf 7010510423617259749390) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 972865490711117960) (lf 918844288233209928) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 69823350956091) (lf 123151745138728) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241755165) (lf 14966587448) (lf 6241755165) (lf 6241755165)) (node (lf 3309861) (lf 936842191719497770) (lf 3309861) (lf 3309861))) (node (node (lf 126456052375714) (lf 837753097467314200) (lf 126456052375714) (lf 126456052375714)) (node (lf 40136939708425) (lf 927853678659469356) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 1098994320172548156) (lf 7449944167) (lf 7449944167)) (node (lf 3473749) (lf 7231970444888118886438) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13490004101) (lf 10939269148) (lf 13490004101) (lf 13490004101)) (node (lf 33538930286629) (lf 123151745138716) (lf 33538930286629) (lf 33538930286629)) (node (lf 14027448525) (lf 8265042165009354391606) (lf 14027448525) (lf 14027448525)) (node (lf 9150688575524852891828) (lf 801728703997820940) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 46732801155093) (lf 13086752814) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638710399027) (lf 819741997224280094) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510288969) (lf 950336496316022792) (lf 6510288969) (lf 6510288969)) (node (lf 794689) (lf 87970862792724) (lf 794689) (lf 794689))) (node (node (lf 10478164998020038606860) (lf 1008922877850550356) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 69823216607263) (lf 123151745286184) (lf 69823216607263) (lf 69823216607263)) (node (lf 123709622460577) (lf 1004406082002976804) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227955) (lf 1044938478381236284) (lf 3227955) (lf 3227955))) (node (node (lf 32438747504683) (lf 8264961083723387158552) (lf 32438747504683) (lf 32438747504683)) (node (lf 8560262142083443769540) (lf 837769590141796398) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282128667113555558440) (lf 6051162634893771505672) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3408225) (lf 8781496949281563050026) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155659) (lf 3309923) (lf 846774590507515954) (lf 155659)) (node (lf 90068884532267569981440010) (lf 7822257240352062128152) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8560262142083443753096) (lf 102258876825646) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16712016101) (lf 6936615357632695353352) (lf 16712016101) (lf 16712016101))) (node (node (lf 2885804043) (lf 113260637044764) (lf 2885804043) (lf 2885804043)) (node (lf 64325255864341) (lf 98960341893148) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101206735) (lf 8265096208204882935862) (lf 15101206735) (lf 15101206735)) (node (lf 8523800631) (lf 1044923083876270092) (lf 8523800631) (lf 8523800631))) (node (node (lf 83418980840616371454885892) (lf 139651063988270) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 94905178124558541550665770) (lf 1116979577059917854) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101272277) (lf 950352988990685192) (lf 15101272277) (lf 15101272277)) (node (lf 3227907) (lf 1098966279941685268) (lf 3227907) (lf 3227907))) (node (node (lf 10551960982613777399830) (lf 1144037461594194016) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105015844192414) (lf 1008916274136809512) (lf 105015844192414) (lf 105015844192414)) (node (lf 1013431976446263456) (lf 950352991003951142) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3506485) (lf 1098986071956291652) (lf 3506485) (lf 3506485)))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 936853181466918968) (lf 7158066364012550996100)) (node (lf 11068532865973856059404) (lf 9150503878454858579992) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928820162573) (lf 1144030862041055278) (lf 59928820162573) (lf 59928820162573)) (node (lf 15772246187) (lf 7674584199774221926408) (lf 15772246187) (lf 15772246187))) (node (node (lf 13758472325) (lf 900827138461597726) (lf 13758472325) (lf 13758472325)) (node (lf 846776247694688404) (lf 102258876825628) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728659) (lf 9371954898024021098554) (lf 1728659) (lf 1728659)) (node (lf 113643491687329514818043960) (lf 7674611223571009454092) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3691241495) (lf 1008906383028650038) (lf 3691241495) (lf 3691241495)) (node (lf 1548349) (lf 9150422816960100646942) (lf 1548349) (lf 1548349)) (node (lf 679963) (lf 1004406080392364044) (lf 679963) (lf 679963)) (node (lf 3211535) (lf 8707709960891962720276) (lf 3211535) (lf 3211535))) (node (node (lf 123156108132504) (lf 711652306961285144) (lf 123156108132504) (lf 123156108132504)) (node (lf 46734412161093) (lf 109955994992684) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 1062965521945559082) (lf 1990891) (lf 1990891)) (node (lf 3506497) (lf 846766893926121508) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074117765) (lf 878304192119652376) (lf 8707800054874742849596) (lf 11074117765)) (node (lf 63225878470707) (lf 900806791724777500) (lf 63225878470707) (lf 63225878470707)) (node (lf 8707800064226900869260) (lf 1008905279020466228) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958125) (lf 7010609499510527197192) (lf 1958125) (lf 1958125))) (node (node (lf 1171593) (lf 107214866432040) (lf 1171593) (lf 1171593)) (node (lf 1107989974220161190) (lf 1117002666804314140) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 729111) (lf 1144027563506122816) (lf 729111) (lf 729111)) (node (lf 1007733) (lf 8707908114877520871436) (lf 1007733) (lf 1007733))) (node (node (lf 84628054252196339615170568) (lf 112163272884288) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4094009373) (lf 9371954882630858309662) (lf 4094009373) (lf 4094009373)) (node (lf 2056347) (lf 950357387842568212) (lf 2056347) (lf 2056347)) (node (lf 3490077) (lf 91270202982438) (lf 3490077) (lf 3490077))) (node (node (lf 125355399856260) (lf 1008889885857480728) (lf 125355399856260) (lf 125355399856260)) (node (lf 8412670172895966150788) (lf 1116994970222805036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 127558314950712) (lf 15906709733) (lf 15906709733)) (node (lf 3408207) (lf 8707908128071660404772) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13356032135) (lf 1144021517937393688) (lf 13356032135) (lf 13356032135)) (node (lf 1482805) (lf 4295327772) (lf 1482805) (lf 1482805)) (node (lf 8781650092566125297806) (lf 8264979114614571089974) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 112434528969722038816768052) (lf 9002947931467330224136) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10134659219) (lf 113260637044780) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542169) (lf 819741997224230942) (lf 35737953542169) (lf 35737953542169)) (node (lf 2023647) (lf 9371954907919625748556) (lf 2023647) (lf 2023647)) (node (lf 1148555359906676926) (lf 855761998687174670) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10671579283) (lf 927853686511222860) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956079) (lf 1008906378532012072) (lf 69823350956079) (lf 69823350956079)) (node (lf 123160135106764) (lf 122608298491966) (lf 123160135106764) (lf 123160135106764)) (node (lf 3326247) (lf 846774597218435122) (lf 3326247) (lf 3326247))) (node (node (lf 22542605918217) (lf 810731500105793560) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 1144027563506122796) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 1062965523690389572) (lf 15638257863) (lf 15638257863)) (node (lf 3424599) (lf 9002857875967457067046) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 8560136024794692288562) (lf 1204357)) (node (lf 1053944578863022218) (lf 900803493190172696) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893214411) (lf 109955995140142) (lf 13893214411) (lf 13893214411)) (node (lf 1117020816129425608) (lf 738678308946083848) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13624254603) (lf 123156241842204) (lf 13624254603) (lf 13624254603)) (node (lf 64324987297813) (lf 954862082686615580) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027432137) (lf 9372062982216054931510) (lf 14027432137) (lf 14027432137)) (node (lf 16712130743) (lf 6125057699778824273932) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108257235077) (lf 1008905283517022260) (lf 117108257235077) (lf 117108257235077)) (node (lf 105016045559979) (lf 810734798640676894) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101272265) (lf 1004417075240370184) (lf 15101272265) (lf 15101272265)) (node (lf 3318163) (lf 9002749779680795328532) (lf 3318163) (lf 3318163))) (node (node (lf 88521357582479) (lf 83565836730392) (lf 88521357582479) (lf 88521357582479)) (node (lf 139650796011678) (lf 1008919572671741992) (lf 139650796011678) (lf 139650796011678)) (node (lf 942183) (lf 1044957720237375526) (lf 942183) (lf 942183)) (node (lf 3506487) (lf 1099008062188847212) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2483101701) (lf 3391869) (lf 1062957271447273528) (lf 2483101701)) (node (lf 34637770743823) (lf 9371873814539030609944) (lf 34637770743823) (lf 34637770743823)) (node (lf 100344827939109294114947084) (lf 6863008549512073887796) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726093) (lf 7674593206973476683784) (lf 15906726093) (lf 15906726093))) (node (node (lf 43433863667727) (lf 954852741804097566) (lf 43433863667727) (lf 43433863667727)) (node (lf 1098981675319459988) (lf 1116994970222805020) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 102762089264516544363790356) (lf 954873077803057216) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905708437720) (lf 855760899175546892) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 12282175639) (lf 102265520652346) (lf 12282175639) (lf 12282175639)) (node (lf 33539064504349) (lf 927828389891932190) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827037) (lf 1062965519932293132) (lf 1827037) (lf 1827037)) (node (lf 3277077) (lf 747687708834709540) (lf 3277077) (lf 3277077))) (node (node (lf 417827) (lf 6862900447727854010392) (lf 417827) (lf 417827)) (node (lf 97926681115943859833552900) (lf 123151745138732) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 1098994318964588586) (lf 1990819) (lf 1990819)) (node (lf 3195205) (lf 1098968476816965668) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221798021) (lf 107212584779800) (lf 9003074060844199149628) (lf 13221798021)) (node (lf 92487031319405306755432466) (lf 1008893184392282140) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 44535523139655) (lf 7822338320538517733428) (lf 44535523139655) (lf 44535523139655)) (node (lf 1941713) (lf 8707709954294892953608) (lf 1941713) (lf 1941713))) (node (node (lf 10805682313) (lf 123158389325864) (lf 10805682313) (lf 10805682313)) (node (lf 9076653868811560468630) (lf 1144026463994478620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 581655) (lf 1117015860944044096) (lf 581655) (lf 581655)) (node (lf 958525) (lf 87970460139534) (lf 958525) (lf 958525))) (node (node (lf 88520954912905) (lf 116561319460928) (lf 88520954912905) (lf 88520954912905)) (node (lf 1548474) (lf 4295327784) (lf 1548474) (lf 1548474)) (node (lf 6510321741) (lf 950367283447365652) (lf 6510321741) (lf 6510321741)) (node (lf 3440927) (lf 1062940782262845478) (lf 3440927) (lf 3440927))) (node (node (lf 30239724216359) (lf 819738698689380376) (lf 30239724216359) (lf 30239724216359)) (node (lf 15503794375) (lf 116553870213164) (lf 15503794375) (lf 15503794375)) (node (lf 16443613413) (lf 1004407183125233724) (lf 16443613413) (lf 16443613413)) (node (lf 3539279) (lf 846767993437749286) (lf 3539279) (lf 3539279)))) (node (node (node (lf 9740061028098481635332) (lf 10939105308) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 64325255864371) (lf 139646432804892) (lf 64325255864371) (lf 64325255864371)) (node (lf 44535523156041) (lf 918834384642506806) (lf 44535523156041) (lf 44535523156041)) (node (lf 136905641205973) (lf 6936615359831718608908) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7748434236364146507923) (lf 123156241842220) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279119897) (lf 1144001175226744862) (lf 66524279119897) (lf 66524279119897)) (node (lf 2023575) (lf 9150593980134220103758) (lf 2023575) (lf 2023575)) (node (lf 1040481) (lf 8707709957593427836942) (lf 1040481) (lf 1040481))) (node (node (lf 12550627467) (lf 1117004870861127756) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705591) (lf 1008908577555300392) (lf 69823216705591) (lf 69823216705591)) (node (lf 778271) (lf 129756533358700) (lf 778271) (lf 778271)) (node (lf 3260715) (lf 114359947362360) (lf 3260715) (lf 3260715))) (node (node (lf 57727112241161) (lf 8264952076524132401176) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527523827993837576) (lf 1117015860944044076) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16577781927) (lf 1062977070374420584) (lf 16577781927) (lf 16577781927)) (node (lf 3391835) (lf 1044928579018096682) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 855787287454646328) (lf 1204359)) (node (lf 59926403964965) (lf 1008889885857677336) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893197963) (lf 123151745286190) (lf 13893197963) (lf 13893197963)) (node (lf 7449960523) (lf 936836692550746120) (lf 7449960523) (lf 7449960523))) (node (node (lf 13624500363) (lf 139651063988252) (lf 13624500363) (lf 13624500363)) (node (lf 134702859460787) (lf 837769590141796380) (lf 134702859460787) (lf 134702859460787)) (node (lf 15101206729) (lf 954865381221597242) (lf 15101206729) (lf 15101206729)) (node (lf 17114783927) (lf 7010501415318493364236) (lf 17114783927) (lf 17114783927))) (node (node (lf 954846693886673028) (lf 1144021519816441908) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015911211163) (lf 6863008537417445982238) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564270233) (lf 122606285062156) (lf 14564270233) (lf 14564270233)) (node (lf 3547567) (lf 9002812830075578630164) (lf 3547567) (lf 3547567))) (node (node (lf 8191210140627843104918) (lf 837753097467166744) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592313) (lf 1144030862041055272) (lf 4362592313) (lf 4362592313)) (node (lf 1892581) (lf 116009885696042) (lf 1892581) (lf 1892581)) (node (lf 3440955) (lf 765702100364902436) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630618117) (lf 3383707) (lf 7674701321951836094524) (lf 4630618117)) (node (lf 61026049777679) (lf 9150593950447406153752) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871693) (lf 9150404814656219037748) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438094895) (lf 7674611221371986198536) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 13892706443) (lf 1116999920575774750) (lf 13892706443) (lf 13892706443)) (node (lf 34638441930791) (lf 113254932676636) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002018649834406084) (lf 927853678659469376) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056315) (lf 7010609501709550452748) (lf 2056315) (lf 2056315))) (node (node (lf 12282224791) (lf 927848738104918074) (lf 12282224791) (lf 12282224791)) (node (lf 4094124061) (lf 1144001175226941470) (lf 4094124061) (lf 4094124061)) (node (lf 1810587) (lf 122606285078542) (lf 1810587) (lf 1810587)) (node (lf 3424537) (lf 846766900637040676) (lf 3424537) (lf 3424537))) (node (node (lf 1466531) (lf 9150296712871999160344) (lf 1466531) (lf 1466531)) (node (lf 125908377215173) (lf 918833285130780716) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852597349) (lf 950367285460631602) (lf 7852597349) (lf 7852597349)) (node (lf 3342661) (lf 8560136017098110894116) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617319431) (lf 918841536568459288) (lf 8707746012778725933118) (lf 2617319431)) (node (lf 102816485367955) (lf 100059182333980) (lf 102816485367955) (lf 102816485367955)) (node (lf 100948774286038799349235726) (lf 8265096207105371308084) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846332147) (lf 7674701293364533772296) (lf 16846332147) (lf 16846332147))) (node (node (lf 1319049) (lf 107214463729708) (lf 1319049) (lf 1319049)) (node (lf 66524279136309) (lf 1144027563506122780) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827033) (lf 9371864833728054919240) (lf 1827033) (lf 1827033)) (node (lf 2089087) (lf 6936714440123032567822) (lf 2089087) (lf 2089087))) (node (node (lf 972865490711134356) (lf 136352529055808) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 35738356244535) (lf 139646432804904) (lf 35738356244535) (lf 35738356244535)) (node (lf 761941) (lf 122606553661476) (lf 761941) (lf 761941)) (node (lf 3178789) (lf 846770199171924010) (lf 3178789) (lf 3178789))) (node (node (lf 88859811120685952352403462) (lf 1116976278525018136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486430125394151096454) (lf 1008916274136809516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547813) (lf 1062972120223285308) (lf 16443547813) (lf 16443547813)) (node (lf 3375445) (lf 1062940778772758566) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10268778631) (lf 107214597963804) (lf 10268778631) (lf 10268778631)) (node (lf 29140480991253) (lf 4295344156) (lf 29140480991253) (lf 29140480991253)) (node (lf 1513254010252525640) (lf 1116992771199598646) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1117027414004498644) (lf 738678309214519308) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 29139004497941) (lf 102265520603182) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279021593) (lf 1008893184392396830) (lf 66524279021593) (lf 66524279021593)) (node (lf 5973385289) (lf 9372062998708729348180) (lf 5973385289) (lf 5973385289)) (node (lf 8523620417) (lf 747685509006147604) (lf 8523620417) (lf 8523620417))) (node (node (lf 10478020865789331144716) (lf 1117005970372755534) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 34638307647519) (lf 112155286831144) (lf 34638307647519) (lf 34638307647519)) (node (lf 1826975) (lf 950352990869733412) (lf 1826975) (lf 1826975)) (node (lf 3457327) (lf 855787294031331388) (lf 3457327) (lf 3457327))) (node (node (lf 57728185999369) (lf 819738699360550936) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035269) (lf 98960341893166) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500509225) (lf 1099008065611399276) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539291) (lf 7674692304856976687146) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335435) (lf 3375481) (lf 1062952873400696888) (lf 1335435)) (node (lf 33538124849165) (lf 8265042148516679974936) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928551710789) (lf 1144024264971190318) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846282987) (lf 6272631650169745866760) (lf 16846282987) (lf 16846282987))) (node (node (lf 42334217805837) (lf 878304192522305566) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915996881045) (lf 954863182198259740) (lf 103915996881045) (lf 103915996881045)) (node (lf 696403) (lf 7822338323837052616762) (lf 696403) (lf 696403)) (node (lf 8121131113) (lf 6936723446222775697420) (lf 8121131113) (lf 8121131113))) (node (node (lf 954862087250813060) (lf 107214598045750) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9224227824150620029098) (lf 9371765731446508404766) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1007709) (lf 950352989259120652) (lf 1007709) (lf 1007709)) (node (lf 3326217) (lf 7010609506107596963860) (lf 3326217) (lf 3326217))) (node (node (lf 10805829785) (lf 954846689523630104) (lf 10805829785) (lf 10805829785)) (node (lf 1614019) (lf 98959536537644) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 1004407181917274154) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 8707628904894762926116) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 878288798956634136) (lf 8560172059089269456956) (lf 10000343173)) (node (lf 1466419) (lf 86864505847836) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 900818886352961588) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718439) (lf 855758700152291336) (lf 17114718439) (lf 17114718439))) (node (node (lf 927828394254614662) (lf 98966985670696) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 93696104730989123407855654) (lf 139646432968732) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002017000365523092) (lf 1144026463994478656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114816747) (lf 8707709956493916209164) (lf 17114816747) (lf 17114816747))) (node (node (lf 31337759285257) (lf 1116999922454822970) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575917) (lf 8265096195010743402526) (lf 4362575917) (lf 4362575917)) (node (lf 2056403) (lf 1004407180038225934) (lf 2056403) (lf 2056403)) (node (lf 3375389) (lf 1062939682751217700) (lf 3375389) (lf 3375389))) (node (node (lf 88255274414891845003001860) (lf 819738698689347608) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172896167502018) (lf 1008906378532012076) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693605) (lf 122608163455032) (lf 7315693605) (lf 7315693605)) (node (lf 3375437) (lf 8560145024297365651492) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13355786375) (lf 1008889885857701912) (lf 13355786375) (lf 13355786375)) (node (lf 8929061901273753084066) (lf 123151745089564) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 131405666967751) (lf 9371954894725486215220) (lf 131405666967751) (lf 131405666967751)) (node (lf 2007157) (lf 8707745983091911983112) (lf 2007157) (lf 2007157))) (node (node (lf 936836692953890952) (lf 109962102112300) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 31339772715033) (lf 1144037459110920220) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728711) (lf 8265096220299510841420) (lf 1728711) (lf 1728711)) (node (lf 140204578824383) (lf 6936741461720796839950) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1269787) (lf 927851487487967304) (lf 1269787) (lf 1269787)) (node (lf 35738356211759) (lf 139646432821288) (lf 35738356211759) (lf 35738356211759)) (node (lf 761885) (lf 103364831109180) (lf 761885) (lf 761885)) (node (lf 3326245) (lf 1044928582776586282) (lf 3326245) (lf 3326245))) (node (node (lf 126455045701766) (lf 83567179055128) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535120453641) (lf 1117004865827602476) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274535) (lf 1098981670956818492) (lf 7047274535) (lf 7047274535)) (node (lf 3490133) (lf 7674692302657953431590) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13490135177) (lf 13086752796) (lf 13490135177) (lf 13490135177)) (node (lf 33538930286613) (lf 136347495284764) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709085573321) (lf 9371846809433940754486) (lf 123709085573321) (lf 123709085573321)) (node (lf 1103514964915290292) (lf 87970325921804) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 46731190509573) (lf 109964249595950) (lf 46731190509573) (lf 46731190509573)) (node (lf 34638710399019) (lf 837756396002197534) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510288921) (lf 1004379691844468744) (lf 6510288921) (lf 6510288921)) (node (lf 8120967233) (lf 846764700808478740) (lf 8120967233) (lf 8120967233))) (node (node (lf 85837127663780156267462668) (lf 1117009268907638868) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 105015911309471) (lf 136347495432232) (lf 105015911309471) (lf 105015911309471)) (node (lf 1013431976714764496) (lf 1044957720103157796) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3277107) (lf 1062952876890751036) (lf 3277107) (lf 3277107))) (node (node (lf 25841543503883) (lf 9150404799263056248856) (lf 25841543503883) (lf 25841543503883)) (node (lf 7969930299079227113608) (lf 100059853537326) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282196222757367775272) (lf 6936606350433440595976) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3440993) (lf 8707718980185845383210) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342691) (lf 936846584397103154) (lf 77978150488493595035746308)) (node (lf 102266058326154) (lf 8264979098121896673304) (lf 102266058326154) (lf 102266058326154)) (node (lf 1663051) (lf 1008908577555300398) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 7674485120582419595272) (lf 15638241481) (lf 15638241481))) (node (node (lf 5033517067) (lf 113262784528412) (lf 5033517067) (lf 5033517067)) (node (lf 33538661720085) (lf 900818886352863260) (lf 33538661720085) (lf 33538661720085)) (node (lf 1712335) (lf 9150539923744552026166) (lf 1712335) (lf 1712335)) (node (lf 16712130803) (lf 1062937482385784844) (lf 16712130803) (lf 16712130803))) (node (node (lf 99516071190675) (lf 878304193998700596) (lf 99516071190675) (lf 99516071190675)) (node (lf 94905178124558541550665754) (lf 1144001175226794014) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368585) (lf 122604673761288) (lf 14564368585) (lf 14564368585)) (node (lf 3252619) (lf 6567779561946705330196) (lf 3252619) (lf 3252619))) (node (node (lf 10551960982613777399822) (lf 1144037463741677664) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 139650796044470) (lf 1117002666804314152) (lf 139650796044470) (lf 139650796044470)) (node (lf 843877) (lf 122606687027238) (lf 843877) (lf 843877)) (node (lf 3359031) (lf 1062963872007028816) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 3187075) (lf 1044939574134423608) (lf 1089541)) (node (lf 34637770743847) (lf 9371864807339775852568) (lf 34637770743847) (lf 34637770743847)) (node (lf 59928551661581) (lf 1117015860944044078) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 8707601867903835865096) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112159649513604) (lf 918823944785068062) (lf 112159649513604) (lf 112159649513604)) (node (lf 1098981675319574692) (lf 918836583665713180) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1744981) (lf 9372062984415078187066) (lf 1744981) (lf 1744981)) (node (lf 136905641238745) (lf 8560054939110678544396) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10268893331) (lf 1008913531129298998) (lf 10268893331) (lf 10268893331)) (node (lf 35738222026797) (lf 9371783745845017919518) (lf 35738222026797) (lf 35738222026797)) (node (lf 614427) (lf 1004407179904008204) (lf 614427) (lf 614427)) (node (lf 3293455) (lf 9002857866071852417044) (lf 3293455) (lf 3293455))) (node (node (lf 303139) (lf 711652307095502872) (lf 303139) (lf 303139)) (node (lf 55531042054213) (lf 112155286683692) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925315) (lf 1062972119015325738) (lf 1925315) (lf 1925315)) (node (lf 3522881) (lf 855774093315080228) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221601413) (lf 83567178965016) (lf 8707908141265799938108) (lf 13221601413)) (node (lf 92484965266054652776169490) (lf 918821190502694940) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8707854109071898132620) (lf 1116991671687970868) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958121) (lf 7231970428395444469768) (lf 1958121) (lf 1958121))) (node (node (lf 1319055) (lf 10939269160) (lf 1319055) (lf 1319055)) (node (lf 1107989974220161174) (lf 1144024264971190300) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 680007) (lf 1008922871206674496) (lf 680007) (lf 680007)) (node (lf 1007677) (lf 720657313769357326) (lf 1007677) (lf 1007677))) (node (node (lf 10330573028832560988168) (lf 113260637044800) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 95507501207548606221221916) (lf 9372062969021915398174) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9224371956932425629850) (lf 116008409301012) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522845) (lf 846768000148668454) (lf 3522845) (lf 3522845))) (node (node (lf 1026919682161262724) (lf 1116976278524985368) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630279) (lf 109955995140140) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 129756532932664) (lf 16443580645) (lf 16443580645)) (node (lf 3440975) (lf 9003074047650059616292) (lf 3440975) (lf 3440975)))) (node (node (node (lf 7305658333200028598407) (lf 89620801110044) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538930286643) (lf 112155286667292) (lf 33538930286643) (lf 33538930286643)) (node (lf 8781650092566125265038) (lf 9150422830154240180278) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136905641320661) (lf 9003074032256896827400) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10403094675) (lf 113262784528428) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023605) (lf 86865713889310) (lf 66524816023605) (lf 66524816023605)) (node (lf 1826967) (lf 9372062994310682837068) (lf 1826967) (lf 1826967)) (node (lf 1148553160883421374) (lf 1044913185855307790) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10671579275) (lf 954875282128011340) (lf 10671579275) (lf 10671579275)) (node (lf 69823350956063) (lf 1116992771199516712) (lf 69823350956063) (lf 69823350956063)) (node (lf 794719) (lf 114359947386960) (lf 794719) (lf 794719)) (node (lf 3457321) (lf 1044932980823097394) (lf 3457321) (lf 3457321))) (node (node (lf 57727112241189) (lf 7379508360984463310872) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874249) (lf 1008922871206674476) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 1098994320709419076) (lf 15638257831) (lf 15638257831)) (node (lf 3473751) (lf 8560145025396877279270) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 8707709977384637136946) (lf 1335429)) (node (lf 1053944578863022218) (lf 918817891968090136) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15772262603) (lf 112155286831150) (lf 15772262603) (lf 15772262603)) (node (lf 1925227) (lf 765699906710355976) (lf 1925227) (lf 1925227))) (node (node (lf 10403045515) (lf 123158389325852) (lf 10403045515) (lf 10403045515)) (node (lf 93091568025198314593337364) (lf 1008905279020367900) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101206733) (lf 900822184887844922) (lf 15101206733) (lf 15101206733)) (node (lf 17114783987) (lf 6272631652368769122316) (lf 17114783987) (lf 17114783987))) (node (node (lf 117110136316053) (lf 1008913530995081268) (lf 117110136316053) (lf 117110136316053)) (node (lf 105016045559963) (lf 7822230222052832739358) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711950553) (lf 1044957718224109576) (lf 16711950553) (lf 16711950553)) (node (lf 3326211) (lf 6936741465019331723284) (lf 3326211) (lf 3326211))) (node (node (lf 105014166282391) (lf 83565970948120) (lf 105014166282391) (lf 105014166282391)) (node (lf 1144019321196298398) (lf 1144027563506122792) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 942187) (lf 1062965521677123622) (lf 942187) (lf 942187)) (node (lf 3178809) (lf 6936723459416915230756) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 1062963868517138488) (lf 4630585349)) (node (lf 61026049810447) (lf 8265096191712208519192) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344827939109294114897932) (lf 819754092523339828) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906676941) (lf 8707610875103090622472) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961448981879698046982) (lf 954870333990141982) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1499191) (lf 1144016568389681180) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 1008916274136809536) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1121531563521933528) (lf 882782497342423052) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10671546515) (lf 107214866481210) (lf 10671546515) (lf 10671546515)) (node (lf 4094124085) (lf 954849988058808350) (lf 4094124085) (lf 4094124085)) (node (lf 1810643) (lf 1062972117002059788) (lf 1810643) (lf 1810643)) (node (lf 3293461) (lf 765702107344224292) (lf 3293461) (lf 3293461))) (node (node (lf 1351843) (lf 711652308303462424) (lf 1351843) (lf 1351843)) (node (lf 117111747322053) (lf 136347495284780) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 846774592051052594) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227973) (lf 7010609514903689986084) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7231862348606289805445) (lf 900809545872900120) (lf 9003083068043453907004) (lf 7231862348606289805445)) (node (lf 102816619602099) (lf 1116979577059786780) (lf 102816619602099) (lf 102816619602099)) (node (lf 61028331806735) (lf 9150503893848021368884) (lf 61028331806735) (lf 61028331806735)) (node (lf 1908945) (lf 8781496930589865377800) (lf 1908945) (lf 1908945))) (node (node (lf 1155209) (lf 136352529055784) (lf 1155209) (lf 1155209)) (node (lf 35737953558581) (lf 954876376337989660) (lf 35737953558581) (lf 35737953558581)) (node (lf 974871) (lf 1144037459110920256) (lf 974871) (lf 974871)) (node (lf 892989) (lf 936836692953399310) (lf 892989) (lf 892989))) (node (node (lf 119307817394325) (lf 123156241842240) (lf 119307817394325) (lf 119307817394325)) (node (lf 12685099188) (lf 116553870049320) (lf 12685099188) (lf 12685099188)) (node (lf 794717) (lf 1062965520469164052) (lf 794717) (lf 794717)) (node (lf 3473695) (lf 1098969579281874982) (lf 3473695) (lf 3473695))) (node (node (lf 88859811120685952419553314) (lf 83567179038744) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 13490512007) (lf 123151745286188) (lf 13490512007) (lf 13490512007)) (node (lf 15906676933) (lf 950367286131720252) (lf 15906676933) (lf 15906676933)) (node (lf 3211601) (lf 855775192826708006) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9740205143286557491204) (lf 13086588956) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 33538661834789) (lf 98959536537628) (lf 33538661834789) (lf 33538661834789)) (node (lf 53331750412365) (lf 927841584031465526) (lf 53331750412365) (lf 53331750412365)) (node (lf 136905641205941) (lf 8707502790911056789516) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1220629) (lf 123158389325868) (lf 1220629) (lf 1220629)) (node (lf 35737953443865) (lf 86864505962526) (lf 35737953443865) (lf 35737953443865)) (node (lf 9076798002143725928598) (lf 9371954909019137376334) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1040449) (lf 8781496933888400261134) (lf 1040449) (lf 1040449))) (node (node (lf 837756402512576650) (lf 1144026468625399884) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638576082975) (lf 1116994970222805032) (lf 34638576082975) (lf 34638576082975)) (node (lf 1843423) (lf 129757338665068) (lf 1843423) (lf 1843423)) (node (lf 3309867) (lf 127554087092280) (lf 3309867) (lf 3309867))) (node (node (lf 31338833158153) (lf 9150395792063801491480) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135754527527676485877768) (lf 1144037459110920236) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15503777959) (lf 1099005866588143720) (lf 15503777959) (lf 15503777959)) (node (lf 3440987) (lf 1062942977796014122) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335431) (lf 3178869) (lf 882808885621522488) (lf 1335431)) (node (lf 33538124898317) (lf 1116976278525181976) (lf 33538124898317) (lf 33538124898317)) (node (lf 8634004080183119200394) (lf 136347495432238) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960491) (lf 1044923083607834632) (lf 7449960491) (lf 7449960491))) (node (node (lf 7453250302387237781643) (lf 89620801191966) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 99517816152213) (lf 100059853537308) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101206729) (lf 1008908577555349562) (lf 15101206729) (lf 15101206729)) (node (lf 16577781943) (lf 7674584201973245181964) (lf 16577781943) (lf 16577781943))) (node (node (lf 954862087250813074) (lf 837769597188259894) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 138001528610987) (lf 819741997895434270) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711884953) (lf 950349690724188172) (lf 16711884953) (lf 16711884953)) (node (lf 3178761) (lf 846758097833099284) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140627843104910) (lf 83567178907672) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362575929) (lf 1117015860944044072) (lf 4362575929) (lf 4362575929)) (node (lf 1925349) (lf 950362886877184042) (lf 1925349) (lf 1925349)) (node (lf 3506491) (lf 6936741473815424745508) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483200005) (lf 3473791) (lf 8707718990081450033212) (lf 2483200005)) (node (lf 61027123585039) (lf 9371954879332323426328) (lf 61027123585039) (lf 61027123585039)) (node (lf 130306155323589) (lf 837768491032854580) (lf 130306155323589) (lf 130306155323589)) (node (lf 13503516619794991923246) (lf 8707628889501600137224) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10671480967) (lf 1144021518340046878) (lf 10671480967) (lf 10671480967)) (node (lf 34638307680295) (lf 116553870213148) (lf 34638307680295) (lf 34638307680295)) (node (lf 8117540287063797563540) (lf 954875276826345536) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1040507) (lf 7231970430594467725324) (lf 1040507) (lf 1040507))) (node (node (lf 12282159239) (lf 954870335869190202) (lf 12282159239) (lf 12282159239)) (node (lf 35738221977629) (lf 9371846796239801221150) (lf 35738221977629) (lf 35738221977629)) (node (lf 2056415) (lf 950352989393338382) (lf 2056415) (lf 2056415)) (node (lf 3473689) (lf 882795697656070180) (lf 3473689) (lf 3473689))) (node (node (lf 1351717) (lf 9371657641756916432920) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 1008905279020367916) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 1062965522482430002) (lf 7047258181) (lf 7047258181)) (node (lf 3408201) (lf 8707709969688055742500) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2617368583) (lf 927831143637172248) (lf 8560226103384309628990) (lf 2617368583)) (node (lf 133603213615283) (lf 102258474024988) (lf 133603213615283) (lf 133603213615283)) (node (lf 100949364644900102929465358) (lf 9150539922645040398388) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 8560145008904202862600) (lf 16443662515) (lf 16443662515))) (node (node (lf 14027071625) (lf 107214866432044) (lf 14027071625) (lf 14027071625)) (node (lf 35737953558569) (lf 1117009263874179100) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777863) (lf 9150539933640156676168) (lf 1777863) (lf 1777863)) (node (lf 8523800639) (lf 8707601871202370748430) (lf 8523800639) (lf 8523800639))) (node (node (lf 972861642219094152) (lf 139648916504640) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738356244527) (lf 100059182383144) (lf 35738356244527) (lf 35738356244527)) (node (lf 6241820701) (lf 116009886548010) (lf 6241820701) (lf 6241820701)) (node (lf 3195173) (lf 855777398426681386) (lf 3195173) (lf 3195173))) (node (node (lf 127005875298439) (lf 1143997876691894296) (lf 127005875298439) (lf 127005875298439)) (node (lf 1646665) (lf 1117002666804314156) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 1071979319478042684) (lf 15369543845) (lf 15369543845)) (node (lf 3391829) (lf 1098969576328593446) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13490004103) (lf 102265520603164) (lf 13490004103) (lf 13490004103)) (node (lf 64324987412517) (lf 113254932529180) (lf 64324987412517) (lf 64324987412517)) (node (lf 1513262256791060552) (lf 1144014369366474806) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1117027414004498612) (lf 747685508469276684) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 46731190542357) (lf 107214866432046) (lf 46731190542357) (lf 46731190542357)) (node (lf 94300641436780481776877608) (lf 1116979577059901470) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 8120901717) (lf 9372063005305799114848) (lf 8120901717) (lf 8120901717)) (node (lf 991329) (lf 765699907515662356) (lf 991329) (lf 991329))) (node (node (lf 10478164980977407000588) (lf 1144027568137027662) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823216672815) (lf 113254932676648) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843297) (lf 122606552809508) (lf 1843297) (lf 1843297)) (node (lf 3506479) (lf 882808891795603516) (lf 3506479) (lf 3506479))) (node (node (lf 10920940896786378440712) (lf 7379517368183718068248) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 114912455598217) (lf 1008905279020367918) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196222757368004680) (lf 1099008066416705644) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3318163) (lf 8560136020396645777450) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597579) (lf 3408249) (lf 1071960072789655608) (lf 1597579)) (node (lf 59927477723173) (lf 9150485864056349065240) (lf 59927477723173) (lf 59927477723173)) (node (lf 42336231399437) (lf 954875276826345518) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 6936714436824497684488) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887797112474035109892) (lf 89620801388574) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 134702859460773) (lf 1008906378532012060) (lf 134702859460773) (lf 134702859460773)) (node (lf 1745107) (lf 8265096210403906191418) (lf 1745107) (lf 1745107)) (node (lf 8121131065) (lf 765688906225369100) (lf 8121131065) (lf 8121131065))) (node (node (lf 1237015) (lf 900827140072210486) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029082) (lf 837756396404949022) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 761883) (lf 950357387305697292) (lf 761883) (lf 761883)) (node (lf 3178765) (lf 7231970434992514236436) (lf 3178765) (lf 3178765))) (node (node (lf 123705863954585) (lf 1008889885857382424) (lf 123705863954585) (lf 123705863954585)) (node (lf 1630403) (lf 100059182383148) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 950367284923760682) (lf 1925351) (lf 1925351)) (node (lf 3375425) (lf 801730897383931940) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074084997) (lf 89620398538776) (lf 8707746011679214305340) (lf 11074084997)) (node (lf 32439284441139) (lf 810734797835190300) (lf 32439284441139) (lf 32439284441139)) (node (lf 130306960629901) (lf 918833285130879028) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040911055) (lf 936823494652919816) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805698701) (lf 100066497314856) (lf 10805698701) (lf 10805698701)) (node (lf 93696104730989123407757334) (lf 918844280247222300) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778329) (lf 954876376337989696) (lf 778329) (lf 778329)) (node (lf 17114816699) (lf 8781496932788888633356) (lf 17114816699) (lf 17114816699))) (node (node (lf 10330428896601853558792) (lf 109962102112320) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362575901) (lf 9150539910550412492830) (lf 4362575901) (lf 4362575901)) (node (lf 1728667) (lf 1062965520066510862) (lf 1728667) (lf 1728667)) (node (lf 3391773) (lf 1071946882005975076) (lf 3391773) (lf 3391773))) (node (node (lf 125906229436549) (lf 83567179005976) (lf 125906229436549) (lf 125906229436549)) (node (lf 7822338331541218279556) (lf 1144014369366392876) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564549) (lf 116011227922488) (lf 7852564549) (lf 7852564549)) (node (lf 3391821) (lf 8707718976887310499876) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208351879) (lf 1008913529116033048) (lf 11208351879) (lf 11208351879)) (node (lf 8929043885775664726162) (lf 136347495235612) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131405532684431) (lf 837769590544482358) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121131093) (lf 8560226073697495678984) (lf 8121131093) (lf 8121131093))) (node (node (lf 1204243) (lf 109964249595948) (lf 1204243) (lf 1204243)) (node (lf 66524279136297) (lf 1144050653250650140) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023635) (lf 9150539935839179931724) (lf 2023635) (lf 2023635)) (node (lf 140204310388927) (lf 6936777490517815869454) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2080612379) (lf 1008916280780783688) (lf 2080612379) (lf 2080612379)) (node (lf 35738356211743) (lf 98960341893160) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101305045) (lf 116011094507580) (lf 15101305045) (lf 15101305045)) (node (lf 3162407) (lf 1062942981286101034) (lf 3162407) (lf 3162407))) (node (node (lf 1035927981061849222) (lf 1008889885857529880) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259986953) (lf 1144026463994478636) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 1099000917242314812) (lf 7449927719) (lf 7449927719)) (node (lf 3539285) (lf 8560136018197622521894) (lf 3539285) (lf 3539285)))) (node (node (node (lf 900803497552822404) (lf 109962102112284) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 64325524332597) (lf 139646432821276) (lf 64325524332597) (lf 64325524332597)) (node (lf 14027448521) (lf 7822338321638029361206) (lf 14027448521) (lf 14027448521)) (node (lf 1117027413064843444) (lf 846764700271607820) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 46732801187861) (lf 112163272884270) (lf 46732801187861) (lf 46732801187861)) (node (lf 33539064487979) (lf 86865713938462) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901705) (lf 122606285029384) (lf 8120901705) (lf 8120901705)) (node (lf 3162371) (lf 936836693356052500) (lf 3162371) (lf 3162371))) (node (node (lf 10478164998020038557708) (lf 1144030866671910996) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 140200551866551) (lf 139646432968744) (lf 140200551866551) (lf 140200551866551)) (node (lf 8302034753247350751392) (lf 1062965521542905892) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3309875) (lf 1071960076145508412) (lf 3309875) (lf 3309875))) (node (node (lf 90067113590792198824411146) (lf 9371765728147973521432) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8560226109437932765320) (lf 954863182198259758) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282196222757233557544) (lf 7231754255613330292744) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3473761) (lf 8560172049193664806954) (lf 3473761) (lf 3473761)))))))
set_option maxRecDepth 524288 in
private def p28017 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbdc72a81af05f6071400481dd0bd6398c30b81d9058238e40228e0101060abc3cd81bf213a396484f8e0b020a08c414f877b1c921c1c10b876b04050bde0ff879b037e0bf417b42fba13e382c2ea8e6503fe42742e583ff215a38fc72f86a10b6216544048e350f3606fc72c8039073606bc0ed81dd00a2017c70380850f1e0bec72a82c11c72038c32980070cca0e4437f478f855e427c70585d51cca07fc84e85cb07fe42b471f8e5f0d4216c43cd81bf05ee3954160878e901306bc1a381c50b2a165c852479b837e06bc0d581ad1c6a38e41a381c50b2a165c0ed824f04110d1e004800b03ba167c10542fd837e06bc17c82fb1c6a0824103859710110bee17e830105f506fe84e8e59035e070c0df81c085f738e41488e4885ef427c705909d1cb20bdc73284a90b7e38fc0d782fb008a07142e585d11cbe398435083470da23924148878f9c72194c11884058cca1de41c8c827102d0d1e2e88e6105ee399471f82b11c720a443688e4885f7427c0ff909d1c7e06bc17d82af056238e41488e4914ce17440e2800903b10bee700909f213a396417b8e6517b604167058e65095216fc01c839b1c7e38e4071865304621de4380872b0f56205c0828103075a199404e82f505e62d3217bd09f1c1638fc0d785d5038a070c005804505320a7c7008e391c9205cc07182fb05620e4412387790e021e6c1a38223042e398471a825b8c36082a0ffc1af04b639942ea81ff080908c6071824683ff38b417b81ff1c6a427c705878f1c0205cc118825b1cca17545dac1af1013002c0e2477d8e121df2118c1af1caa08c4105861b1cc2088c5314231846608c484d478f84b63994391c5d5044f06bc39141ff9c7e0bdc72a83911c5a096c73285d50352427c70581af044e0bf40ff8e010e4701140e241ff82e6020c10b834703fe1da43cd42f784b6399471681a9213e382c71f82f71cc21e3c72488091c6a08648488027008a01347008e59088a05cc04185bb084e2ed439180a11c721c7c07182b305fe1c043bc8246a123096c73285d515e706bc0e2480984b6399417b878f1c92175471681af038a39840d7800b008a01341058e011cb21114310842704462bcc731478f9cc217540d7829f0392002c022804d1c0239642228427176a086c71a830d040d0bde12d8e650baa06bc17b84059c920a7c0e142f7880a0c94716909f1c1638fc0d7864b0c8a397c8488e6303d61a8c17b8e350c36082c048808b1c0e38040b9823514e90bde12d8e650baa38b40d4909f1c1638fc0d782171c0201140e482991c72038c15982ff048e0bdc3bc88270f1d10161928e2d2122191473184051c6a08ac5d144058c8a398c0d7861b0416024470382351745096e7168405215238e41578e3f056a395440481af0522096a857c39d009a175c1e050ad894e12a472c90ab873a01342eb83c2880b10147164bdb852220263668e488e5f142425d44059c7e427472c85bf2156397c35085dd03d6202471f81eb0352101402b8bdb1c0d1c36386872ea157427c705909d215238e40d785cb038a070c02282911c0239240b990aa94cf3804705817314ce39623b4c8270ed142ae7248e011cb2192c533ce61088a109c1118a66a15306a484f8e0b1c7e038c32982b304961de43808817213a39642df84a9214f1a7c332509f835e012484f8e610ba2072414e82a31c921b3473248098ebe1c0440485f8a14b0774009820aa13f428c84f829d1c91428e024844b835e0702222c44b0a621112850c411088d427e151909e8e4700d41cd82970532382c7328173095202841d687230f5f206c3d7509f8da239921a7c65704c106fe0248e0b008a3804013800b073606bc2cb85b10ba217540df8e611cca109c25483ad0f561ebc38087070ed21c8c1058e350356184c041821b0406028417c8173069e392284ec1af009a175c0e24af3974e238411582351c6a381c5798091040d2bce3108625174e2f6c5794d0d80be07725edc0c71c292bce7318d0d1c0e119411b8bdb1caa18d40568bdf07022bca84dce071cc60244310820a84b70c2c12d825d001a16640e450998abe14142bf5097906a1d2284ac4d10e9a208c3f2509385e20b6c17989bca06b0b7c17a89f4a03340d48128393203140d61ca83972069424672483971c7d423e02a85dd03a115ee2b7857b0dc2150423047bb902a1eea846c0190012174c1e1508b8ade127c28284eea11315bc2878580841f0c4c13185a5041d421e311820a8d870c8c360c6c30d8216ba842d0670336420e0b38024880b17740e943ff880a135c1ff5081873a12cc2e983c48c3f187c30e8546a0ff14540ac45ff905e1f5a2fec5ff0b0e17f283ec557095a05dc83dc7d910461d0283cc73f105e1fea3e5c57309de1b6c2a347138e261f2a83bc6bf0dc941d62b784890ac215f232cc6bf0cb20982839c621041d41c62b6850302420bcc0c4814720df1d2441a8730a0db145c0ac48398ea2200c41c506b8d2e16ba0adc161065a0c1a0a8c15b09b60542834c3e3075211dc18ec7ad10521f3a18dc31d0a8a0c6a833c12f02ca066a831d06320cb2aac1938a68a0c70ca419d8bc2a0c315b40af8518a0bf05a40ca451986be023225fc49d097e1464257505da0be417463a82d3188d417e50b89fd059e27ba82ec2e505b230d2046c12503090226044808d0a8d) (q (ReplayFast.packedGroup 6 0x443a8bcc0a5004945de24e84aca2eb15bc5a451738e7e1e823d2c7a5073143062ab90c0a2e3145c356516f835e0a9a8b6c6b10bca13ba8b5c0ff218145a634486aca2cf03fc0bc41c5854e071415451658e9a1e2c15f470b800e1fdc385514986fe45228b1c121028545860778178811b15b41bc808ca2bf15cc73141c5809207128aec56d06ea02323eec4eb02a51f0e40187dc84b720d43e141498366096a09fc149098a04fa8adc3772285447e2b7819f223d456635490bd1371455e3c3879e8a3b14a428e8178a2ab1cd43d144c3898a130c15f44b5893e12d2732c49f1cc9454e1ae8398a2a31bd45f843b1876211128a7c4db09da1ab28a6c68b0c021aa28a5c4ef0d52182c1ea5149849e42ca88bc4f9222d451e7f084251d3945160948575033a064c0ac81550166041c8925143839a0afa3bac8150ee9450607b8178a27f157407a9109227b2d540a1512f893a03dc897513b8222042c01251398aea04d40b4819aa26f058419680f502f10b16206854685870b0c27682c4a26b155c07b8121218944ce096850b02a944c62998535063d44be32f84aea1af15d486b512d8aba140c32f90fca25715bc88f50e78a6a14b4873512980fa41fa893c5ff103d449603c80750049448e18387890f2720bc3c95121893a0e942554787906a1e1a88fc5110b011f8641a87e109a1447634786930b5d446e2b784950a1a15f288cc26f1e651e9e3d487a6906f20dc3e4c8150f91445e07b8142a22b048c17091138aae2d4e07b865f21892d3624d8582917322e45a986f91699056e11f815aa0bf15d41c0905ea223093c154510f890e119a886c68d0d59442e2b0848f0af9442607a834302f1441e2e581c28467127c11947538f521d4a882cf6b1f020a0c79a50c98ac212442bf48b9969a22e4864478b90461e2a881c7fd0e6b208c39a51018d161a1c2d748b991722d3287cc40d0c821182874c56702c615e43fc883502420dbc87450eba1d61d22863c6bd0d7616ba00dc01b014d42f625186bb0cb51cbe24f872e8973127c2b184b8a177127c25c44b5875e12d23d2c7a50ea2061a529c49f096920064018800917322e43448a530d5942de0b0832902f1294e2878a52a0df05e45aac73f0e652d460af8121215a06125a7d06f02852d2e09090d095c31afc1c086e294a71bec5a849b98c0a42ea45cc8b9137243e485b81a316a122ee2f986b09173431c5aa88b9117642dc5a88a53169e199c336850f2179294e57080f714a52b868638b55216e2d4428786890ae62b8437085331693126c2be4ae18aaa197427c849d095e1f744018785218e2d545a68689117222ec31e863921fe2d2419c82e5218a0a3c08f8121024608f45708b4b07060b1a87fc6690cde16ba87ec0f72183127486050fb8b8e19f287cd0c716aa42dc5a890f78ae6143c2c286890b0214cc32486e0a1eb08fc80550f3849e0c7a878c63921df18f42d750ed8a2e0552875c8350ff143a63a48184a1cf04d40ca50b98a2e42e2872c1670166064a871c2e521c5431627c849d2189438e24e84f9024203ec0a187310e6620d441787490fae061428f84aea1c31a3486fc51321bb182c35850db8d1a04d486cc24f058d435e1be813520bd398e1bf8e62a1ab058c35c856d024a08fc1b583070f2620bc3a58184a17b1a2485e50d38796100a416c82f105943462b6835902c60612867c23f051d43363eb90cb905e1eda3ecc8230fb143263778b54a18f1bbc5a650c5895e050c861c7d7105e1cca860c4af217f1f64411874102f142f635890bb8d1215cc30085af0d7a18e437050b9825a055230fc49f0cda187c2d750b78df62d323a8c8030ea11cfe417873ea16b1d2441a879ea16704b434a82c6a163057c83090ad82f242a63a488350e794296094905ea13315bc84c509f8d12426e33890918a121ab2840c4fd0af106ee01d81ba9ccb158c1d784b68ebf01c43af88270e2d17b62f785ed09dd398e35f8e618d2a1b8a72fc5b50d3a17e20efc1b10bde077a71fc043014d1ce640187389c73174c259867e9c6b144c35641cf856a177c0e74e2d8d4617e2705c0930a8d381e04582069c03145c0ab4bdb8c36082240cc1b51031185e2e986768403185c11780850401299e2f38d0c8af7135c26c857a903303a414d834e8467157c25c41cf834e078c11981ce902f024410547b38736109c1d6443f8fee1eca21ac435087e151a403c3cd08051eae1e780248f370e6c25483aa8f1f012c259811a83bf01940ef477980964202355c6ab09b21aca0b5c16d02d60092390c8290e411bfe37f80068e7705ac18f471583520acc12447038e06001a388c39d087a0f12384c39b0b7e12a41d641c9835e012414e81c888731a842fe4431887210c42a34707904e1de2380c1470d2f1c5439d45b1873a0f1222fc06509dd10163d883919022206217dc0e30ca606b43d587b10e021c243bc872d10320bec12542fd85c2199217dc66505c2040a0e0c1af008a070217bc8270ebd07fe0d7804d0bae071a0ebc5930e22201a030c39f00c2117c2f483d4837f16bc01281d70b5e009434b8137059504160828265037d041684f8e0b1c7e06bc0ff909d1cb206fc3cd88091c6a0bdc72a82fb038a00240ee81d90bce0abc1608e5f1c7216dc071810505fe392414f8e6509521a843298405049504160ff88091c6a) (ReplayFast.packedGroup 6 0x1de43388bb306a203d41a18f20a0fb157c2be50698852114c12d87bc8c3f199c30f50358ad246ba5a9c50b16a52f6e1cd906896a3145c7314835a2f645f2417c55722d520a62b68b50904f155c87e42fb84da0bea411c5752109208624e907c90371a148ad481589fa43a2409c56d21c520462ae9108841f06d4107480f8516466a402c571221d06ee2e181ba900706c45ed47f783662f6a3d9c5bb0f651fd61789034846306b411847a983da423a1a3c1b3068d061e2b68186849706b41254249835a0922126c1ad0499091e0d6824683a306a40e841d583520752101c1ab040508160d5820487530e6c1d443ab87360eaa1d6c39b075912c624e84b088ab15a422a44af893a12ba255c49d0955062e2b6818a830715b40c141898ada062236cc56b0db1116e2b4845a88b315a422c44538ad2114a22bc56908ad06f60d381bc8f331ea43cc47eb90061faa3a2c8030e891c1640d87048e0720a438147ad90521eb23abc8290ead1f0640a87c08ee320543b84767902a1d9a3f1c8230fc51fce41188208f07208c3c147e7905e1f9a3dfc82f0f7d1fa641a87e88f2320d43c8479d8f3a204a3f8c79d101d1f4e3ce87d28f6b1e743da47278fee1c9a38dc7f70e351cb6408872c8dff209c37f4593900a164a295c7f50a551fbe3f8852a8fdb1fbc29547eb8fe614aa3f4c7eb0a551f9e3f6852a89a31f9c26847e58fd213423f1c7e509a11c3e3f184d0800f1c3c00347058e0a001a0e9c1a903a546ee09281858ada06128dcc4fd0af3159c2bc44b58a0e158c25a51b78252065228cc56d0a3143262b790c8a36b145c8bf470980721c22100c1ab0401205e0d988169a1b06c4686434f836a0d3a843c1b3210d41de2b990768cb306d432c5073836641ca0e3c1af038d0ef61ce83bc87870e741e1465b8946196a076c4a501d9070e0d781c283c306c40f042078366081a2c1c56f0b0516062b785808aff15bc2bf457d8ade15f20eec1b103b9076e0d881da83b306c40ec44bd893e12f225bc49f096d12ee24f84ba882f0e8420b43bf873a0efa1e0c39d0781118e2b884628b0b15bc2c243d5873e0f52104c1b3041108360d9820c841706cc10544658ae21192230c57108c1119e2b8846688d315c423446e98ae61ba2370c5730dc11b962b986e49c4b04147124261836a0982131c1b504c5097e0da825e84bb06d412e506d825a41b20ccc5750331064e2ba8192832b15d40ca41978aea065a371c5730dc51b9e2b986e689131434244513986fa44e285ec68f2179299e0d88a66a0eb143483a50678aea419a8d9c6bd0d7618f44dc90ff0d55066e2ba819aa36318a432851af8306149c22a51ad879612042015081824613f42b381472206420287cc46b08e611c45e490f9179546ae30586a8a1cf0e0c87351a982460afa8d3c5e30c19468e2af911aa3431bb45e9519b850a0a347d251278a12236446d86ed17a61a2435686b121cb199c4dc4bd189f61a245e84bcd8f261d2a5a9c15502b204248924af18aea43923dbc37d0d6704d416344ad85ba048c86243c5969212b43db851311b6182c88584950d661ac427483fb0806174c02083c4891315bc2b084890afd2b8634486b08f6f2d245e684ad179e144c27988d911b61bb45e985730d12398c5a98bb32342057c0b08af115c22f02256cbcd169222e45e384ad09a6136428b850f139e1edc5e747d78aba058419a81788f6f01ac07b84f50aba236446d86ed17a62f445e08161066a465487e82e905ba19743558bb31776180430289b9218e094c32d44ad979a2f1c5a488b9224e466c4e780f70aba12b41d2910b179112b603584f5093a12b43eb882f0f6e1ccc09f814105ba13345dd83ed0d1a22ea8cfc6632341466e5e6912703464662885c56f221546662b7919ea197432c3df5127979e2f1c8938b48a32f04b40ab51278aba236446d86ed17a61a245a98e6317660d0c27a8bd122d605845e04e638d121ab4358866913712f462b985670d7e398c37086e317762e8c320838117962bc423880ad02be04942bc90eb03052d4e32e86ac969322e45e891a3139e2d245a98bcd0a0a46625a9cb53178e14348cc4b5385ea01ac2fa91269693466c8d189cf232e15cc5e88b531cc62f040b083351692446c2af912d17992d268cb8573233622e45e891a3139e0bd45e3806b0bea2d24893c50301ee44bc89387d7099e20bc399814496a7466c45c8bd12346273c17a855d1776048c8d3911b0abe2d4c5e651a797a22eec34191a32336465c45c89cf05ea15cc5e385f5224e2d265e6855f1691449e281865f225e449c35251a5816602dc012512f8a06157489751a397a2468c2889198a347466c8cb85730346467a8d0c55d068645aa8cfc49b0b094676094905ea3372f448ccc6f7179d465e5e886eb17a54656837813ea327067c86b50a58ade067c8525133821e44ca8c8c56d024206128c7c55701ee42da883c1af220d463639a81468f73208c3dc518b893a03dc85b907b0959461603582ef230946268b98398a0e302b483847a58ad21e923a3c7a90e8d461e03591858aae03dc09f8b55216d1d263a488350f3e0e628a8d15117d91e9605687a4a3070b5c8a9477b90361dea8c0c2e9176545fe34686b0969b15bc0d08b4ca2fb15cc32086e10dca1a541c24e618aea0e0c730517b8aea190405d86e109d2))) (q (q (ReplayFast.packedGroup 6 0x497c7518ffd042e3b02751c21904463a8a92fd0371fe2086c75a416f82de151a8e4c5d123922bca92ec5d115e546f627991bc823b13cc08e525b865a20ba92cc5d50385495e73c82111ce949561108f96a43f487c3a552538e661cfc0ba5251a0f205ea927c6210411493610a8f02a497316c651823f191144f609184fd227949262e881c2a393003c008911c82fb156c04e817c82ff17ac8e4417582ea147c0bf451b88ae146c2bc45238a461f8a923c049009a12da922c59d001e16b408986772175490e0568188a483140c0a1523f94a642ec0258112882b10540124e658a0e399291cc507080546960218047096d20de31a83c9081220dc36c5083a472469491c8199032e04cc841523da23a1b9a8d6d1ad222d48ee26d84eb080102e61e980b908c5435619790d4a47305940978194a46f0f141d452358bf648ce03892318e36203289ec0f50aa244f489b522f8812115a40ec0fb1039489e07d89a0979f04cc5e7478581ee13e40af8784a427048c0908a40969f158491343ef8ad20f241f7482582be464240fc0fb242511660568459031510be2a983a5085d20762aa90c48f0b04945a791ba851f12bc3c2828e897f039409c43df80920f662ea81c6828b12741ec87d50fbe17fc3f08697103e05141ef86a4896304845a7919087b3127425f84b1103a051439886970fc220941ec481d87b60f943f0881d0d49178e2f285e309dd48b627984f909ea28721c7c5750ae60e3a915c123028548a61d29176a0ab18ac1d29054a427155490947c38906160a3c2c7c30f09489e2478582a19f0cbc867522582c2157419a817aa44748041fd522185a644fa905c0f52415487e39f817a8e8b1d143cb411da1d647ea08bc11d001a045a90ec5130c160fea909c1230cc6484a8d9c6890dc646cc373521b93721aaa12cc259049e19f290cc50f2219001e3da8006a42f188410552158c9a15f222cd15b08b1484e16990c4a42314c42be520f8cae19ea906c7350281482e1698142a413022c10552078f0e1cc2902c47b08c9480e32586aaa40301042d851ff8742151a8fec0ad03050f661ec86a4a3f7152c2bc51f98c8211828fbc4d708c147d61d2903aa3e7178486351f18dc61b9c8b486b10d7a1aec2f085c70b5d421686386e094cb058c1b78186878b1ed43ae405d80ba421428891ef0b02157c1e28a64a3df01740d19084a3db173c1e051eb8a22442a8f4c15f0119479e0548192a3cb057c0c24bd387aa13ba217c4ab17a610ba8f1c6b90fd147862d08676a3bf174c1de46558caa19da8eec6bf0dd1476e2748402a3b30f2c2304b5395e22d4a8ebc15f02f1475620487e88cb71a1c32d51d3808e0efa8e8c543088d473e2e983c2a39b0f245d151cb8786173c22351c980be07828e3d0eb0af1471634486e0a387135c2758156a383175c2d847ff8f921ffa8dfc12902b146f625785ff0ff615e28dcc36b02c646ea3bcc5050ef146be28684950b0946b68818b48a343048c1709116a3370e0c0ca518d8aaa03ec33184aea06b463481a51818a0e19b41da8a52885b10b43e08742a2fb0e048b5517b802a044a8b5c6bf0dc5456e3e4874e8d2303ec86244d1a18604fa129c69104a6196a1f7c4d10f760fba8a5c5af0827104c31d8460a24f05a40cd43f187e2433686684aa979704c45e550358e9a1f1c81a44118822110a887c12305c2051a884c3c908a943f602083bea1f3103c2a350e98a1e15f2871c4d70af9432e090815f030520de41b8452a10310a45e9c7c10fb52f461f490cb08512f3e0978024979709440764bc98ba60f025e3c3a51e5119fe20684608cf319fc2cc86789783143c2c243eba19a0faa46cc55b01ee445c1d288d88b271c2c2c94bbb8b920f025d9c55f0a0a15f25d1c40908a52d262a891b88223294c85d81110781236e46d8a52939f13a435848db80960f0246cd0c322ed22ee2b0857c8ffb17241de43cf87960fea02eca650aba0f145a485091172273c1e78bc700d6140402e846b090e126c5e58bcf079246e483e87fd17761ee434688bb07dd1de62af858080bb2e8c45c89cf079e2f1c0358a650aba0f145a4850921322f3c02e847108e62f2c5e48563081a2364221877914a612dc04c87330ce203bc39f8bb3068605fa46ccba314ca0f1484c8bcf079e2f1c02e8471179611cc5e485710aba2d2446c88db07761bb45e98bd121f220d41e890c680bb2e8c53283c521322f3c45c89cf079e2f1c035855d093e2d242848d691c2a41f45dd868d00ba01fc01e804121c63bfa5d1c9cf079e2f1c28088b900d629942ae83c516922f0423580c9090e124c24d8bcb17922f3c0d28409079246e43fc87fd04b61ee439a845307d60e8c3bc853520fa2eec09a819b17460e0c31a8bd2a0fb0b748404bc1879e2f1c53283c5169214245e0907d179e0694238847317962f2405d840d08ca19048d04bc1939e0f3c5e388b914ca0f145a480d517811de62848a530ef212da871c0f5097619c45d94bc180d61574284907d179e1bb45e98bd117820d3419a8e48826f00f402084b680bb04dc02e84eea11f0eec52943cf89320f3c53283c5213242165e78a65078a449c5a4477981de19c48c0813e879f126453283c5169214244e7907d034a15d406a860b0a1241f45e7849f11b6100c1ff91ad09d613a41e683cf075e2f2c8a58bc908de) (ReplayFast.packedGroup 6 0x34542738d25045e2e146ce44e79a2a340411b864519fe49cc1148d310432362c2738d7a9a6319146c884e71b0134966d58dd7042e084410c8d311b0645446f94d1593a24ad2680c9d100b9200e2f385cb15e600240ee44e78ae215cc2f581dd0c8600246e444e38c42205a11bc4e71006138c92a80c113a235946b88d35046e4a52271c80313a2017427385390a6e340418f82571a4a186c105801f0c8a192c2718d149a833344697c6351985138e30d81b309c6139440485d10be216ba693c8090be134964e8805d1a0e0a646ef4d0193a2017458382091a4e373430d82231bc1200e06889d100ba139c6928d011012341c401861b21e6082c00981d89a4b15c42b98575018e2ddc5738b7f16b202b41bd8d3c9a03274402e84e70a7214dc06880d51a02346418f829724ed3466103820900163722680cd070c963402273c5730aea0e2c953929b09ce27448f7926b101249ec06880d51a0e34643258d689a3315c42b9857516ee2b9c5bf8b59015a18d46a044e79a32139c40489d10c36082c0458d629a33274402e84e71012343a273d2a509ce186c105800b1b8a497468a88b89a0f35646928d19043e34ba273c0c109ca135427386b1044e022c0a48d071aa9139e296808b0416169c2d285970366381c18984e309ce13540e28675234a2bcc15280cf00ce44ea6b1cd1500b927464e892852539356e04581489aab22e4687cd631ade087c6aa4cff99fe366410a8dd499ff084410f8da693a3274406889d125a2356c14f8d55251a07bc0678cfe9a17189c2d747a983521ea2681cd0b1af607946c54d019a0635cc6be81ed1a01340e6c38d0303ce343a6c3c1e503e636326bbc24f071934ee2cf820a9a0f34ec0678d871aee0794683528581a227426e2c64b24ba37149428d7d03c63632942c1eb03e235ca6e2cd871b8a079c6bb5151808a49726e4c59715e535ae0458206844f172c1134d3b819e4a140f781e31a0534e602d80dc93a334e496789d11b9234e469a8d6509ca15cc273857525220e3412782c914ce35aa69cd2c513a2031c69c83971a7537264e892cd018e0e5469c4d159a2a355410e8d629b7b179c0ed4b8f8ca609325c6c6f5172d27464e88dbd0ae215bc2ba8b8f0dea2ba45c680ad16b536f627284d5258a035493b8dbd054645426decd6925a636f43258dc8a5a70e5c68581ef1af54b1606a84e50ade139c2ba84d5258a4b4c35652d982c6464296bc5cb255d49de2b784e70aea135493b52af807e2bca6accd59044208746ea4d69a55e35a46bb52d58eb61c6c03652d3854249da6b4cd0703e637126accd7b044636024e8cd151ab60e5c1ca8d631aca35646b58d5b072e358c27384d525a20a840aa85710c9e191c45c8d691ae20bbc22789d0a5a3139426a91518d5a4b126b5cd6b09ca15cc2b784d51ab61ac43519150a59f345494e8d591aca4b361ca8d5a9ab3139426a9291061a356496282131aaa0a7c35652cb8dda3332964c2dd0f094b1e3768950a58b15cc2b792c38df21bec3778cf6a58315cc2ba892f12b20dcc45052bf965e0e94594436b86d62cd2944c37318bd4a1668081e91ae52c1e2b98575160e4a149449294979717ac0ed4107820e2f2a95ec05f03b14a1695e8b07a50a2c1a95ec5730aea4a5458f92bb86f6326a94ac5730aea306494a90f325722bfc1b08afaa5730d9c1bc8bfc960f15cc2ba8b0718160d9c57e4b078ae615d41ac835b160d4ade37d86ef18514ad62b9856f256143ce29c853721e54ace60c86eb182d4ac660a86ed18314abe95781f503de35f2957cd0f03e23402956c05b03b94aae02d81d8a553016c6fbc5e703b9377e6fb8ddf0d9637526e4c6cf1b9137de36786cd1bed2e3e2b885730aea2bb45c780ad16b92b96029806c907320e4576837516d120e61bd837715c91b6641c86d8a54f15cc2ba831307154a966b786cf1ac54a8e37b8cd0a54313ec656529f86ce0d841ad8b14a53b358c1cb8d5aa53714e429b84e50ae6139c2ba831f05920e3294cc37316fd4a5e1bc836d163d4a562b98575180a2bfc1b98c18a52315cc2ba838aa51b4a3494852938dde2982948c5730ade1bbc5cc528d8df64a32947d12502ad4a362b9856f25172dfc3768b7a86d70dac64d528986de0dc459a52878bd60772942c5730aea0d941b18357164d4a0e02a81d2a503176c2fd41d180ae08d40e84b858ae615d45c2838ca4ff0d9458f527d86de30625b8c36716e149ce6d386cf1b3107462ef81d0970b49cc1c54b83970a2e0c2378b80a4f715c42b986210bd6190a93cc09120e549de0ab81a4a4e714e429b9272a4eb1ac4356860121fd47ee27991faa4e7093c191527188422e02937c5fb0fe21d92936c5eb1a1949ae2b885750122017c05e44cf8a2e1ac215ec27d05023eea15dc2bd099e0aea934c61b102d43ae03887b50e393c468758f11050e3e7a875c27104de3c22266c3c908e211521fcc3f90b9201041e1442f89ea10ba047c0e7011e0092260c4c1099a15e4875818482a7142c03c810d02a51c563298714a4cf01042e483f90781499602280a6a4c7033406b8442a4ab18849044f9d807a01fa754c2ad01d2098a750cea91f3a3a8410a8e929f3b086c92a4ea99d7a3edc1098ff89d373a6c10b821d1f393a6e75482111d35498610d9044a4bf002400a81149ffb007c00880a69d47)) (q (ReplayFast.packedGroup 6 0x4d3e37d86ed19954cee37686fb1965494637d933aa11f19b4284908e98d331a4928526b834249aa2a5c4f30a9548a627a9228828b14040a2524580424912416c55d105920de2368836a443048c91043f189ea0fc246cc4f911b12f6e0178bdaa69b103c313534b85324d2632b867c939f135c4e753478cc632829a2c35f06c6300a9a1c6bf23894d0630286aea47748ec63b837518310f3630183cd07f54cfe0568456a37b03ec8de533d894a128c12f43b1891a0ec28ffc0ad23fd4cee3768cd090370b7440d533996b202b45bb52ef8a1212e283ec06b20f94a7e30286aaa40b04840c442d5a5de279416a89f4a3ff0d8c0c451f9894247fa3d6c6410f59202e0da929e8e5b1cb43d8454b8a9612aa3d6c40d24090b162b882c48a3f13a4033451b8f5a202a11cc18704721dd43a744578dc21b8c31983530a36061c28f85270af21ffc22b451b8e9e425c3e487f90a3511ee206847b23f110563208414a66f121c8fc43d187a2201299ac37502be46ea85ed0bd21e14cce198805ca66303dc257532f801e0084089532d8112029a995c3311b91107e20f92728d1f1a3c37153298b9e16c2993cb7b0de22dfa992c2151ea94c8e4df81b913c910de21b83c0860b012c18244bd86be12f2990c3a515354c7e3ce876496e30d645b8410d824a0d7c0c4404f8a2a0434027531d836a06c41664c6986ce31a298dd09721a14c6607787d6a62f1b848f790f0a28704941ba9142a62b173c2e68a52a2cb04941ba915d039a4592989c04302294c4626d84d9058e093c5fa530f8a664c361c286e2a6170dec6065309891a0ebc2215307a2e605ea971c02d0379472e8e58442a34b124484c4dc98ab602740bd4bfb808a022c6e4820a8ce7124c22244bd86c62fea1ddc673077612f21dbc427133104de1d292e32399013e1db8137234a491c02753058af6190424185310a661184981c4e90dc1473623691cca6030ebc28387ab00ee0ff297fc3af07fd195633c85410a6619541dd85cd0881185e25b861721754bee16d82e705e6278a944c37925114b8e97192faa5fb0e9497dc4f70aa612aa97cc5cf07794bde2418bb2882f189420b52f5a076109c75c52f389be1b82119c50504654bc628683cb08fa0ff23d5c39f0f554bbe17682e1185d488e0778cfe8f8711f41e5850d2446434a2bdc64109061f0c2bd857ca5db1a5437052eb890a4262974c40924e54b9e1b3835f19154b9615685cd21e535de1b3836318510c861918d7706414b8e3e487da8fdf1f243f74ba38812096c3f484c717454b8632092c4a5bf01ac0a351e18b2a478296ed021050e3eb2788cf111f4a401413a8f168d33168c2d5869925294b6e16f8c32a38301348e052d98fc61fb2754cea9054d4b4e0748260a5a307640ed80630bd92eee1fa8bba9c3338647b84f038b2e169433a4e199e0604f470c52cf85860b2c0988260a59b1a5437351e38ada478a962c48708c94ae61b792d8a56b19e478d52a7879a17c20c1c183015211a2952c5d50ced4a7e0d782a4a53b07ec1844c6986be0d646345251a53e494459350d38a1a11f4869529ba2b6115294bc6610cbe310a94ac39f094213ba948c5970b3e1832076c12701d94a3626984e102a94a160da81b1059149ee26f84a304c20b223eec4d70fb949461ac9250a4ef100c1fe85c90b6149ce24e85530fcd433686683e8a3c7058c8f1526b890a15fc26b84db08c6150c0c952298aa648a2928c35506b62c7240ec6631039482e091920a8d4b140c352436186c24a5a91dc37b25711c561368714a37b152c8de42bd850a0af2887c503221d475e2a891d69be715cc6f943058ba60c1290ec08b24c947d601f844aa3e3143c8b4519b826a466a8c6c4f9231906ee0d381ba8f6700d43d94cff8a0a33fa1efc2a307bd47be12b90bc8d27422c5d9849500c11056233846507a61052347c6930d1e431c87886e488a711c41e48452a24b425c2b686b921a2058c26487e8a0d3102483450f3855a0a9432b86748d4b1a0c17086a4a06305a40c94fc7833a04a40ac8af12249133620484cc9c0f1bec37b89549be712841cf85170d1213ba6f0c6fb1299377e1ab835511e5375e80e8eab084e405a6e2cdc51bae09fc1448faa9baf407482682831f6d373680e826d209937168188fc704f641326d5c4930885369e282855f14a5367634484ce9b3312346c14d9189ea13fc4be4d8d8932360a6c5d23b20fd361e0db8ea1043e3a6a18ac3150a8d358e2b984a1073e259634a8d6292bb2594237847312b925964b2847112b5360e1ce839f00fa14541fe4d7b890e35ea6c0cd810dfa1bd44c44d8192aa1bc44ac4d7d88da47d26bdc3a1073e47e26b9c39d073e48726b8c54b24a247ea6b7c161104d35a628484b69acb145c250839f0d1a358e09684ee9ab30cb40b081789aab2d2483c9136911703ec07a888a823b04740c24d3d866e03fc2ab90b09a6b145c8b44d31928a0e944a64d2592de258c1d2897e9a2b08541108feb1d563406045820c905b1cfc416851d0da50f3e23f83ce99ff157c25b430589660f0a181c3050a520c0a25fc4bf01ca0024089482789f2209a30ec5e10c3a16ba5c2c50f0d1247c2583cb7f15ce0de45b14711808e173c38844e796fa197c5bc42378a7214dc11b84e706a60c8458344e789ce08dc5c28d3d018e3592273cd01046e) (ReplayFast.packedGroup 6 0x49c83f53cd842a088473c85bd27a609949e653d3805a4f3e9e781bca7a307bc7a953cf8eb61c6c036805301823b2a9e6c1b7279604f414081ef01de01a40a889baa78b4f1479b53cb9e6608547a953c98f6a1c7403953bba77639fc73c82191d0d4f1e7978f3d04323cd27c6cf61042a3e329e2cf83042a3d62926d24d1ded4c969e2821f26494f167af82111ef9199625386648f673bdc7a88f53095200d417d87b2a7874f0c797821d1ea94f0e10b82131e694f0609e84270952288a9dfd2dd15c14ef67ae82171ef54eee9dd8f5f042e3df29ddc22304363d5234ec69d1ee61a8c7c5469d8d3e1a747b753b98ba218c228dc51b0bf94ede14f83d8a53b068486b4b8d864e4a721e2cb8d17350eae2e183ab078a06ea984d30924514ed68cd85451cc11e161af82d90f094ece2ab80f706b20ca4414538f8a7a47128acc68922b14d9e37686fb18914d2619d83988e4b03dc8bb40af8e061c9405753098faa096c8e653018d1245aa971c55726614a5e33892ee82ef155c07b8176a2771a248be50dba12e479285ac169025206740ca4fc7825206748184f1b8a2e3f1a5d8c1a31f452ebe0fd8f54975b0e6485a8b4a97572f343f140a58b921aa2027c0a50a8614d42468e652612013c073936701464c0489d43b389d20ff2052c5430a6a12341d980a508852ea62898402811f04a404742c3836a06c4161424b8b6e3c6a001c00500060acc125858d03a52e9e0a186508a471d3c3e4874d0ada0f24056852308b52e963468517236a1ab42e39348974337cc4ac44d185de03dc03584d0973f0d4c8b584bc973b0d7c1ac8c6695f719843318b3e8b4b169413144bd897a2e7458a835715f52e761aa835d15f92bbe3da871d00dd25962b98964897b0d6425e49cba52e33243318c468a3317049714497975a125c28c89ca94c719048e2451983462ea224bcbad14c601749d88baf0a1e2ea40d08aef02be2e9c5d08b9d092e2e7c34686ad067e197433890da892f01745d481a115de4ec45d7850f174e2e845ce815f05b20d7c28c87850e9a2eac39a8bb30abe19c424b90bb174a03bc280922a974303d419b90b117422e7a5d3c5490ab615f42488ba697430cdc07a9369271e0d645d8915f1741436e4138baa86fb0df486d509b8d1a426a9d8c6f900b92ea65a793b10ef22eac5d391af174a1bac5d8865f25fa1f5412d93b30a66126c2c284d90dc218cc32091cd17514ece24d8582a76345145d753afa2be4dac92786e0a75b473427d854d0a494eae06880c103254b76323814282cf059c0c94f0983de07a47c7480f9e12203c96e53a9a04209e478b4f9f85123e7a9d3c2731f5909de13b826d05063e8213bcfa504ee40129d2c33702be467c8b3931b898a4c6c39e51678aae459a8cec19d23394e8e28b8689025215d40cf912b0a5e14cc29a84ef238a01840c943118622098286cc3451b9111661e484588fff0dbc95c8bcd06630584198929c8fc71ae4199929c860f1ae419a8161060d14963ff85788997132c22d41998ada1f1c3e687e30ea61492047c19f0a22023c0cc47998d1a43623b7c06503b908e61c18b8484030d741cc90b52719050e4dc86bb2389023e047819481c3048c1708142815702b411c409b86b210242ad815f0ada1fa429587e70e7a1d4c3cc87c502f642dc9ab90d106124734018809b01c202ac100870b0edd4e86167874923754e7e27084d302ad17162e286aaa73b1afc1a4533386524cca9cdc6890dcd342e25084a30a7614f46855399a7323bf47c082851ed54e669cc8efb04fe3c129ccc27d05163dca9cbc5c907853eee21083e307513e8e2888584880b12a43cd84050cc93c5622784749d43184c1014e9b9c0e0a364a886f9130509d613a8c270df2305213ac6fb0dee305a137ce9b04ea0a34144826f1e293a6e74d8ea11f7609e47d04ea184e20a2c7d14e9b9e0e3c2c1398f0c851b09d478982771e4d09d6146828704ea404a747cea11d36088c10c8e8ea72b194c125472781621c9c3b753938b7206f29c8c1e303794e3e1b38828a4570b64915538d815a04940c4538b834644aa94dc04b088549ae05492e082cb05940c944d189a248a23d5c48524d513060568363030e130494d44118256067405b8192809f01f428a8563075e3994246804f07fa04243d580a308211cb6081872d075904060718100812302441065389870205a48b5907709da138c0cd408f82b2055402c803d011d4e1e01f93858b96071a9c1c091040d4e06252849f02354dfe32b825ca6fb014c0148070a6f71f7c3a38174a01306848d746238c4608327d6cfad1f46404c13d90089f5b3eb47dd826920413eb6133826f1f594de680e82b3201d4dde2aa833f26b14dd6172881ca6e7073411d5371802607729b7c67d1ad219da9b6c05b00fd2f4e2f68bd2a5f74bec82e536b8c4608229b4c0f510514d9e0738112a6cb127c251867c85bf1a0c16f9142a4d702ec93581a10a6214d4231936389d6064a292c52503150666094819f03314d8635f86e0a6bf00a42d984271e370f941d44f099e2e3c6c1448f08a4b7058492d514589362f027e3d14502ca3f1a9aec6ef00b91896312820aa6b703dc258461d8b8e18729acc0f710514d5e0b18359030d060e08f84eb03054d5648d9353825a1a349425351859e0e62304c60b2369180e3048603218d)))) (q (q (q (ReplayFast.packedGroup 6 0x1be45f143ad8dde0eb2202c55726b10eb637c8bf087231be457b42fb81ea3c72158c35521e90a4e0af8121227d0a4624d8bb2849b1e841cc42058df61be45f641fd8df61bbc5f741c98cda199c87841ab8af6190429991c4824f440c91541038a9a15e2073c15f08b1037e1eb92f91af902165f493b314d501be02983e500e248c42fe400796b21bec5ad40018c52039c06f93c706a2039c093821b01be39d40038f37008e4f2c31493c701a63ce406780c11c1a3b24000802b85f20d32000c0530c2601bc7a081c9010a3cfc0818265000200ac7798293171e3cc2042c085045e113c3938204820706ac081864700e23cec38e86a10fe217f20e4c0850c261e043be87f10eda08141178f3f0356040c32384391e75040e1f38102835707d4081c6471e7501be042805304ca06ac14a82a11e623bcc071813d005607243b58205045e08a479f8f2d03fa1dfc38d870d00da01bc08181f507ae129c9cb8f3a83fb091c1578bca83931dec38285910499037e00381270436037c84e8e81008a4edc3658f8481bf001c0938219213a3dda058c5df089e02c431b879d0e51001e15881fd01ce07249e58f3b000e3bcc09e82911e5a299c76480df00a600bc2dd83e315de3eea148cef3027a00bc2dd805503d2193c79c83e327923eea06fc64f1e71001e07381c92796049c158858d06a20a4c1508f4104ca086c73a80c11d92014c0038f310ca6010c01785bb01a63ce41f18fbb0f621ed41c8871d00de01c409d82f50cca0452003c02f0b760e6c0d580df0182034c7648f39010a014c0038fba83930ac40fe858d024e086c0e48e8505220a740e04291808a4edc7c58f6f005e01a41d18f0102a204f414284a905f63d9c148869d07590bee25485bb05f50726158802f0b1a16ec093821b0b9607241138e7d1ce2441c09e8265053e0a447458e7b09520bee071862b0e590ac60fe812704360ac417d8df9044e385a17dd2d7019e3a12158c0e7024e086c3ac8e7483fb1634093821b01ce07f41f283e105f60ac414e840485f707f41f2812704360bec70480cf1ce10bee0fe83e107ca049c10d80e705f60ac61588e7485f707f41f083e5024e086c17d8405a3ea0ac46fc43ad93de1cbc4f542fb83fa0f942c6812704360a7c17d8e1b019e3a2a17dc1fd07ca049c10d82fb1c22033c73e42fb89521634148803903fa0f841f285bb024e086c1588e7b05f618ac1d642b1819e034c70a41fd8b1a049c3cd821b03fa0ac4202844b23ea070c0048df90b2a077473b81ed0b651016132829d053e39c474587a91cf90ac62f985bb07460e6c0d581c10e46099414e8291019e03040698151101a0ffc15880851c223db477d8f63005e014c20241fd874618a42fb8673008a07043918af304ca0a74148859503fa17cc2dd83a3073606ac06780c101a60ffc0a8880d045226ec0ee8051056238447b68efb1ec600bc202cfbb01c6001a158c2b11e0a386c09e81f513810ac63508405056238224ddcf451dea1ea47a7480d9da63b1c76687a98d4210122fbc21b101a1ea473b85dd045239a40628df9005e17da3d4c7a91cd208bc74485eb0c9234e40ee47a98be60e8c06280cb1bf20ffc74187a91cf920360228af30b2a070414e85f30746033c06080d302a20ffc053801303ba20342108b81143632a41778e1103da3d12406cf4b04523b3a3cdc5f30746049c10d80e71cea1e6c06780d32796383479c83ff0f5307d4938479b8832049c073821b1cea030476480cf1c1a00bc029824b0f6a1c7403881f51e6517de0f685f68eb3033c70645f780aa48cc2dd85fa8b6717741f285bb24de1ea22c6c62901ce4f1c9dd8759024d101601c85bb0b66101421f858d101a17da3acc2190e460bf63658f8085631a842dd802f03ea146c31583a8824f3d4c17e8f590b76049c1eb80e71e5e18a43cd8f610eb20ac422581c3009200fc2e58ef71c1e362c7ae828503ea04f44dd47598c52039c797812707ae0bf47ac85bb0eb21e6e92c85d505622bcc02293ba8eb33d543688f608b6700e43cd42b185620a7401c8ef685fb039c84e8f2e85630a7414f8ef71ec20ac43cd4127824e383c0738f2f0c5242747ac85bb005e0bf47ae85cb220e089c57993bb1cf2012414f84271dee3d84158870885fb039c79785b300920f7c2258f61053a0bf22d9c1271c1e039c797909d1eb20f9401785bb0c523bdc2d993bb1cf24d7c15892590eb23d823d9c0550bba07b40e947599dee383c7a98151027a0a144f342b1853e3d8425482b08b6742747ac85bb008a1c8c2258f6109521e6c15882fd8da23d52158c2911ea20bec7a9412781ce3cbc96b8f5d0b6618a48fa92af0baa175c7b08f59019e4eec73c8291053a1eca073c215044239e407380cf1c1d039e10a82211cf216f431481b7005a039c9e293cb03de034c7ad83e30182034c7658f5b00a643ac7dd40e78c5208549e8907f01ce493409e8f5281cf18a49928215044239e49e8907f008e00b403485bd036e3e340de87550eb20e449e580e71ec20a8409340e78e0e04ec17e82931ea2194c85384a7022a037c07380e5272a09349d582af05620be41c28f56a14f194c85342fd8276045c08984a701be03a47a8865305fa4e5283fc215044239e401680690b7a18a49e68ef7279e3e3613281271f1a0a0c7a94127808e12cc182811b022e) (ReplayFast.packedGroup 6 0x261c4f58263124e232c33881130696243c07a823f1e25232e34485090aba1ae40b08569073a294c25d86a90a66158c077860b238a25ac3eb895f0c6611b45d1873c9133131c1d684f9113227ac28988c1231e03dc2ab824b0e821cfc8c582ef0e6a1fec0a088cd11960f8c8fd4899898e0eb444c88c18df6223a44cc24b05b20bbc460452b892a35ca263c13b0dde1bec26388b711661a24536811f11320bbc4348759049622ba263c6fb10b214ac263846b1ae6257c2368974898f1bec42c852b16961d3c3e4874b02c61ae4263897592d627344ba897a939b04ec25bc39d0022008c2848563096e294a263c569081215643f384c708aa02b4480452b8dde143c09d87590a5625fc4bbc68922ea14cc4eb91c48a572d2c3a981630d7215a424e93b30aaa14ac4b98409110525d69d9888e820711bc08149738a1e442a4b8c4991ae5252632e91f08eb30e74008802319fe1d646d3493582be248e837916291571a3453648878a1219c425d4859910e252457a88590df61bbc37c833f12e625dc4ba856f12e21a242878a6d023e2d5439e873f212e1e845c0893521a222ac4e689231bbe2e3e16c83989703457c8be813896ab15744a4833f0fae05e449a815f22fa22aa57acb5512ea2bd4386897296ab1be44a44af58df6252224bc671092d2bbe2ba816923f1125e285849694db15bc287929494d74c949e34a1b8ff61cfc3eb49eb8d1a27324ebc6470d6127362ba81352529270627a8663105d26ee2358d8312b925c61ce80ef01ee33fc4b845378a7a14dc27749a598520d5c65248ef80d64652476c5511aa923a6474925119ed23ae28182ed052523a637c86f7199d239e92393848c231be461540b18c2202c214ec049053a112a470c2830a31237e2ea934a8caf195c9bf834f259e008c83548d580922bca23cc4790b05234e3c88306838b45bc0e241a98352177c0eb43cf87920e9403583ce906f150c2204497821e12ea21cc10f252d006e021801b02290fae24d8bb0879f155c28083eb0e490eb60d0914483fb1adc3428377106d02160fe80848723143c88d84950c16437c2af86ab09d223520fed35d079d021604283ad00b902160fe85770daa0f3c02e849709362ec45d988e1276229ac5f4808507220d8c9bb408583fa1b541e7805d276229ac24d8bb111c22ecc5f480f7010a18cc9828439169a40242b08bd72612234a042c1fd11be239c2be84d926c21b541e7805d169a02141c848e7893607f2471c3832599238602e86d5079e1be44ea48df83fa14cc37086e509b2126c0fe83530abe161402e86d5079e07f45d881a107221be45358be926ee2752469c05d0daa0f3c37c8bdc91731f843ea92fc90df048446c481b8ab2206a436c485176120367e98ee704523fb23d8c557228116361a98404879f0f3c2c681fd0a1e21bc43693be8b1b29b41e7c3cf03fa143c8858bdf11c2238c9df43cf83fa143c20c855b101a0f3c5f287b10cba22e435884e90d021a344698beb0b1a2f6424a88d587f62ea42e992008b1b12745df85690ab60f2427a83a509561f543f0870d228a0684091858c91a70a440fe48b98ab620341e78be50f6219740fe85f30c162f6440d829117d51ec620481fd0d5617cc30587b117b22fac23683c909ea0e9440d86cb17a10f3e40681fd09062ecc5f58419079e2f6402e88b909a21c344eb47c389d21a1c8a543cf89062ecc287860b0d560f3c2e987c2901b07f40d581fd0a1e1a2435891f1101a237c469909f0cd223ac47489b891a707f428786890d6222e48f885c7083201741a888d5277e007400785a911a6029c5e488e691ab10642d3839d11aa3ff4473c631067e0b8c6eb48e588be2f4a46fc1fd11bb143c34490dc901b20340fe91f10a1e1a2435885f30cba156c40d860b03fa143c34486b111be237496e481b89ea0e9423683c9219920360fe850f0d121ac447288e725b91ed60af88268f632ecc1198da70096123c5dd418582be475c85481848f531a1c8b8479d8a66189a3cdc68b0c021ac214fc29f24b11e565aa8140840b048c40d41fd840a07f402e477f85a644f23bdcf6322323daa3bbc06b1c751dce2a8815f238e45723b5c2d90b67048c125d18f16aa445a11dc02f0495081610285b3047512de25b87598ce2044a09cc019004604e494a423b84761d6435546038a121ac21a4c6890a26180c358423b91de23b4344823b0b2a16841a4867d0a1226e4358434984761dac4e986890ce22f9c02e90df0c7a2f549b08bc311720bbc8c38a68847723bc476877324b2017445c876b13a62edc174849711de23b4344833921be2f54035823b1f4a4b7480d81e71f9a4ab471d423b8d124e741a491c50dc6457c1c086330c820d4c11d47738cde19a486390f123891db67848e288ed7081434484cf0b661d6647788ed25b91cb61ba938c8e53101c93547278d124e6c8f986e28e271a240a184ce8b671bec02e4205840a0172265c57317964e3c968423b977a2bd45f081cd024a16cc11d87770ee61d44389878b03160afc29384ca8e1b068c8a2469d83421de2332c15f09f24d6a309c4fd241517f62ae834326d117de89182ba8b6702a40568be10c824b844028541260516463ca878b057511fe23f91d88b1b273409289a48af7171c33a85a10c1911663a48186810b126c5d98bb10df227540428bc48873)) (q (ReplayFast.packedGroup 6 0x8d41058f42824f10d409344c98a5a44ec4ac44898daa1222263c1391266131c89d896e898f1bd44a244c1827204fc25d84c109924d0c24444c192e2257409c88590c66208426088a9275a2292260c9710982256c27d895d10b2169c2d184c70daa190a263c96f0d121afc26344c192e2257442c8633275a15342048971108225040af84c111f9210637d887c904324cc49884fb239a096c57a44bb897604fa28ec6c90a3914b609c84c98df624ba25dc4bb0272132442288590022008c43c84b7022a24dc07b8879125e25c4249893111ae0d34238833b1e41132625d8577027221646cc893109f611c443c8841125e15e43fc87fb212e1cfc264891920c2227444c84888993145c4f58d65099222744e880ef120e0cdc8eb44c99aca14b40968517073a0e8485c926302ad12ee24484c9097615dc34486bf238a069428b89d68993007c25d8019017a21644b884930992208476780ad0df623ea410c6fb1141132642c84710df6250225dd13b09131bec3768958886b03d425d8914827f122445a813f034225fa09fc139127a122445a813f099210d45a78982886b007c2d3820b11e200642d190d703c2240c0b48575000210d47af8f4d04520304768443589422d5421a44c9827e0e841ce8493088615844bf4489912225b44948861024204fc1ce80110742008c0af84c9130612448648561234a1224278844312fa04544b0809901ee20840bb8eff0e820f8c90644c99252218442c8989125204fc430815f12aa1544478833b143605ec4be8099099125b64948861030204fc42c8891034a057c1ce83a1092215842218955013223c419d896d13131cf484b88cf120525b61ce817712fa488c0ba4929827e04e449e885923d636644c1896109f611c44aa88910aa215e43fc90971b0241848af8928827f04fc4b68139127a21644c489830ade14446c6896108da26ec45a81292326467434c49bb8346216409c893d12062e8400f8019030202f424d8ece9313224409c893d027e262445a815f10b204e449e896d027e240c4c488b50a9a26ec20484c112a926268ce8988974302a40568fc71169233e090815f23f904fe42c897f112225544b6855b10c20e741cf849b052225f427c80f7174211b44b0850d07fa233c03482ef067e04fc399873f0bfe05d4211872497432184148897d01ee004401181150936156c1ce839f17423bfc4b081a10a1a0ff445a88cf00d2057c177833f23292e86430839d0022008c4be811501ee2f1a5aac6bf13110dde31a83771de12626376898892eb11ac2048974943715448a044c9873a0e842b18daa827304e437c84c88aab1bcc4c3428d833a04a48944139827225fc09c828d0aaa3634430455582722164264828d143625f444885550d7212742b48161231e1cf43f4840920ea25b250dce072346260a146c4c902720a3450d8b550df222425aac49b17662ec45aa8ba117461be44be4ba382c20ca49d9912d12da23fc45a4ba18df221825aacbb317621be42ad8d9110c225f45a4c3a5231510b6204846d0ab6372404e842c9437132409c86f912c10a3609c84c9051a25fe7038982851b1bf414648c98dd62562264c8c902722554264895112fe0fac42682f5114221340908955052221f4889894c92ff06844648955073a00442d1859b00320fac8048b4f0ef221344a0860d00fe34c42fa806b1cb523fe2b08b4c910f33fc1ef8da6899304e470344c7a67e23fa25dc39d01de03dc443897e8273132409c884d098e254442c887d108212ec4b8894089770e742388a1b1692355428487fb12161cfc33884ba95eb1fe40814a1b929a03dc50d8b4889774c6425d495f88e21dca460c0851b0e3a3a272c4e50d5921567d688551f3e09da42acfad04fe09da428d1c723c91326263885902721322420c54f0aba223a264c951099225146cc894109f611c443e88551142153c42091c70a9e15e48dc87fb123a1cfc98c90b89083153c0ce857911421fe484b91b9123a04b442844c992a2153c17c840910fa2304420819d020622843fc909723c646e4264891d23ca4b046b248c192a213ec6c68940908321044508855825221463768ba0908310242a781030ff2425c8f191b919f2359448e44c78e1a04e426383ad1141131e09c8859098e15a40b18409109a21043a592b911f5210635c9273107b1d644a644c7827225cc4a2413992be143c2b788c1107a131c42c8af5108204e434486ef10c921060b183591156047c4b9852b10aa21444208409079211b4056845522b6062a57ac70d12bd25ae2af938a92bf230441e86fb098e0be442c839d09420e7c42f851712d6102437789870d122594493832b0ab236344af930d08da14cc4ba897b1ad2223c07790b092eb156424e83a509ea478c3dec7bd0faa10a436584aa92d71bec4b588c1107a1bec44784c712ea217a4e6c2d7073125d628b84a1073e363424989cd124e25944ba49cd8aba0ca417c801107420abc8dc90b121aa1d2c077890f0e7e4a5c91286ef0132261c8e58689261d230637d84c7118222641d689758dde261a465c6ef112923061d6885e907b1bec45984c70e1a20f244cc1291be5131e26383ad1132047c09186fb124e1a3437789871cc20e0c2a292cd033649b41654899898e0eb446088990b56216426383ad02760be4008802306521bec4bd86ef0a12) (ReplayFast.packedGroup 6 0x1d6c38d81bb1a0909863678da48377078c1d486d900d9000e0f181cf006e1d5417b87070eb601046cf803b0376069c001821d072e0172118c49f094a00f414d811a8007365c6ab839b087e0fdc6a1800304c217e46d640038396137c27082c91b260acc00180e304621c2c17c80571a6e06441c2426189461294185829504c117e6384842301ae36821fbc49f094a00f447841bb806e01046cf803b0eb61c6c0f18d0500aa01c46ab8d0507c6036c6d040738a76127c29785f880831d6c38d80731a3a01043ae87f103c6127c0dd88fd1a0a0fe41fb8da3239e177472f8dac91fb00cc0f1849f094a01541d4806d1a8604ec08a404183c601040258d0511f7350c09e882111e734dc3b0c0c71aad06ee0398d1d0066078c0dd8041009634146a18055075106ee3ae87f10eb61c6c29d849f0a5e06ec6d185dd0bf60f5c2fcd1cb077d06ee24f83f9272e34141eb805500e101ce3ae87f10eb61c6c0f1849f008e17e46d183f9272e34141eb802d00aa01cc0dd86d982761b646a145f9893e011c2ee85fb0bf20f5c35091cf1b5900de3b08036839f073c3b0c5bd0b7236943258da2839f073c3b0875709be13840e582cb11ee00de9c88027005a00dc6828d4311e6355a47bc26504d24cf46c941cf839e23dc6ab41cf8bba368c6cd81cf0c8e36a247bcd9b056a078c94180d51a0923ce24f84a511e3053408a48e98eba1fc471648e191c235fc10c8d7491c3087c1088da48db3127c252931288eb352409e8d08875307940168281027a4b549c8431d87520c7423a463788421b620e8c5df03a24c7c31b488b911632f246bc4271bc523462e69364918b10946f248b98d361bac47448b789ea448245ac6fb168522a696188a5a596334244ec6eb16691b7e27486df08c12246298846091171be46734879999221663758cca90a33ac442c8eb2901f1be465c42bd901e214415e8f0b05063c9a43ac66315ad215642a82771f59218665d86f7197121662108eae90ab4e9c42a4851901e0af413d827f1e191ebe1c292ed071505c62138170862f1a34344838c862b0c5c18a40b180ae02c236cc6d907c61ebc3e88f14816308d404080b0908b3afc7dc8221209502961de91df0149210632f92fc82e300ec0b8482180522b92070c50301c10eae01d83aa8e4b13e439247f98d2a4eba36cc5bb1f751536252854c8d3307bc470467589f24b8a20bc03f26d9025604a84168c4b025431245ab8ac6423a2d3cd7b0031168e686859f102d0b0e35f9316837f0b0c0df4555843e34522a6c4e124f5117e1b39288871f0e3c0f0806308bd14b634585e7099d1336301867c8993154442844c186de2eaa215c9f101ee2a4a0ddc13d00e505c62e19237037504e602d92868193011c388843d247247b200cc0190d36381c0644127815a0d8c0c340c98032049c26084c9085604e40648291109a23ac485869b002216ac011859b0cea04544a6865f0f6a44d419282e102e1132600c83eb0855131e27b849d0ad20f2445c44c1819221f209fc2e12269049e09c813f024e10ac00c4127824e130426386bf1cc1130600c812709821334264452b89da45f2266c11f0df2213448e887d05c2444c4a6855f15de1afc46444c9824e131c0d0905e898f006406488c88983049c2ba80190d3604a409c84c1098e14448c98698898f130409f80190aaa2542260c127027204fc00c8381214a10ae37c89508273006409c86f9125d0dfe34181230fc105c6888891c827f1bdc00c41279142032637c8018803f47343e287bf0ab610242b483a5261249cc0b8842a8033049c09c8019113a04fc06484c1116e1bbc4504019827e0324287856f0032007c263837f12b1131e00c80c9098e157c4a6849d0a9221f40af88590ad21adc2b0894508121fb43ec813f0a5625043868d3109ea1c9442644c7827e03241bbc50f22e9007e00c8139125d0066064856f027e04e442c801f1156359408f8019108a25cc2958933126223dc46283c908da140405682ef00d640d2073c4f90aae1d2c2ff894926610066377813f0192007c42c856f1aca0e74008801922be21944b9852b12de258c468807f08da01ac24d8bb31a4a396200fc13f0192049c09c8859003e24644b9852b1242247c23686ef12561a245cf936114da18cc479811f01ce21d2131c15f030d007e00f82630dde2412131c139098e23da00fc0190b46078400f8127017a0d7c42c85ab004602b41bb8263070a3b8476d82b31dc90dde42c80ad027e0324287856f09920dfc00c85a3003e049c05e88590b4e190c1c683771129132683090970f3e0cfc377918311a2131e09f80c90983143c2b7837f8d121c345c040c9824e032409c893b0982261c263837f12022544447892711660cfc83090970f3e460c46644c7819204e449d813f09824c044c344c181921bbc4a844bb86f21a1436c91e8824f032409f8127075a2542093c6ef024d12262b0843583424222093c0c9027e04e40938435075a24ea21ad13b027d049e064813f075a261a064c13f10b20e740088023097613042ba84c708de122429684c912e244ec09390d713d60df489c8d650a12245408980c910ca34944458f28824f1534237913b12e2258c27d85a3003224ac0f08435033a15e44328127112910d689d854d08de25c44b184fb120a169c00f93ad0af21fe412d84cd045e))) (q (q (ReplayFast.packedGroup 6 0x43ec35640618d7e0d2c35d825d0a6614240308a5303fe2152030c6bf06960ce435d825d06a6009c15885db00c2065c0d9884310e64cbc0f0c0f51e260c0478741978a661afc1a583390d7609742ed802706a60ac403080e50e11065637d8c0081cb008c008839d022635a2030c061032a039444c889a832b1bec49240e58cda0184284868906a6431c07281290a6e17a49cd40e58df62c62030c6bf0a66065484440278d7e14cc0138061211203940cac19f097903962c0802700c247c42fc835d0d7e1d6447a866d06a64e6c047c6bb21e1018601385810db217e416785db0d7e1aec12e8339069614f429985730c2e0184529839d011e491491f871110aa03942eb85ed218d023e2998a53073a0b3c1a983390d7e1c4481081b10cc2023c59240618a661aec2c086d90c2e009c2fc85db0d7e097419c834b0a8a4784030818d8df22c92030c35300c204a40cf819480c30b3c3888061002a0782030c11300120782013c5810db217e42ed86bf0d7609741a983390696151429986ff00c2066c8338129247e06340138616831b14cc2a2819b0252419c91f866d0319009e1679005035a03bc25980270736405a0c6d39b0d761afc37d8939127643c2030c3390bf21b642c086ff032e0d4c0c686bf00c21bec38d40618d7e14cc2b9868927364a5429b85e900c21bec8c08939218d065e35f86bb04ba0d4c1a58545032a065c27686e702fe3d9415b8f468e23401415b8fcc8dff176c35f870a8b031b642fc85db0d7e1bfc59085810e171bec59145818d7e160440f81a31359160629985808dff17e41ae82cf0d7e1aec12e835306720d2c2a285330e16065409481170dfe422433c93a920091bfe35f871106ba1bfa385c6bf0e161bec603471b8df2328a388c6fb193d1c2e16783390d7e0d2c0cf81170dfe2aa450280f51e2d1bfe35f881f13b51b662fc82cf0d7e1aec12e833906961b6415b90048db3136c2a283530db2066c35f83390bf20b3c1a584d906a61b9c0bf8fcc8db31afc25e45f98d7e2a541a583530bb62c542fc89f301ea0b9419c86d9022e3c5a36cc6d90d7e245c48c86bb0dfe1c2633690f127351bfe35f86f918cd1b6635f834b0bf227cc172891712320ce436c8b8518ce198481046d98d7e170a2fcc6bf0a8a04a40ca819f0b85176e1af86bf06b21bec632835f0d7e0d6448b891906a61be45c28b9c8b871bec63245c18a660dde1bb81a48b7b07fc2ea936e8b1314cc895454d8d62133c28781a489431b7480f83571ed60e64063879f09423b8a28cc51713722b82250c791087f08bc1844229845208bc7f143f7859a0ea693692cc853f17442e682bc848308fc14f9010815f462489b4027859e405477190051e2e0d741208113004e010c01e8eab1c76020402980ae860b0b3c7b54303846a08ac76f80911fd10a7e1aa823f2016064476f822f26a20c0c3c8879e853b0b943a492b8853707cc7c74283867e0cac54142618a2e4432118c2cf0656073e11f9004812f025c46b8de883972d741bc8ae2837706ec6f541bd9a9e37d42548de4837737d43508dc6834f1b446f741718366128c250861b0ba216ba04bc423118901b629e92f280770d140424003807634140018d750a7e14f427084d300da0f7c6a1829f0e4649646cb8d1d053205cc1918d9502ae04f44c68995064e265a036c03b1b5a025c0018d75009236b468284dd09be134c84e8af31b3e36542e58da30d5e100435081f500d9025e6ca803b1a86138426981570076341409e80031aea06bc24f909d1b3e12a44e181e903ea36146d185cb0bce025a01dc0031aea00ec1ef8dad255e0a742e88d970da2369201dcd431b2a000c6ba803f093e137c26992af25ae42742ea8da31b3e36b435784a90d422e4c0f5803b1b09038e2dc81e70bba17ea04bc64b0c8e342a02dc64f0af900ee25084a50362016c012853f0a76033c0628096806f22e445440338a5e134c90a40039b2a000c6d480330c8a09846cb4003806e18cc0018d850a7a137c26986e100764ab42f38da30d6207c43518b9a807700cc6cb83970c6614f426f86e11a0a07bc5bf40378066365c0018d85072e00dc01d85e7255a34140f78b590c6a2dda01dc4df09a6368c35886a31a5e305a01bc6330a7613743b084688067355c06880371a3a00cc01d8d0503de038c6d193930eb61c6c47d8da31a0a23cc24f84a526fa20841f2813b1b3e012c08a40e3807634140f78d1d00660d4401b80031b0a127c2f38a671a6e014c04080e3104204ec09e8d4324be0772071c1a70e2e1c643ab81bd0a3216246d686ff052a0a846c980e31a8500ee0018d8500b600ec0f88df71b4500ee0018d85027234740d8853b093e14bc6ab83f71a8600ec6d185e707f2192c6858d9f089236942e3842702e22e2201dc0031b0a04e46d48033006e16e401d4171895236b2036c3e5170d00ee9c985db11d100de1328281050609a46a18dad1b2600dc6d181f100823474252878f0462367c01d8d048083010c9c0403b91a2369401b8da307ca08840b840378b8e4d92001c1cb039e000c132827b04d223dc2a68d970616364a001c1e3093e00dc3ad871b0006170c2de85c10b72367c6d28dad1b461c441fc8d1d1a0a00cc02a807100da0f5c09e83051a85000e3b080031a3a00ec0668d56807700dc0208d9f007634dc02b80031a3a) (ReplayFast.packedGroup 6 0xa4408b418784663c9c56b80f51461053e35f834b06721b7482781970db61bec37c8061004e1aec2998573053a15741d5814f032a0fac678414f82be37746ec86b50a7a03bc0a7814b02f2408429b873d05c6425c3c887e9030e18545b78451061208bc0e88fe507ef01942f681dc87571bec35d86bf0a660fdc0ca83ab164a067c65143f799e2067c59f43ab8df60ce435d86bf25a6408411882e30755065e37d86f900c20ce435f834b094e198c33c8197053a408416782e316de4e941d5caeb060b0e0c0cf8c88853b068c56d4197894e045c79380ff244d02be3eb8745060d018637c86bf0696009c03080af032e1aec2a2919b04ba2ab41188aa0832f1afc35d85452336097419c86bd0d6a14cc37d86f9032e46dc36e912b184e328c644924b059e056c80883030b21065e82e8f6a815f1be435f834b004e0184057819706721bec5a18589136a1de408b8580832f0ce437d855d0d761ad429986f902be17f47ba86dd1efe065c9d2829d146a33c40ca80ef184e05e439e90970f2210fc532429d8b121de451841978d7e328c2c48a08815f018435f83ab00c214cc37d86f90bb6293c982911b169e1de42c18ad3158a2b2c4ba8ad680c3009c35f834b00c202bc19c85332112065c7ba86dd0df6293486a8a9f0e1229ec14e899e832f1afc22e40af8a66422435f834b060a1afc013833906961bfc0cb40618d7e0d2c057818100c20fda057c6bf06960ce401386fb0a66422435d8f750dba17e403093a50bfa4354057870910b6217c51789b90a122b82384c57326a6359438940af9eea1b742999089015d17e637d853321121a2435d86bf12722c8c49d85fd1372133c50343f78a664224182c54523360ce435f86fb060a319214dc29b1fbd018601386bf069601842fc81978d7e1aec2a2919b04ba14cc84483391eea3d9436e823f0df602be49289fb124e1c4a030c55d004e0ce435f834b00c20b9405740618a66422419c8f750dba1bec4d988b111661c4a013c6bf06961514299802700c2065c8cd83f721121c2438583570df62c0a384c53321121afc1ac85f90df6281a2fcc3390dfd117637d8aaa87ef1514013819723360fdc35f86d906b20eaa1fbc06107ee065c35f85f906b21be422e82e5052613f43bc8ca28bf31afc2a28027032e466c0308339069617e437fc2e51ed517e637c89b488bb0d6437c8a0887ef151401381972336018419c86bf069614cc08b83f708ba19e48448efd0df603fc07d899e87ef0fdc2c089b106b228122c0c0f51df9117619c86631e4e03fc07d899506b2262a173c5050c2d0ac696681350a8a066c34a8693022d065e030802706a60ce435f8533032e129c33182b108ba0b9c1bb445d8d7e0ce4013869500c2065c253866305620d4c2998659002a03ac2c081a50a1e14dc966857d223611742f4c5e907a9160632c8353018e419a158c117069619e42c0419780c217e432c8353004e065c0da86bf0d764b4c01180eb0dfe419c34a82b08dff1a541a986bb0d7a1afc0d283f7046633fc84585d30b5e17a496645f9832e018401383530d7e14cc17381a507ee14148ba43f795520d6452542e78a8a04d41fb819a832f018435f834b0d76065c0c0836306b2069417386bf0bf203d44ed45f986721afc29986f90bf21bfc50445f98a1e0ea606d857c832f1aec35f83a90bf2065c173d2d305cd065e03083390d7e0d2c0cb86ff85ca3c5a173c061034a009c34a835306721afc35d86bd0a66045c997850505ce1d645c242e7822e0d2c1638131022648fc01e865d056e0b8c17382e5138d17e61a98545004e155609a84bd818e066a1fbc69507ed0ea603080f5032e0d4c2a28027026a066c34a86bf0d760ac61d492ce832f1afc4d68357134d0186013869506a60ce435f834b0d7614cc0308197056212f42aa81950cf23c9c2fc86ff0df22cfa37fc19f0df61be467845f98df603fc2fc86d98df2293a2fcc19f0bb71be456d45819e4e408417182e7172603fc52f45558d7e1aec1a980270d2a065c096931d06961af429e85730a2e359496790b302ae17b42d785550cda2e922aac5550d5d12f635f86bb06a61a540cb812d0cba12f428b86af02ae15569c382bc897b198c33086bf0d760d4c34a81970a66065457d819f0df633c2158c6bf0d760d4c0138695032e14cc1ac84bd032a0ac43309346897b1afc35d8695032e04b429e85730a2e4b3c0ab85ed25590ac61ac86bf0d760d4c0138695032e0ce41a58533032a19e479382b101fe0eae37c8aac85631afc37c8ca0832f04b40c6d2d3058d018601383530d7e01840cb818d06c61be4604418d86a6009c0cb80610319065e35d86bf21724b4c859418d8a8a466c35f818c80c31514013919b06721afc1a586bb0a660d6403092d32172065433c8afb1f010656285861680c3009c096869506a60b1a013c35306721afc1a586bb0a8a09742ed8027056201840ca83ab236e065a1d5d2fb1ed5065603086bf06960ce435d825d06a6009c15881950df61be464442b79c76408471c8677254a171c2e690171f4a406c80e83e503e615541d541978df22c6a0cac0610d7e0d2c19c86bb04ba0d4c01382b10bb61be40d08b1a80c31afc1a583390d7609741a9802705620d5c0308197032a29c419c853302c22ffc33189c1104e446c4fb419780c2145c34486bb0d62)) (q (ReplayFast.packedGroup 6 0x1a2409d86bb0a8214cc1a48ab1031a1ac435585090cba045c55b867d237a0a7c2e9846b08e61104559418d802209dc43e887b03190ac643e887b0a66422428783490afa2ac452c80d705d21dda0e7c2d3039d0a76238907c84f30044542427780222a1413b813b00221aec35f853306962ae455d8aa50a060bb4197829d05ce03bc96982b104f2290c0b184b106de29d2158c1cf152d0a7609d8117011e0a1607d8ab684f30e0c35d853305620b9a13bc0110dee2aea120c5c90b8e294a119c5450a66142484886b10bc2187a0c7c6471b39023e33c808e81230bb4920408f8696272c793406189d21b9a008c01100c2023c37d818717ed0186047853327161be437d86bf002201840c7808f05060d2c35a853d0ae630e45478c3318b6058428b92d116c207347ec86dd070a3f8c0e68fd923063d1c3cf81910f2210fc76c408f8d7e004435d8091048208cc37d86f9151e27b4487890d18b626e416c81230d12092c04742418022018404886fb186508ce37d8c3881231be4048418f86ae0d74616409180c21afc008828306961ad4048809b186a41745488c3b06ba40540b084a0829714cc21a40918122026e287853322e902460088bf880c31afc008828306961514030809b070604d40cd86f917f21afc61d86bd06ae02447f881fb1771026e0308011013603ae37c8a908137052c07580610d7e004414186f91626026c3a58b4b13de1bec62d81878346162204dc55d0d7614cc39f90b701de026c4f7937718ae185c282814f8df6316a04dc55d0e7e42dc07786b502c21e4c48889130d7614cc0ca8c57093a1bec62d8bf90a22442c982911b171a313c629809b1895052e03086bf0022052a075c6bf002203aa0a5c6f91875018603086bf0022053c075c14b01d5053e03083530d7e004434a8135263a053c4558b84829f1bec61c835717ed052e1b18357161503ae57c835917e5018634a86bb0ae60184075939b02964d4c6b291b50c3a45c20a5c5450aaa1702075c0610a661b741c1870906ed018635f801105061a5435d85450a66466c84480610dba1c2437d89ed121e24345888a8f26ee26e4047c60318a9018635f834b1ee9009e2f6838e80231afc1a5802700c2053c0a586890d761af429e8573002206d412e8659004603ac0478383034a15340c7850f0bc616ba047c339202a2e1417182e50df62712008c6bf0696009c030814f02961a240478011031e0e0c35940118022023c35f834b004e01840a7814b0d121aec35e853d0a6615cc0c38117265e14242d786b10bc604d41d481a4830f1a2435d86bd0a66061c1378f110cfa0b8c17285090d6220fc0c6c6bb1371061e0d785af0b7a1aac8a785e70591004635f834b004e01840a7814b0d7614cc2cd802300220e74089818c811f1afc1a5802700c2053c0a586bb0a66061c047859b00220e740c6d36f038e09ba047c6bf0696009c030814f0296061c37d86890d7608cc04781af04de06342664233846208cc35585d51e220b3c17289fa8467172c0c642318d12143c8f885c70d61063e34481a50a9a171c8f8408f8d7e0d2c0138061029e052c0c386890d7614cc047818f034a153428791f1031a239c33e418f8d761af42d786890a7a15cc9cd818f22da142433e921a830f1a2435d86bd0a7a14cc2b98117265e142407290910cda16bc35885e30e4e063c25f414b8d120ce435d86bf0a8a150429e85330ae6145c0c386dd0e120974119814b22e2133c6f987cb0bc6171c86380170df6182c1ea81ab124a08c449c42338d7e1aec36e870904ba1a242998d35099e171c9b7839d03fe063678882cf05c622fc4dc4187830e3c740c69039050a40520c6c6bb0d7a1afc29e85730319065e2ea90c6831b145c80a828104d63ebc80581af0baa097432b8d65025a17b42d741878d761afc969900b202a09b4134903907be3eba0a7c02706721afc1a586bb029e061c969900b202a09b41349039254a3eba0c3c6bf00c21be437d8187053a053c013833906961aec29981951e3a03fc0d18cf0830f053c37d86f9004e0ce435f834b0d7614cc0c38f1d031a065c81c82e70cf1063656d80f51469061e35f814f06960ce401386f9046601840c381350d2a1aec0c64233a0ba40520cbc6bb0d7a14cc32e86630d9640dc0cb82331b4e141498a932f073a0746877923c832f045c43a82fb1461061e0c386792072198c43a827915f5053e37d86f900c2009c19c86bf032e053c36581d1048209dc0c38ad7167e09e62fe8a3084ef197436d86bf06961aec1c1818f04ba417413b9005203a174413c8f17022e01245d98da721160fcc21b4241834a328c56d8a35070603d492580ae83a31b7437d86f900c20ce435f834b0d7607441c1819f060a09746518241184d074635f80610df21bec14e814f0d9619740cb86db004e0ce41a586bb0a7a14cc2b981d11306328c5a1898119e243542858195191203bc969814b059202bc13b85ed1b9a174486341d1834601820a7c1970df61be403083390d7e0d2c35d86bd0a66053c33c81d10a160654969814d02960adc16782e307561b6c29e85330ae64c1488d88e505922d9a1d5c6fb172d074635d86790d7e0d2c0c3838304ba417480281a12495061e14881a4829f065c37c806106721afc1a5814f030e07441c181a505222cfa0e8d05d2041061e0c081a5030e) (ReplayFast.packedGroup 6 0x9c61dc83fe838f09c40e3828910320a1a0e3c1c704e309c41398f65060609ec13f8f3107be3da2139c26904da099c1358f811e6a0f7c77e42719ed63d8c3bd827104e63bec1ef8f7286073d8c7b2827d1df10a1e1438f6b1e6a0a0477e428786063ccc1438efa860709ec13e8ef285134414181828904fe3cca181cf7304f63d020e3c1c727320d3c0068232838f01249698599038d0c0634480110dc5072e41c81cb16ad0bf62ff867485f7297437d8a5885cf1afc34742b7a60e0e620b6c20b0c4a08240b68546856b29541788aa08113022471f429b8a261a248d54279866e03fc8b38277a0f648a2119c29907b108c611889bf2126271a118c23116c60b845be423185b2424c5b341d18c8e192420141cf839e0d941b38b00839f30741b18b36832b084c10b8d78832332a466986f519a9063628483c282ff30545ad8c07180230844ef8a7b05ae16ca0adc50909dd053617e8f7c823f39443658e4c81cb1aec35e81d081c31cf426290da81370b4411f8022811f00248bd402786de1012011c369039a17da008c0e10136023c0118689031a0c140b080110d761af4299802726aa0394639891d02b631c417d85af0a2e1e6a013c09b011e008c28b86890d7e0d2c0c68305066a004435d86bd0a7a15cc157823f04ba047c44c8129029a1b7480880271f960c0c47c8712829b04a435f86bb055e097411f85452736402c0cd817f1f960ad4802411f860a026c011808f0022435435d8689113e228408f40e58ae63594072414b853638a204dc011011e026c011411f9372133a072c2330e261b74859409b8d76242448585188047023c04d8011023e008c61789e50d7e0d2c0c68305066a039408b8c4301ee052a072c02300222424485808f0d121aec35e85330299008e047818d060a058400886bb0d7a008c072884d109228540ad8195142606442d74195804600440728a15011e1a240c6830502c214cc0ad82fb1425056e279919e81cb008c08f808f0d121afc1a5818d060a0cd40b080110a6603d440880e50e821f648c682fb022e31c40a5c2771df903960c6830502c220443a087d9231a004419a86bf0696047c01180f502961aec35e8533011e03942d7815b032314243cd415b822e31c477e90f111c60692072c95101ca13f48cf894c829706d40d9891b265e3c3c77e8f13060206941c18f1c8047023c35f834b031a0c1419a816100221aec35e814b01ea20443a087d9231a008c0ad883d032216bc0d7932f1e263c5c1348f0a8323143c3cd415b8462023a011c1b5047a1964057802305cd052e04785330a1e15f435f834b031a0c1419a816100221ad4148855d022e284c24e80ff1382459c6a58a0d0e7a41d423e87e9141e1024508411f811e06341828011023e056c86a8191029626ba0c8c16101ea0b4c40887410f0606448f8415b860a047c11f86bf0d760abc12e834b031a0cd40088f65034a056c0e78a1483231974867415b847e0cd46d78db302c215742a086b50efe27741b4815b20161e5c36e81910fd640449708edf08a2284208fc6bb011e1a240c68305066a05842ae80110d7a14cc4f2890b1212048c0708c45023e310c0a6c50904f21e6c2d7411f89fa242448580f714361d0439f87350fb21fec0a0917723f60f8c1a48c3c81c3026c047409181fe03d4509408f831a0044047814d01220ddc07a8a150dee285a048c011031a0c1404782b701c2141c26b814d0a820ddc0488ccd142e32c44768471266e330a070c14d00220634182808f056e0cd40b0855d0d761514299861701de05e439e8741212e1cd41bb8091199a285c3098c75182e4ae45998277233502460c6855d060a0cd40b081790e821cd400885450dee285404888eb01c2047c5988c7323360e0c25e414d80220634182808f056e1aec35f8533032a142c969814c856f272c1bb829f24b613cc27b8ccc853f331c0c3c6f719910536008808f031a0c1435f834b029a254c29986bb06ee1ad41ce83a923c214cc35d853d12ca1a5435f876f030d05362ae833502c214cc35d819501de05e41bb874710661cf425386b50d7e1af41ce86610dee1b4c4a783a90cee4a942598241056e0a7c0a6900c856f058435a8d5d1ac23ddc3f4841d101e124c32a414d832a129c0a6829f056e09a47da43a99ac604b434a86bb0d7e14f4299857314a6061c2f688550bae431a1cec25d073a0cd44e5867920260ea437b8c45047e31ca1d4cc47047e31d21cec33502c215740ca80ef02f21cf43c88377073a056c1b48274873b31cc1c7c6f718e90dde62386f71889061e0968376811f1afc0c68305066a05840088533030e0e3c8ba84f10a0a467c509811701ea023a1c7cc4713ca44b41488c4286ef065496982c8860b004435f8533060a326437b8c972716004435f818d186e0c1464c86f7192e14cc50088eb169a2c7a182c0110d7e24bc35d892d13721a240c68c3706860d2c1a484cf0d621aac6478a010a12143c32e867d01ea325408b8c970ba63c8c78f83e123790bee284827885db198c3da42e786a62e1213cc2410cda1aa20c6c01104f22aec0c689970a661bdc9c58ab885631bdc55c429f829a1a8c15b4279802206344cb887d10f61aec28c42338d121aec35f857304ba2e94119871284ef15140d283830aa90636008827704f21afc1a58aa5065e0ac455c887d10f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x166c320801881fb0a6c07e86fb13be27ec50389c506ba05848c1879f0f221f8c4e940fd8df648b4253817f01fa2d94632918718f503f607b81230e36092c5b640878e26169c3aa865d0cde19a42538087069a0ee2043c7130d12437c91685c3236643c473189b906a6471426b873b0d6a150486385d90be2076495e805108d21bec0d6922d0aae129c24e817f138a27ec5038a1d10ba28a43599183048a090c0b0856901fa1e7c3d087910fd217fc1848087081612ac1d385928b8703dc413867502c21f7c34b922b0b851d5634490df0e26129c35582ab0e4f181491681430e4e42f41a9823d0e771bec253817f0eb21cec3aa82d713891d664fd8c6501ee02ba3aac73b140e27140b086b900451cee07b80af0e362db2155c1b5001e00840d7811505551c6e915915523051c4e9a1864100321a248be863d0c721c44355870921fd1c4632393428e131bec45840e182be459c070882e8dff1a24373870907091b7686391c48db7004473046bd85ae0b3c5b0465582c20d5432a4337866e13da0c9c53503251ace85b917323051a8e0af855702f24c6c860468f81b2111233bc2d7039a36fc9688fce8cc31e8c8a946598a1e1a2409a838313d64c745c24655a2ce45cc9a845f987ce10fa22ac127053f0ea43a54285866e0a120c3c29f030e17e45188c23167e17dc1b190970f3e115432a915f190e185c5f446558bf2328414f8a31030e2cfc61185f70e961e4c1b1815f0fc62fa222ac5f90caa0a7a0c3c29f08aa17e40c386ef0cae33d222ac29f0bf2328422a8187830e33c222ac6ef19ea05842ae86b9260a33ac2b4849b034246645a69009169e136c29a8cd70472064c1e4840908da02a422a8d670fdd17e637c829f9992304c14f8b2f0bf22164509815f22be31c434182e122ca2de22fccc13192a284c59792b90e961e4c1b7815f0fc6017214fc29f10f217e432bc1a10a5517e664a816110f2157464a86b9260a32fc2b48cc91426140c24d81a1169a40245a790e7195a08e463883c9081211b409186830bf119563778cf48c271bbc679422d8c263212112c22d044917e61708dc325b116ce0b0932a81cb03943474579a6d647121b4c57526a6359478d409b81360da42bc934e813716cc1b483350c26058437d934f030e37844a58c1316f22d4435c809b0bf118fe29985410885187684e82ad0ba643ca2bcc1870ae64d4c6b291b50c8e1c4a1b4c3690b66061c2bc8577269e18746f083350c3f0be41a6861f077206941c191b28c3f0be41a680850ff22eba30ec5c105f215dc08b80110bf2398419680f5034a18561a58efc86d316cc11c81870c264d3c2e0877f0bf215e46f08369010915e637d8c1286d34ccc24984fd0aa20da430a87970f261e4440087510f4220ac2bc91b90c2e252c59786b90c3a0a6c6568471197e02ec3d6461d8cba19bc33486d3137243c48d8461785b24d2230ac36902c21f8a309c6fb18e116ce2d986fb156d180e00891c48b6716cc2f145e78b96175435745b38b66061c2f3934f0df6252c4a68b508bcf179c8af934e8bcf0d4428b934f0996179c2fcc6fb1885179e1a186fb18e2304c5bc82d1039a3f322edc469003116ce2d985db15522adc37a915f15b1176e2f185db0b66457c2fc86f50bcd17e666486f11995176e2ed913b269d176e2fc85db0b6617e427e860322be332c5a08c5905ca0a4a301c6d5269d17e62d98a0522be1bb451945f782420d8c8f245ed814645e22d9c5770b6606949a785e32276061a2d9c5b3269e14ac2f145e799961bf467a45b38b6617042f185db8bb6061e37d81868bc71bec64a45db9bc24d3c9a193010c8218f431c83530df62adc4a58b2f197e43fc1398471053632b22d9c5c109fa1bec55b8c71165e16cc62145c18df6284a2d9c15f244108e611c8cb68b3746cc1804239847216ca295c52b20bd08e62cd8b390472067c8d78cb70dde1be467093a319bd08e65118cb70b362ce44b489670dde1be46708cdf04721bbc670859b16721be466f913b193a307c1ab850f15920ca44b4896718fe0b641cc85db0b81166e2cd8cb68bb708fc1aa88d30f3d16f60ce84868b371bbc67085bd1446166c56445c19cc631322dec6f90e1a337a2d9c6fb19b9166e2cd8363183d166e2fe8c4d12d2259c37c8cdf0b33143c7314591833e439c88f45898b1216447da82231d31164610f82211d7516267628fc5043a411a2c0c095062915562aa8877067e24b22aac32b066a21ea27bc28309ed153637d89ec87a318fc1e8451985ca3c42282c1b5035e09ba142c33f132102460488285132d13de61b8335150913263778adc807b010c01e80dc898b4a2c37786fb1731128616b82e3094112fe50c86ed142912ce9a78cc689630b5c250c2ef13c511762128850878b11741e244878176121c23288050a864d8a23ed32716f9117637e86f3173111461f2843e8883002400980a6887f01542ee923480df00bc03743d987420f6221bc39f0742118400c425584aa1cea21ac39f07420064243841d88c2138c31284628807293c53e924315a50fce2a988b687b30e7c1bb80188773003c010811510150ea62b492e8873b11cc2644377890e118a1a7c0bb25890d2610393830127024c0c943058d1a453c16541039b9241e408143039f123e0c1f08f8685133dac70981f51ef509ce09084fd0991) (ReplayFast.packedGroup 6 0x145c2ba801f191632941aa8387185219dc5cc466186a23d1a32cc6ef0df6339230fc0ff0c3e3f1a32acc8b17320734614461f833a145c06291be81ff0eb407f427784ee05d230ec9730721185619491891ab1133e04c867281ff007c07f86ef051e153437d833f191632943468161104e197471a84ce851f1bbc2a6876b0df6329207fc01f0c2a187437780ff0aae0cfc2a684f90b261bec3468c5d0cc60b94147823d0f6d187630a801f0dde153409182d90df6207462e461586fa007c2c9801f0dde153407b84f90bd30cfc37d8c290e362e622c9c6ef0df6322a2a6c6fb146d14de16c82d7139114166528c5d0a0a322a296c8cd1e35149e1fb82c88a0b0ca432a442ba6ee0e4c215427993e2289c13c8a208857057c2ab81790e821cd427c8829072a458a095c9b716760e9c59b4075825601d40ac43ed878e0fb21fbc3f709dd03fe07f842a899f329451b8cd9230a2e6225ed0bf2451102e342856b23d2049484a43a782460b6446c433b849e1a34096814f85923804043c52d2559007e1d3801f010e0cec20588b5029e457c9d285928817007c36d4107810a07ec205401f803e12f40968695020e14442b981a322524e2c43681590a5e14cc03a84ef0bd21b82055cc2719da07ec0554107803e12f48a48087067e133c2828e9b0b2622d425e8161003e04b434a92852292021c2ab849d0df61ae46718527106a14dc2a085450e7a4cdc970810702f2135c05a80ef251d14162678087097a09d400f91490b2615340af8557093a1bec282873d212e14dc2e1c12719d9141625e80870a9a057c00f9149067e155c0bc850501de170c23d87ad0186470a2e1c6fb04ea164c1ac8ced024e1d2c2dec79308ad164e37d8ca28a9b021c45a4537a12e478c39493568a4f309c22a8cec8a0b155c253817b02f20264077815100f20d3430e86730c5e2bcc97244cf803e12f40ce93b4897b007c1f5833a874f0fac00f433b810a1bec19d8087074e32245a184b1a0c2425c3cf8469184d102e1a48f54874f021c20583a70df609d46448ca317da058419f87e30f261e84234d183172d0e9e1d38c6706ba3022205d19d003f021c00f8505136a133c504840b13c20d5c0b093051456049c3a587930fc6275200fc01f010e457c282833f08d21cf484b8791097a2c9458284b10d720cc457b45058816114c00f44cfa2be007a25ed3b30bee3022258cb0506ae2c92234c0f70aae463c0bc815f1649114e0d093b48497129c33192b4803f021c12589fd003e26d419f9061212e1e7c4f09183138d007e043840b0cae282435c9305145606845a6900923322d3c2998a1f09b22894370846d0c66007a125c087049611a42298b1a88d303dc27c80870f0a0b649158b050e6a0d743d1833f0731114e9a293768497021c229833f0496319c6018161231e0e9c39e879108af1f8c042424b81ee13e409182d92456092c39a86611811114e32b840b810e115c22980870816457c37d84688817021c37d840a88a7021c250845308ad128634a8383026a1b8c2a284bd2335114e18480870df6114a234cca327662d0a205c40b1911115e37d8a3488a7328c3b58c8888171e145a143d58aae445c861872487732ed410543a786ae0d5460143098a56031c0c742ab870241da0c7d17d070213b48934087810e063c34484cf0c8e471429982858c9e43a20c7c18f010d024e8399279012506ae37d8ae8831f06ac008818f238906ae34484cf0356060414286470dfd0a163448711099d09162b993531aca2d420d5c0fd0b4e1c245a840fd8a2e1e6c34490df11322d4400b80fd07aa19042de40fd82521a2426785170a6e191c8e24087810e03f400891c50a1e191c57040fd8a1e1a2407e91750a661b8c1a981ab01ce209207ec0fd035706ac00c89730a1e0e448f88ae11cc619742f9885710a6206c42740fd848a196407e4245848a06ac00c850f23e2398c32e85550cea209c3ef81610f4e230c47a9183122d0916344917d01fb06ac00c89730a1e0e4473188a3112e13444534087810e03f4122915f094e045c1808353030206949bb828500224714320868921be48b415580ff0c290aae4f689d913d2279c129c0ad08e2115a122c4a7022e0c041a98181034a4ddc00891c50c821a2486f922d048a03fc69e8efb094226f2122c9ed13b2278c4f4895f13cd03f6043830101fa457c1c181a5066e0e9c253811701ee185207ec087048a44ec19b80fd066e0d2c12986fb13da0b3c4fd4253894e045c78b80ff0a9903f607b913b0d12437c9168011238a1904319855701fa197425790c10faa1f7c293816104b61a5c9158c6318ca114c63040fd8d12437c355913b002247143208019094e045c1a5872701fa141425888bc848b129c08b81a5048a26ac4d480ff059e3bea122c0f71df60b9416c8b08810f021c19f84a7048a169c129865d0f6a1bec2d384a722be277c30f8a06848b091432e8309067e1ed42d38181070a0aac8d943098cba129c9a186390c7a169c87f83b9064a1ed4155c6fb10b509160c08689094e0aac98685a70d760912155c4a723de169c122c2ab2435021e2538713010e09142d382530cba0cfc184425385561aac30086051372431c129430986120e9e37d89b28613209c0b0870a848b1c4c1c287090487169c8d9408782fe0cfc043417f8d1204d41c1931d11c6)) (q (ReplayFast.packedGroup 6 0x5fa093c6fb0222049a0e3c46d221105fe62e85fd146d054e084909b0212013c0a940e180fa182c8e180e0809f19c402741538df6008c0d2810913a20444284849f024e4b9c1c692d11e921bbc32a41278dde2d12088c5a7213e0444093935304c243948da4127a2be0c0430186410df60d2c19b81a506a6049c0af81c713da2d845fb8c5105de1e92093c9b316222c8c07a82e50aba1852088d09f02221bec0af860306020d4c320833f0a0a049c0a98c010f4a320a0a9c15f06020d4c9d041278a0a30cc5fb820118a1044684f830106a6180c2d3833f0df6142458c8ae911622c0c2829183039a1e7c3c382bb047a07248ac404fa29e013a084c023003e042437d833f167a31540af86ef19e6180c180864106a630846748127212e1e7c5c882e307310426011801f0df6042459e897b193e25e40888a2f16a2184a088c6b918421ffc04241098212457c07641098df608b419f8b3d12f625e4377835f20c233cc84b8b510f3e2e3c51740ed8dde03b2057c64f0d55024e08882410d55013e3388439021e125c70092670d55008e37783ad0046013c00f80ed0df6024c2ae8987130a339405780ff825203f60ce8b52815f32942a680af18ba0b9407a89a50c2902be65286b92136164c1aa80ff1851024e37d81690a12127c2ba8987130a0cfc14280930252067485a84110caa4b440574093812631742a680f505ca0cfc2c98c2906ba2e6432a85e92306455c26140938a120df42c986710126153437d80fc820f11cc83e40fd824614dc1be8b99067e30a432a835d23061e7c3d187870e6a130c15f81470d0201ac354860b19b103b69a78cf2815f2bc40a98f47004a0c2c08480ec8047013c011909f0df61a248be817f06020d4c19b834b0b4e02bc0ce85051ed502be28491690cda02ba011c01f02fe1a248be855d047208b407e86fb067e315464f8c21047e0b3c35c816100462e4207ec01f02fe1a248be822d067e03f408385c10bc605841aa82d9056e096604e8084820f1a248be817f003e08b464f8c210d720d5407fc2590109024e094819d021e43b2027c01f0832122404980ff0df6013c244833b06960cfc6528c5d051e1534094819d020e30a2147cca50aba058419f849305ca03d48ca8069051e0cc219dc33f252e19c421c909b01de12d42a6859305b21bec198cca5173233640b0855d11dd013e37d84890a120cc424f8575067e0a14027819d25a219543304285a1ae031c89c404f98ba153407a8985130e16ac28485930676199c142879b009d0cee25a828486630df494b86710872164c07784b50a9a1bec142ccd90a0217a2049c2850df6122489d817f213e0c041a98011238a0cdc1a585ab0b4e02bc094819d0386024c79a80850c8a4c92057c011238a14248b4866721e2243442d8939124a08fc07a80ae850b12240bf913b0832026c4bc8c9f184208b419f808502c20d543f187930f424d4430b89cd18aa14b4142428f8c164bfa027c6c10ac616ac25b8509093e39941d7828f265e16bc02790f8851f12341e64285813628ba07fc09b19e5007e07f83eb003d096619887450b6503362ab84bc803f1bbc14280cd003e2d1c12c8a38850b03fc80481a1169e0a1424d83eb0b0a13c437780cd003e155c6538a3911162d2466d428581fe06845a79009253a0fac37780cd003e28e44458cdb074e3232095c56923a903fe00f80cd2585038603e849917510336377812b01fe007c066870d01c10336095870d003e03fc095828f0df62744142833f0722359409693530d1a145c2ab84a7194a09848da90df24ea19742f98cd90d4603bc85c815700d203341fc82cb19ca22dc1d287d50fbe0fc4892874708364892165c62d0ce50a3e00f80ff051d0a1628b84a7077a1a340968285059615bc8da8261174a1814164936507ed0b2e14280e185961bec19f8c5d0cc631746bb80e0850b0ef4096868d0a2e274412782c9067646d41fb852f05090cee1de812d0d1a093c16489d10596145c1fb853b09ba155c37d833f025a1e641a9815f18520ddc131874b0e7e458419d4377815202b41bb8cee877b1c341de442ba20249d21dec2cb067e0e4637d92e719162e6483082d70e910b2e386828f8df62d12095c6ef025509e68ef929f077904ae13c812b01fe007c12c886310ca282c9d289f113a20a3c346854d0a1e25cc1c8917524ea289c35886ad144214bc29985f30cba206c5168483082618ec27587af07ee0b2a147c25914161ae41ac815f0ada155c24e838913fe0a3c830897309361d2c513873f0fce489420d8537204909e600f80ff025609e4377868d164e26dc0b08329104e197471a8b37230a2bb213cc12b01fe007c3778b27136e1dac58e412b803e03fc377812b0df6182212cc0f7085504ae095868d094e15bc2878973072245d435886ad0a5e0cfc2f986050cba0964268815f0f6a218c4328a2704f2288440d9275145a120c30fc41309d6149a268c9b715da2cec2688b368c13155c5cc8b45146e0bbc0af833f01ee13e4491412b8df604ac30489730722187c1af853720c20cfc3a4412b968a2c744b983910255187e4ff8b691902134463e4609a5ce2d149bb8a368a0b1af45b282e318650da61108e7e81ff0eb407f801f0c3e0da437d83370dde31746528161138214143048cd886d31bbc334836901fd19a637d80ff0c3e) (ReplayFast.packedGroup 6 0x3922304cf471c26079479a425d9d5209722e1c5c30eda3f322e1c5c303ca3c247d245c39c3e078c71d44698c1211a20cbc1af032d11f62e1847d2036078c7da45f99f6607947ee4451a08e3fdc10d8eba839319dc81e83e71c8d0416082903b207a3adc7ed8e470bc617e2082c3ff03921314320866d208604147ee8eb90b6e00a4228466d8cee2e0a0e4c3ff039219b4345cca90df6334a342c0d5277519b633b866d208519de1f083e31c9519b608281ed1fb919a674981e71d7517e601485f88c27184c82344bd81a212f20d5c1ab15cd199e70f8e4d042a38c2135c2811f4209ac785428184d20a04789447d88fa170a291c523208919863308fb51c3e07d47d246618cc207bc0f88e4a8cc3406c0f98e3a8cb341247fb822f1dd511f60f581e71f490f161e2847c8b67076c0ec859500122bca0e4c5e3087207247f044b384520b8e06382e2845708ac82285b31d7903b607684b28bd340fc75b821b1fe510e62f1843903da411c2138eba876713641d941978d12471435589cf0be2065a0a5c5e9029516ae2d581e7209208d477546559dda39b41108ed48c6f3adc1108fb08c4f088475a462383b2076c0098d3a8ae315c42d58221209608d477646178dc24d849b54615a0ee4dac3724579a68615e22c0c5811fc1184e7da82151fed17a62f481e703da387a304d33b0dde3362301ce311c9e08bc70245f7a56e4ac22f4cfb51c9607947ef415b893e056a2f1d03d1c8e07b47ed42e385c63d1a2edc06d0ae64b3437384d925a1170e7ef8f8f03e23f32261c4c3074a03b22e0c03704ea1fe411a8dbd1fc116ce211903e8b573ee411a8ed48b033a741108f8e8ae33afc11a8e6c8a6f4114296cfb304423ae2115d2f5084a108475b422984523f8c7e4822f1db108a6296822904563bba296cffb046a3b72291cff5042a3eca282c6f90a071bbc56f44ff8026002c03f41c9884e3a7204ac5d503921aa426992550ce6159404a420d8cce424204ac0950b020832277ca750df629ea268c369026d12c653a86f914f90ac615886f9096113366398c45103e331a264c12126e9130e23483a5096512f61aa8084896f004c10544b58bc2172c30644598cb21162258c6fb15b5125e37c8ab287570eac5bd83ab0dee2df2246c427141d12262f890848327067c0c94469a67632ba20ac4150df6132222cccbd0dda32e2158c2b11575115e8e083f5176510e66fe8e4d084e391a217cabb0dd62af220dc6ab238a1a2435d84cc882b2ae43768abc87571be41d544119bb6373c2548d4887e306cc3608622879b18841dc40a18106086c05043bda4624a021d7c5d1255d0e9e594930b19650e866398c15039a2dea1cfc5ff07e50e669738ccf06f231ca1abc39906ae0d94557439994e60d6c53f41938252064a1c8cacd158e11b456a437f948e29141d28a4a86ef2b341d28ac6841b382c10643699576197c55b435fa57e2caa1aecc950cbe32621aac0011ef9084e7558fa504263faa1a7cf7d06d23cd219fceab1f4a088480e433b813a3af219bcfb704d2403a198cc3f074a30f2194cfb91d7e084c7fd430b8c5610ba183d0ad21950b8e7bf822b1ea90afe27f85228577006405d83d8856f27dc1d289f884e301ec13842ab8bfe0e8c11e428f81ee03320d4c1a90ec9064e0c9911e8157045c95a402380461d3a051c0a301550a0e19c8282849b00bc31b423d8aae1c920cdc63d0c72190400c85ae82af1904155834f0a8220d206fc41901bd049e34587c2821f10dc5d340fd8a060dfa03cce65054212d2011c7c9038d007e37c801f004603f40c383eb00f103fe09a86950706398447185450d26066a07ec29100f31bec03c40ab8926428203cc07900460934147801f19e2328c07f80fd1686309c1ab8161006e1a5400886e3106a1ebc31980ab17d901e6011824d051e007c6788ca301fe03f40968c2706ae0584285849f1302260c4e8810f22661bbc0ab8cf700f2030c06b86950a4e08f412883070f2e1d4420a812681fb04b44c0898301f903fe14780231946309c1948c8901fe2d0c83090970f3e11a207fc24d003e008c6788981130603fa147c023051e457c01b428f8dde1bec126828f004633dc62d8c89233a0cfc5a1815f0509071e20481c6851f008c15b86fb049a008c1478cf71686452419f84b119110a3e011828f056f1b5401b428f8df60934011919d19ed093612680232585093637d8023049a2d0c51a833f184e17dc84b879f06c60e641778b96849b12840118a3519120b641848ca30652309c1ae83990f3e1e440b0845684830e7c1d085da824f2d0c2e18c268213407c7f5822f1dc5008e00f802302121c343778291024e0cfc0bf8a33184a2e541b185f705de1d220bfc50f12ed054e16c8200824f143c8ba8533052222bc45689b116820cfc34491c50dc618e431e835322d243fc08b8b0f05ca03d4093865d12e608e439f882d02ea109424d8f18824f2c3c172824c8223068c9754109804604240a9812704821bbc0bf86fb02220cfc096868d02be142424f8c5d1aee30a42ae8b9905c611641cc80ad0f4233bc39f857102f213bc07790b901aa470a120c127004604240a981110dde057c19f86fb04810a161af93a084834b9c64593a118b908b6313934d0a62236c85d41c98a1219b49a041278046049c084417f8222049c37d86ef1aee))) (q (q (ReplayFast.packedGroup 6 0x48420d446f8be6194222fc01f0a0911462488444886f31b416e8b74828313e407b8140883713e43d880f70f2910661628cc287b7250c00f888087672cbc00f8a4a870b2ca400f8a4486e717b4222437187460f1c1ed83fd19610dae16a905c86c304ec3fa82dd18e90ca61b9837115fd0bee573929916d5092e4d7837913e90906120836b18ed090622f82408157272c05540fb9522268407d824a8513286459a82758242057c2ab80f720de445a120c361162d08ee07b9253222d08ae34191a883eb1fd411841f186ce28f20efc187156d04e6233846509ae14c42bf40bd9a82305a037cac500d62682032d05b1f8208547ff4007800e0314037800714ce02f4032866107550196037800700ca03043268645017a299c0ef851a817b01bc0038a6700be01942e88af30b6649b4686800b0b3e17bc06380cb0c6219fc05e88e305121312031c06308b104260e483b2819316541154063898611a2003c065021245440678d5b0c961914003827503e2196430181f30755001e032864500de042406980cf0c96356c8a8869b03ea176c9a191c50a8a1864031917f09ae04e406486310832198400386590476180a031c1d9070a018c9d541f580ca191408480cf0c96356c8a885f7098a07d40f8410980de019417d864b0c9a0214194843703be09d41d58109035609020efc5db00da15cc8e286890a66150430c81df058204e486f841b213e18c48e5929b0549077e0ef81db2556076496885951752002428491cb0c6110de17d8329010a0194325806f006e17dc26281090c4605248da866121c213fa194c0650c9a01bc2d9909d086e4bb431f8328886f01940378809010a192c2fb810909890ca62e885b30c621864976422b8b3e18c20fac65903e6180a0f8c4371f71042632c810903ea07c4301822b065210de76a822f1f2d08ee11d90411dd208bc7f94195832a11cc2378caa832f065c44643c5942a0b8463943c1999a007c56d43b3a08639241f2903a80df01bc17dc64500c9065e00f894e82cb04bc0b2406f832e019403782410ba20bea120d2690482186c0d9911d26c21fda17dc06500de065c32585790d450b8e1d9888b0de61bd4671419780de01940cb81b78ba2186c1dc419780ca065c0379269098a17dc0a585ab01aa3d1a0cbc64b00c901be259806f00ca06dc325864d086e065a0dbc06f00ca0ebc0db864b213a19341ff8469098a178c33b8e2507ca410a114c2b1003e253c37b8952832b32bc2368cc083234474244415b8006065469141398b9a171204ad3c31cfd01be04a801f00de0bea04ac09500ca192c062814b05c62d6204ac229000e01be032864b08f9019604a81390676025409c880900ca3edc2d183470c4606ac77687f902b6411c32880d90932124c72683c103e601bc81f415b812a04e431187f90c4a168c032904b1ba63754954864f1bee393405c801300c6114410380dd227206940ad860b0d1a145c472415b812a04e403285a30b823bb2032c095027220242d18085068e188c3fc81ab0676019432880d30932124c0ad86550b120f040c88636867717ac9b89216835716542cb84b703b906461f28191084e3a4c0f9806f878a1a6c037415b9012034c06c81aa80cb04e404a85a30c461fe404288092552193c6fb801300ca018c1039139067611446838655108a14b406e824d034a18dc01b860b0d1a056c846826088a3034401b84c5082a182c836801f08d201ac25f433b812a04e49548085101213bc0d5422ba55e165495641398676025425e88c11006411c84e851f02721924726904507ce08aa19dc095097a230428f8139010a42744018451067617a41f2822b8c9208ac22283ff0d15147e04a84bd11820214401865101b60d5228dc661098913be0688e12887313b428f439d89f60e7221ac6e1269a447211dc3e50a3608ea1c7cff524c23ae219dcdfd043638c20d5ce1f044237f2087c535106d04160f4901c814f02444f24095814e041408781ab213a19cc3fc809506760eaa04acd190d7e10d484e857303661a242bc92dd260218841e6864101290cee158833b003e3f8474e8fdb084e21820d5c10f020a029c1c783ab05f6007c0428579249e138c320913b0caa4ce40d5438f821e04140d980a7086a1fe4042858106764b7423e433b84ea0734158801f071e0e82087c0a7098a043c84e8438821f131408280a7087213bc31285f7010a043c2238563067602142c084ef0ca215c41fc80c70c11043e2c0841508b2043c04e86470cd117e629a91d089df193c06c814a8677191c0a580d5069d043e328822b24ce17e48a3810f03ca3edc2128e92821f39342128dfc820b029c46081af213a19cc08284c5000e0eac17d810f003e19241158b74820b029c460909d0ce602142f481af0872169c30a92dd08a216dc19d810f0c921a14082410f821e032c114433b89de007c607862b06751856339808504ea0ac400f86150c9208ac43046158452031c9dd44398ce6021420a8459013a08ac74e864f01b210e21d9ccbd19721bc465d40a7897a49540d980c101a6034406783d90ca2482411380a70286182426240a78c4a35ac04583ab006e0ecc681861500da011c18a843b014d0ece94886b30766185a359c60907891a8e23e83aa8d27305400f8a7a896712cc13a466d9c62393410d8dfc88eb11d46dd45f98bf2) (ReplayFast.packedGroup 6 0x26ba0c1c13b0d3603ec00b801f064a0a440ef809d058903ee00b801f00b606641ed834d015632ec1f58a0f01f60a4411c40fb803e457c88a8c6c8157016c98280190b31005e00b805b064a0d2c8af8657260a126c1f58bb30156143c18090e922d20d4c2a4865d01f60a3c14f812503060b4c3488ab714f208045674183932e266c0c1898e853f0ecc40f898a851f2a1451f8a8b14de060e167820081f72a5c5208a811326204c54e40ab822e457c055905d01f62b5a055d15f0df21a6c54282d5012202aa09bc359175903361d285530979005e00b80cd07d604da066d0f700b5029615a82d705b6297a00bc0cd00b6066498280190346126c14882e9026e143c3448e63014a005c007887f11122214435883b00fe0e94236806b1cb104de09b829100b64c14066829f026e0604066805b064a457c2ac818305ca1be455a8997156e0da454b8121051d0ba602d88dd026e446c2a483d70522016c98280cd03060a7e14f86f9155a2b5c53e8ad30d72058c22a429f94ea2ad44cb8aa5156e4ae435c829e830704dc0c0805b064a457c0c182e5957612cc4d041838df229d455a8997156e0da454b872d024213e417083750e961d3486285ff0fe61cd43c580f909561a9488782df045616dc21f41378306016c87b81830ef2033402d8199260a46bc1728a4b149e2924522837f0aa6197c204846d1082206c09b87db0be618cc3e084290c52126c32842e580b614ac1a6428f8d06131a0c1c1a110ce21a402d859903421b6452140cd80b606644408883019a166456540cd8332125a05ec15f051d024e0af8306810f1ae40b087e880b70ba400f80bd03320c9402d8cbd010e18741f5801f075a2cd406682911995021e174801f00b602f419280931996021c1f5801f166a143c50c82890f6a1974356868d18ee0b745bf40938ce2060c049405b80b60d42066c0a7003e057c0668a0d05da30f202dc0bd0e1a016c17480bd010e0b92049c67101250b9600f850f03320c948ba82910a62126c30e82e5135e27d45078a0d14261adc0af91e909ea127425d874b081618cc1d483c708c22842172c01f05ca0ecc6568c71024247a4280874d16f21cd416e92de85cb007c07b82e506e2048c13b838511b20b745734371803e2c5c2778c6a85cb007c6368b2b04ef0de420240938a1e06642af809283072ecc6d383f50d55021e1d680bc80b702f4287868d0d5a0a54150805b025a465c04382c880b702f4174805b03321a3428786ad052a197435885f32136007c2b7917521c214bc2988277109221344d78a13141e283493a815f07e6206c3ea8a11212e18ec0c1852684ef426c287868d0332438405291750a5e0c9435682a109360a5432e801f0ade09dc11c894d0766252c656927505ca187c65f42e582be007c192842d00b909de2ae801f0cea1ed407b88270fb22cac1c2835f0a5220c413b8f29084a1b4a02dc0bd0d1a143c35682950d1a04d428786b10ade149c297805a859f0b944c882cf13250ba605e850f03320ba45668559157a0c9438683ad0522268c5288ad9024213e453082ef06e22a8c30e8ac700d6051c39a87a3230629fa1b8c4f90d1a43843568ac706ee1974035837109550ba605e86ef03322acc38683ad09360a444cb8a43156e048427c82e9152e18745588a5914ea0b740358205240e051a174c50f14b20fb454282e910390fb634684f910f621f487092750d5a1ac4558865d0be60e941f9806b10361f6c55a87bb07da104a1b8c7010fbd0a7e0b1829e85cb0b641728a808617027418540bd892212c400f80bd0522332205ec4b1003e12440cc8cbb07d6285c192849b017a0dc465840bd81ee007c26187ab198602f498444c3819a057c599437189f2127424884b1003e33442b5819919760c94804850d1666057c202812108361ec436b80690e7a1f840428371098513be0af80cc814f129c00f80f7014d10b6315842c892312c400f8199064a124424d83eb1766077c3758a190cbe44bc3da87d5166a096c3d5900903422d346628cb30b0a14d40e384db23cd130e07b823d20f605f225ec3c920d112c6282842e89231bac44542c581ee4dec8974199a3d6442c2878199058a268400f8a16858b066488584d909a62d3c0d0856120ea124400f89af141a057c258834d22be1afc8b5936113ea27741a9830f0c66049434191bb057e0b1450844b1803e1bac50c44918df2265a0ccd10b0a1e2d3c0d0849117660c942588199096e12f400f89cb0f6a2cca25eca911576132452744b1a216143c2488bb3033212dc1a68265096112de0c38ad68963442c28784d909a62d3c0d08561064a12c48af86bf22d60d4c18782c509662aec2028b328967007c5278aa114fa054c56944b1a216143c5a781a1064a0bcc55d8cd1166610141a9837b06f24c4463a42f3a216143c22f419989664c141a684b32216143c27884d909a62d3c0d084911766158483a856f064a457c35f916b26c20d4c18786330a8e101c0cc81df030e0ecc5678a9d05e629e20ccc49d0df20664202912f225a0e145968b170faa14841e480fc8333484c2588ab514862a5c55880ad07921a0c0cc845a8967442c2878b4f034212445d983250966077c0c385048967197c25987b50df210ba259c6f911390bce1798200891328643758a1688fb1bbc37c8a38848331a4120441b82be)) (q (ReplayFast.packedGroup 6 0x806177836083ef4bec1b541c184f60a020cdc01f06ad061622b90ae83071a1c106417b80560c420bcc02b055105d601582ac82ab00ac153414f80560a92096c02b06a10476015834a81f700ac468404180560102077c02b23e9038601581c081bf00ac11b40a58b2e08b204dc02b064102660f6843e811b129c06f4079803e0292030c345000d013e09692848057005c0158079009e018400f8adc80f300ac00b8061199e013e0278061002e00da027c6ef0056005c04c804f198e127408e80fb00c210540af855d013601e407686b7064a023425d874b0c661cfc86c8179197203bc24980e108d213d420583c7079219fc660411d813200ac00b819702063c6a03cc0790131040e447801f12a103b6639801f153d026604c8061002e105204cc017003e00ac50a809918e61574030832501da2cc40af8399232209dc414874b198e03bc39f929702f6096465c40ed802e007c0158a15013231cc2ae80610206197433880ed01ee12b45bd4103802e0184015801f142a02642628017003e31cc16e857502461a4c1d082050f1a1ce488b8cc7093e1424968814e8133005c0158061213603b400f8017142a040c04c8b3082070df41a64099802e0c94202837b0d2500ae37d8061002e00dc03086ed00ba04740a9802b0a9e01e4030804f199613cc55e815f12b2255c1928099197a02740818d71198a11ac239815519660a840704099892631dc092804f199613cc28b879b02be25644ab8c1924764cd43b981850e9603bc39f85ff01c205ec659809908e233140aa865d21fe152c1d182ca82ab45c43558605024d01e6096807880571bec0308017006e01843768a19157a04740a983250056197433887b5199500ae030802b0dda0c9408e8153157a286402e815518ee13f42a78b7f05ba0a2449a8ccb01de4bbc65e862b030630620aad09b19961ed4202865d06a6453c3cc415394a2007c59a411d8df60474376806112b2255c78d92a2823b1bec0308017006e01843768a19023a332c030802b0dda0df463b867116fe0b74284914d1832076c0e6814f8d563f5c365864b1fa9047603086ed005628641be8c7702462af402e895912ae0c945bf82dd07aa445c11d91ad07461ccc39b8099013a1cfc2ff8767197a0474165862f2202437c65983e107c630640e681f680571bec376802b00c2326a08ec0f7047a05d41d184ce820f0d6c19440fb802e2cc400f8a4c813703ec083407984c21a341508295029d018603c809b00c200ac00f8017064a22344478aab16a244ec9a1915f133e293453d8641153e054c5684107802e29a204dc6fb00c101e608e80618136066c00b8061199a253c4a88b5080c3026c030824500f1018604d80790d1245c402790df054205542d38b511236227c47c887b06ea049449f81070ee60e742358471128601844a341558a2e04a40ce8154820f13cc950409b81361a540cd8325005608048af90df213612845528a0116d62c7c64a8107191d08068af8c98820f01ac20d409b80f2026c0838017166231cc50a8b7b05ba0c9455c8275213e331a083c017013601e4015913b192d026e03c8689013627d44cb909f21be284c50684f3040226bc1a6934313ba19043b984711421026e03c86890a9e427c86f809b152e2964558907d020e11ac2388ab3156a01861a6840d00c1026e100854f0d120c940158225051e4d0c8b5864106a6026c6388405162d026e04d82dd02464b248d6838508e22cb2147cb1f18be325416e8274844b2dac5738b790b1a45aa100c68922fa0d3204dc09b020e32b20ccc1630331066e34d811d0d3601e603c805c823b007c08e417da49e0d24276861680f301e408ec017056101f631585590da501e600f834d00f2080403e919d166501f600f834d00f245241008c75024a005c666815f12aa254c35f855d0ae60c9460b8375266a06143a5875301de1cfc6e4817b1976026411283a300fa332424f850b02fa12e4173866b061e0c340cd8431086901f62ff914918ea305c1ba8125093a13cc08e807d0a9508964aa89530ce60b2c317911d0c8a4d8203ec4930ace197436287e7080e08940308cc308e2113465887e500fa1a0406393610fba14540e840618c82018436f9360844b159c4aa89530f5a330c238844d19621f943409361058619141d84201869a08048ce807884031bdc00f8017166201e400f8017069a30548a48c73266a1d343c582df075501e61a6801f040201e41848b3280f3007c100834d22be31d42ae815f002e007c6668a1709fa25544a986bf064a305c99a877306ea1d2c20288290e7e12dc0778dc9093e32ec2b1807902fa32c41738471061e1062100c6f7069a007c00b820106122cc2100c01f002e057c8af8c73078a3054341916516f506661b787e28317058c26092b8830702740af8dc90e7a1d0c84b8771104a0894865417d8ac60eea030c64100c211ea02dc9490f69005e02d801701f7007c02e40aba25a283a02dc351069a060c02d83eb002e007c42480ab142d016e0c18017003e04ec148805b096e252c055405b80b6060c07d9305002e007c19280f70cae062c0af87b502fa197439e91f1212e330c4678c168317005c00f889f01562cca0c1c34d030603ec02d915f002e0274982801f064a06641f5815f0ab6007c4ee8a1113ea02b41ba8125243e062a0ccc65707d6) (ReplayFast.packedGroup 6 0x24e2478bb312e6442c288806f03be15840428b4d260a2aec6618a17166615741a280f7012602b460b406fa216144437c910b09e213642b0911b260a007c4b989a114be01bc1778b4d010a293c19e8121026e051c556873122d6425c1a9840284f7005c15e8cff0cf1085647080031ba608546bc41a78a7a14ec18081a71ba1047e08f86cd04f50c763758c468637135c2c2431199621bac65942498492120c312841d09ae031c2c242f185e20bbc4d0430f803e1b620f8c01f061e07c453f42498492135c27493050622191c358845e8623120c12342498906118c29890e904910c3e1b1836502a50926982845e848f119c23284d72421080e02e8a58800b1da43838247049200142c78202861b2aec02e8ccc860733ec67e8546860337b46f58546832317840c842ed98e6017454b42c193ea457c50042ad962e457c58f401585820052115c3e1006a16dc211831c83b308ac6394107820e0ab20e4c6e1006d06fe8e680cd0f8a1b2c1cf418f992e007c5554133821e001a097c4cd142902ce05990651571043e1a283028167007c19a8c9680330214249909d003202cc9d59151021d02ce059812d213a124c33983af0c9603741ff81a1033a04bc00f805d16f62854657834500d60722097c12d000e0c0c0c783068033427424981af09b613ac099812f026a06fc0ec85d10c5a192c3229249003222ec0158306838704b418340b78be209aa059c0b3016e18b404285d10ac214cc0e1802b0c8a0c3216ac6210c8502ce059800d24ba02de249909d01821112059c0b3016e124c0d7802505aa0bb40268301081e02142229249005619145a6830d860e4724370430780c21052181c33d06662a92176c1af004a0b5417643018a8214cc02282ed809a110a175c5b707ca02620b3c1670049023e0478f9c83231884135401980320642174c01908690b9e00c83f085cb006436e42db803210aa16ac0190bd90b4e00c859a85a3006488040e580320392093c019024d0b3600c8bce8597006496e41438032050a0b5c01902d50b0e00c9082857700645a842b9803243fa152c01922390a4e00c86c0850b0064411426f80321b0a135c0190b5d009600c802484d310241f983a50c5642020e4c1c91c9107be8fb858483d3088c7d58f9303d2389a0f1c21f03de390c0f18e2e83df07bc0f28fd484a3179c46a4225844a087c70181ef1d6508966fd8e8d03d23a420acc4d309c205620f0c1e11f8a084480141e1843e08647cd40218a6e008410f82231d2d073e06c80cf039e111c2b183f8839f033c34741bf80320dca0dac21f04463a420d8d2171181058e3158b2b003e291a083c10724fa2cd20aec4d509c9044e608801f14ed03d60e783a680433f0c10e8ec2803b09441a7400f803a05740b1884909fa24242bb81af0042003c0da887b0226017407a889f034a3bcc77c82690525058e0ae816312a600740d882c3044906c60ae801d033e05744a3816312a6145c9aa8909003a227c463812505a206c45708224836306bc0d881b50be6193c305893f09f611c47d490071b863f440f282b907dd067e02e887a82c71bdc00e415d8df6007600e8196809f1a540d881b5070604d4166401d801e008400e8113002e06bc0da82a5037e007c28c883a803b06fc00f801d054a004400b826b033e219c027887302ba0ce4142415d836606d40ae8163064621da0dfc94f0576253c00b8909036606d40f0826f037e0d4c18d892c83c3068c13541bf921221ec19681b30042003c0da884902260784137401d837e065c00e82bb913e24240d0826a803b06fc4848197002e06bc0da8855057606fc00e826f12d6065a137c87b121217f442441bf8dde06fa135c779002e06bc010800f036a046c15d826e803b00740dfc957003e224a00ec019036606d40cb801706a60c6c2d685a90042003c00e859d04d624b41b681bf123509ae0d981b5002e0d4c18d801f06b621da07cc0f904d50aee2d6859d0cf9040e537801f17e9006615d810300324c1416542bb8206006498282bb1192255215dc5a707b20aec05481030e1a25cc14882cb128a21344ac88a110fa25342b5815f21961adc167c1770e95040e08192c70206169c4ac4103859e1bd408142cf803e169c44a42cb803e232a162c3e11cad0b0e0088a62856b325464783a519210ab61568afd18160d9c60242ad855a0d8c95d42ada4fe2c9a154c56108f1013e34a804e854f326400f8aac854b242400f887085432b9c00f8a3a853f02745ba429594ea2af41bd8a4284cf099c73582231dad099e10f821d1cdd0946128821f043a3a1a128ce7504463cf20e0c0010605035e06b8400812b4f0c92b809482ef17fc39f8177083e08f2098c4a50262094429340f99e22070413e82671e0d03c607c80f10e090a261448c5b05a23222147c17501d205520c9c0a903250a2617592da850329fc0e68aa284f71b3c733425f8a1a49da00ac1db03b2168400a825e84ef097c42a425580560952122c1b5035e055202ec05d0612091206bc0d707f5017602e93670aee0d0c12cc12d000d091602e8577023a001c1a184f68477007c19a8c98846f007c19a8c8e845b007c19a8c9084571bb463b42258dda255a02ec01f00ba00ac2bb8060807700ec00340878aba021a0bed38902f908360158ea8838b00ac0e240cd88da0332102c2e10455)))) (q (q (q (ReplayFast.packedGroup 6 0x27402480a10056046a050c0850142027426f84e1059214ec297849f01b242ac1a584490a7e0d841b6836f07be0acc1a682231b9e376c684842704da31e461883e506ca069a050c09d0a7614bc24f80d921560d2c22480ef07be021496b81bb0da207aa041c083045a028438f87691d420bfc3688db8813b0d2c04e80ef06b60a2a01cca5b15660b5c54d4005893e34846918d131a3e00e417f82b5003e001204ec34b0a7614bc24f80d92156112404e8084856f266400f8a0e827b17541329364813b04b49cf84df09c20b2429f853d0a7614bc1b0836d06de0acc04e84750446344c09e8302813b127c06c90ab132627e415b809d1a510dbe69082231b750db66d882231a3d0d866c482231a350d2e0d7853f0a7a01141a5834906c20384191880901160dae0608092869301140d7853f0a7a129426e84e100820c8c1a488090116165c01292af0182019a1a5c08506b2000c1a5804107be0d4410c83678d96376a1a5c3590006089c022849f01b242ac1b0939f06ce37946e38d4f1b6e06f46f58d11276e0f9409e834b05fe280a1b3c08501c208641a543618e4605e48fa4359808a06bc404808b1a024e0c2cb92af01250d2e24f80d921561c8c20843498a7e14f49048322851714bc24f80d9215614ec224828a81b3427406c433f8696374c10d8d228547022c01241eb9a66088c6fa40d981b202120ddc4df09a61abc6e78ddb1b7637446918d89084e1a840f58b8a81b303641a4829705461374269836508020ebc26980d906920a8c14b836509be1abc015833f06c206ec111821b1b9e376c6dd8dd10006109c3508809171607ac6c441bb81b20d24151829706ca0d640158dd303760d2c404800286cb172c0e241bb81b20d246e382971b6e363c15984df09c20b2415184d30d5e06ec6f5830116cd0d8606c8349054600ac1ac8d331a461b44696434b8432085c69643498696134c26e834886970d2c1adc5d5255d040617f8005954a295c17782d702020014395434b86960d6626e84d3044e033c200434b89a613741a483af06950d5e6968dd302e6353a1a8cdd30d9a37d21a7cde70da2373a1a6cd230da234ca1a5c0d900560cfc145c08505160d3420881bd0696088c699434d893e08e455b862b067a374a145c49f04fe0d2c1458238869710440de82231a2612a4694428b813a0d14691427f9aa234cc0b98dda84fb09fc6a8827d1b9509fe13f828b1a8d036626e84d301b20d26200864f07f9036626e84d3270e03641fd433f8916137426983fd25ae0fea0f1ca13003e267209bc137042e078a147c2111a2d03a615e828f01d2215400842bd82ea0af400841f783ee3dea198cd6d1aa6087c6af4137826e3aaa194c6e923ba4daa192cfbf1d82087481b43218002386218ecf5b1ef2084479c43019b8e07ac6c742f39ee23dac1118e7c8127138426e84a501250bae7998f71043e3daa167c523059e086410f8f98859f40041088fc284f3387410c8e2684cf3b0c10b9000844b174446a41f7a77a3d74742821122a23cea0f4c1e91d4e088c80141e98432085c762414182820cfa0f1cf951d3e08747f541e18c4a0c5408141bf83c2184a0dac61b277105060da8eb3043a3eaa09bce9f04223a42081c62526d6382c10340eb814e170a073c2670ca9029e11281e303d1016e70782111c190046008805b161a2a1402e8c45093601bc34e87ab075a0fac8048c3f1886310433c89cb022e029c61e846d1e55016e0088a8500b600ee096803a80b7004402d8c49063a004402d8c4907d6279424d8bb3188613e454280a7093a04840af811700de30fc2b686b702ee035c39986d70c3a09e40a0870f187a0cc41ee8f2880b7004424d8bb318860fac4f28a8501ce03ac27b805a81d700440738c37260a31041f589e509362ecc6218a85188e040c467836f0e9604dc33240e780224c1462083eb13ca2a1424d8bb31886457c0818c2f119e0dd433280e703ed035e0af82cf1049004600f80110df62a3a008c01f05d600440758a3f07d64c14037899105222a2c5448121151a154c20484f90df22a448e291450a1e29bc31980ad23fe06fc3a5874f150e17fc3e4860b0536116c32e83c709560e8c06b42eb803e1bbc54940eb803e1bec54783ad01d50a9615282c18c8a1b8215fc397000d06a60d481d4852b07c414a4245805e0baa0c8c1b303210666122800e82770d1421640238046481209bc5ff0d3e19d2037c06f0dd6158409b897302762d34599413b92e604dc55d8085068a01bc0cc813b091e0afc55d840506f6305a037c13700de25cc6688085033204dc0378973091e2af41a282c1157a04ec34f8bb311fe077c3da8152858301bc09b8abd068a066409d8973091e2ecc47f81df04ea054a15fcbb303bd098e655801f158108c619a8c928403079c71541f5846201e40fa8201142d06668f5806f12e611f4244418b9962007c562413780de0bca049c067004901be885851109b2158488d8b4d010a01bc0498137132e2ac4521812103322a940c58a7483334c1455a936122be29d43198a970e5a1a0c15f41378126123c5d989732216144403781df0ac2446c0428b4d09b24c141a28137142228344d782c113ba02b40cc836f179a098a160d30514222804160936122d61a0c09289dd0c660d4c15f91e4826f197c89787b51ade1f7c15686972341) (ReplayFast.packedGroup 6 0x341c15e90910d5a134c0f0804b088a1592025c04b272d0036096819900c6191c0a186010c0a0e1c149800d11820c4c057400d8c0a0032057c1c50cb60642031c0af00c503ce096811e815f04b4302868d0142230415e80e9229e0c141309091058e0d1c6fb8119049e004c10340a195e6441c0248179049e03ca031c063025a18140cc80e50c16038432781411182008432386230c4a0e5405080eb018a03542328bc1032a073c22c40a1898a0eb458340638c0a0664072800d95e6012405786010c0a2bcc00582e7213a1cbc88380df001a4b5c30581b300020f343278673040e18940bc914f049e083c18c81590a8e018c1d6856480c704b4339872f00c6143c356812702de007c050901882df05bc0e581e701e905be096811b037a04cc0b781e3141a4154507416f85ba05bc63b8c6f17fa18d482c411b825a3ab480a82232051018e0d384c502a6046c03182dd2045069e09681cb01ea069c0f3c12d023e01ac1258a18815f04b4460812d0b9603cc883817904ae06bc30082cb015e191c13580ef21d20c1a079c12d0b9606bc579800b0596081c0e19219075a03ca0ecc12d277506e67d38fcf03ce409a0d2c2cd2061054e25f86ef0a99046e2c981d8822f0694143409189b2476a00bc50f002e034c0204017822e087c008806f02fe005c1d682910e1a0d040a9809102363c2c739829503720a7a0a9c01f0dde2b644d184c902a5046e008801701223c2c0dc9323054217f408d411785221c3408b421fa20e496435542198ac2160a109c64d176508461c7826704460864752411da60204740bf9301000e155416942038cde0392100c1f91caa41441f2905683f307e472983e720a507e61f182c482df18ac21b410b8ac6042c18a816e83d72144211845d20590796719821b1bfd02de26e84a3016d075e02a875f0f65075637d8aa48393265c02e8a148127024c1d0805d0391073656b801f1991072654b81cd14e906f678e8e45207240dc81993c11d6906ee65d801f159505d60968174835b2dec00f8a5c82eb05040688f7082b3380496b817482030564080414f85f62dc415040398072053c00841a98cce09e410f82111c6d02760fa809c834f0e4c003419181d209dc008417b94b22de45b98b7509ce0c2a0b9c6eb16f905c626c84e907fa469a079c38901e504f6289813c82b305647f381e51cad05660f98200827b1aa495382b8826f007c0bf929282670d1452c411b82362962080c1011f79046e00f929282033e440f68e2081f70d0400840f980de001a079c2411d4503be298879c81c30c940708223043e3a52070c6271f5d02863778390813f145c16d409d826e084a04bc1550021024e1018b7a810718a4237405780ae020c10d8223025a3faa041ce9f043204b475540579fde3acc10b812d203901060688584807303e4788403581a246ba019c32f06862a92018c2cb15c100ae2ac87bc800b00c4390809f003e03cc42588470e05000601980cf006603440198085008a00ac24f84a502b20014020811907be0a5c1a4835106b20002002c159006602140158005093e2fec19081e2806700ac002849f01b242ac24f853b0a5e112411c80330a7a137c26986490c9e1b84358849f10f21bbc37c8cf48067025c6948d2d084234aa015c64b09a6137c35886450a7a00ca002c53d09be134c0028035002e00ac07d91070d5e19140e440338066072201ac035010a00e429784d30afa04ca01cc64d000900d60028645000a137426f8039008a00d40b8864b1a4d00d601a8005010a174424f80d9215614fc29e84a309be134c001832300ae0a6433d91070d61015e20882171a52020c6894039a4ba001201ac225000b127c2528005006a015c002849f01b242ac29d852f013a028414c84110126112401c86d11a6609fc09e8de68073127c06c90ab0532104412786d11a66372c13f8de7084e00e2049c09d093e0364855800501420a642088057035e01140428219000620240458093255e0daa049c08b101201140d78597102e033c04940a1893e0364855809d0142237c00240a1882209f4008409d80ae001424f80d92156128c252802b010a03840bd8003043634a46899259010712a46994057800a127c06c90ab00ae237c0de4057893e129401ac049052e046a002c12d000a36dc6e3849f01b242ac6f2853b0a5e0d2c22484df09c2374c01a800310120b246c782b300ae0d5c9908a9880af20246c7809d1b8e0acc04281ad093e03648558de507360f7c0f585bf0ca6020c17c87150f021df43b181d700ae183c40b8d3e813b128c2ef85dd1be237ac2e5819080af363c02b80d909be134c0ea81d3046a0c046f88251096a37aa041c6530566493c9c18df11a7e177c11a80570352183c10440359ba636dc6e3849f01b242ac6f2853b0a5e112429f853d03f20bfc19183970569001629d852f093e0364855834b089202744048003025a0cfc00283df069a0d3c1ef853d0a7e20241918003006a109c0418366800b2024001812d067e14f429f83230a7614bc24f80d921561124050810101de0014694410181b2105c06a928c81df127c06c90ab273e03bc0808dcf08ea0eda080c13d1a9a36d46e08031020104f62138ab306562a9a077c49f01b242ac00f80ef02e635346a282ff056903be9cf8dcf08ea1232050c12d027a0a2a04ec49f094a)) (q (ReplayFast.packedGroup 6 0x68404391450621021e558849d022e32a405c802716521eac13184090ad205fc0c5912f0faa021c32b8c8e804f045c6548c0d156206040978cad025a009c07a810a825f0a4405c410b81ee15b42ae88251052042c06b4027981a2ac46478237004d04b607b84f90ada157499a83750e9620a406b85ff0d9212ba08bc06f0171042e3a586c905f903d6635915f01e902e601d8ab0811702e40b540758df60844657403d80d2051c1778007807a001c37d81ac80970aec007403d800e09640998084800f01bc003801f007a2dd424d8075000e007c0458b79093600f435b86d50ad606840d1804b15ce26fc0af84f901ae467c1a98b07029e2d7c12781988117126c2af804a80eb1bac5e08b7c809700f4003801f21d205ca01ec007003e2dfc01e8b7300de2dd49828b7708da05fc24d8bb302f6021201ec06f000e007c5bf801f16ea156c0bf930523462ddc2738409003e468c5bc849d260a2ddc2b483eb201226fc573867502be1ed43ec86c70fd9001e52c929314b205fc003403382b6109c0784031982a017453a400f801e00c4019817f007a0042019c5130a2e1424278868902fe0044019915f22761afc5318259025e01d4656804b141901d635f8075197e304c1298b2e80eb0d0c4cb8663103e46f42388c6e80db03ec12c403382fe00ca031c29b0c7a18e415c403d8672096201cc69506510096068819a80370344021801b04b203ec06f810f01a6034401c8117019e022c92a820b0c4a421c71f8651004a0c4c031803d0af201b40858f02807b096407d80df006e0e3410686a7062e41b40989312804b022c105859701a6495432890870366096407d810f01a2030401e80e504aa00dc012812d041a1a9c03a9312822f03440334039819e03440a8801b01a2019c08b81d704b200440fb803880cf09640e1852b021d00e601c801b019e034436783331c3205d45008153049e010c0fa92550af1006e06880d3169e2ec45d9801b1782019c78192090085084600f8ac2841f40ac817842710a100ce0198258841b19c4006412d8d56192c0064109825a042208bc12d022d0826096866c829704b40a54039825a00e204ec12d0139081e096821083ef04b415f41e3825a0cc20d4c12d0351039e09680e681c304b407041db825a0bca0ebc12d05d503ae09680ea83a704b40fb41bf825a06fa0e5c12d059d06c609681b0804304b401041c5825a170a0dec12d06a906d60968588829b04b40a6408d825a02320d3c12d1a0d066e0968d0e833304b48984195825a09ba0c8c12d1d7506160968fd8830704b475b416f825a405a0aec12d2065056e0968e4682b304b47f94155825a3f6a0a1c12d1c9d05060968ebe826f04b47dc4127825a3ec208fc12d118104660968e1e820b04b480240f9825a0c7a078c12d1bf903a60968e4881c704b47e640af825a38a204fc12d1c2502660968ff0812b04b47fb4081825a3812038c12d1c75017e2e986aa80ab007c02e8cc080a703440214051825a0c72001c12d0006056c10b828e809b04b404a402f8336041a016c01f05e100a60968e9d04363f22003c6f914bd0016096809f005e01347268029207e0014077904507c637dc1ff800701823af42118ca9003e2afa003c12d005e0014943904b03ba167c014804d01de37dc1ff90471c9a40fc82283e31dda0f44227822b18363af411792091ff1001609680e9025a01347268029207e41141f1802f00be3bb4028839b013e001c09383eb0aee497c2208f251d7a108c040823908ee2f6c3e887cf0b1603c40024029825a0134726802f013e00a402a9047213a03040698fb71dda411401681f30b72014c1f380710e3a1fc42fd85d90882077202ac0ef013e00a402385c900a900a6096802f013e03bc01490470b9237dc0048055824e16c2014c12d005e00a4776909d0b462302014c12d009a393482283e71d7a00a40178053213a3edc46081f30b720cec03883bd2095013609680ae805f04b47f0802f015e3932017c12d020a04b4017804d07ae015481f8099208e0f9c07c4099813e03bc09387fc80ab04b41f180f8805f04b4017802d207e42747db404d825a0154038871d0fe20464823824501c602640eb903f1f6e16d4026904d04664de208cc12d00aa01c438e87d3013e03bc82280070aee11dc08c8185207e108c1138ebc823304b400383eb01de049c02a80710e321d5c38b82f71f6e407434c904d0b8e046409b861d16e50466096901d1f6e04649c881f50b0e047a093c12d1766001a08fc2af03a504660968265203a3714907833681f303a482240ef825a03a624d8006815f03547be40a580de06d2050c62d054901860968060813f04b407c403389ee0a0c0194097819e089c84e83fe803b04b400e4089862616941044067825a0af2031c12d10aa025a025c81f18d5003600686aa808704b4535400d825a003411382bd008603a40cc860b0c0218148a7804b0a1242440c184e90d1a0b440c8820d0526191c06080cf03b6029403382a2809704b40068227057a010c07481990c021814323804b0112018c04580252626145c0688074811304b407482bd03221ea408c4063825a08540ae82bd033205540319171013e1a1c077825d05264d340444063825a03a498982bc809704b415e80e904c24c4a006c12d0c161814031864f001a1a3490c80a11182) (ReplayFast.packedGroup 6 0x184241930500de446c01390af00e61eac067805280e701bc88d90af004e0004030848300be4c142b780850206081c2c187ab01aa0e2c01781f880c3120c874911b00c2172c30684b50bca119a036d0e308c5018624180c70b05017e2418645048e031c02ac5850b06135c448405382120e2c1008393020d010e95986ef0c2100e61f584ff242d000e001806f0385000e01c81af0366000c029811e800700e4001854500de19148e282288073000c2a280390b9e028201cc0030a8a14e429f8535007217e432486e503c2047c2eb82e88073034484e8043008e000c2a285390a7e14d492a810303c200e406080cf02d61b8c3118438809f043c12c402584b2070c184810e8007124c037800300c20ac2001c055213a009400181b30c4a01b4223856300e6194490b86210016017c0274073800e189484e8605039e182c1e1834701d501b6037909d00aa01b406f8003036600942e7862d0c9619140a4843105a2002c03980b721c2188a001c02500de000c08f843104b2037c07d405580de096408786bf0385013e16886b10a260632012c43b087a0094051909d01a2421c0214025804a013c24f80d92155013e21e80d103c5009621e84330876151c06f81ff004900f60cf8196804701d401e80550046007c9828502807b008c00f82b10936008c00f8503007a01e43198023003e29f40278363015a01bc0dd922f0f9a1d4c9028bb1134100f65d981cd00f218cc011801f14fa013c1b180ad00de06ec204846d004e0fac28689a1024213e4902874d0e9e1cd43e4803d08b60f1c0e840798046007c53e804f015a01bc0dd8bb3081207342a98079004e0f2423681c7074a13d43e287c70f7e1ee4214808307d101e6011801f14fa013c056911b0a661b849768681154204343a6878b000e01e48a1404f809e01d6011801f0561013e011801f149e402401585028047008c0278b3309360c32027c08700aa305c056802308d62aec24d849909260f0401381bb0aa213ec29281c680472aec011804f17620232027c02300ea2aec1e086ed009e334203ac00700fa285c0438055182e2aec05581a11666057c467874b00ea17fc39f80f70752147433a40ab810e015455d9099039a46bc013846d079d008e63a80bd017e008c59981a1043206ec05580bd017e008c8048b32804731d405f8a17010e015460b8abb015a0dd406b81bb025a008c0e691a3004d035e03780bf80762aea05ecabb017a068c01d40bd957600ec63a91eb037646bc055c08700aa305c013804b03fa3342043c0bd090a021c55d80ab1666057c2b68bb1142e02fc0dd80d70e961cfc0bb86c70f61035e55d8c17266a209495c8c7506f60a9c8af8cd0817f12142b0840d055222ec26b8463015202fc865844305561d2a05ec087017a02ac5998c1715760f04279877318ea023612c803722be08ea043c0ab1666021c01384810119021e0e680bd01562ccc60b8abb010e285c08883c109f61dcc63a80d7009f457c02740d7810e285c08888a4810f02f40558b33182e2aec0438cd106f609cc97b83c0810f140405e80ab1666305c55d92f70782154440a8086817b11ac055808d166502ae3d5830c811b02341e08bb3182e02341e0930519a20dec35b806f037615b455d81cd01ae21b450b408d957615dc01d40878ee60a9c8af8c7480fb01bc0dd40758522073202acad3003e330a027c23b04b1012e148930500de012c0bf802b004e0fac0c3849d009e2ccc5958b2d06be26bc2b483c900aa08f40b087d501fa0ab2027c3eb00de05fc0af804f00aa32ec507865f225a04fc116915f18d9015609d8084809f4c14037817f198632d450880bd10de0b84637915f0461012e013806f15660a4455b8553260a2ad4236817f06d209a4042402b8216013c0b0804b00de1574982808702fe009c35c8055198632ec015869d039900ae2368409093a13d41d2812b00550156025869d00aa013c08583350d720584025806f010e009c03a8c6d0472164405540758aba4c140bf83eb030e127442087d50256114c6374055809e042c19a86b90096021c0bf802700aa01d41f581870cbe21043ec883100fa021203ad30500de08e465a865f0ad204bc1f58a0e80ab1a74025404f80964c14037808702fe009c5598ab5009e2a5c34e8abb0d060da455b83f3098e1f54091825b132e064c0e3404f810e012c9828ab500de2acc0bf8abb004e164447180ff0c6613440ef404b8096007c03a869b0561012e046805d0562023402e887b0a9e013c1768007004e012c0e48157053a0152046c10b05f20232059d093022d013e0858259009e03d417c80b302630174158411785da0b840e4405580aa2ad2085c3090216009c0c781170f56324c2b48aa502fe0a9c0d0869d07d64ed40ef835d1402317c097c0f702461a0c1708144822f05fc37c82a6821701740ea805d0aee44ec15840878df201d603a808702fe1bec046c0b304b1021e89d8075803e0ac40d080750a560a9a03ac01f08a62a841f5801f13420cac16c80270f562b4c0d08b4f0ef22b2c56b8075010e001424d808c810f18a40a64075804e0e948ef816e804f009c0438075004e1be40c540f5801e0e0c1214087810e009c00f8ac681730c9c12c407582fe01d2043c6ef004f02e401383eb1419009e05c80271652068404387791959021e05c80271652))) (q (q (ReplayFast.packedGroup 6 0x43f402085330a6a010c009809b002247d4047827a8027000c87e802f071602640ae81fb05690016007849b000e02148af86950ff2043c00180d5019e160c009853325da0b04323805d0009003e042800b22be013a005c03b0829002600481a1004a0212004c0850012002c322864b0c9a121c0078015019e0304001800700b6014400c81f303a500667648f3f1e5e113c1178112802b003c004804d0109004e8d79145007a009a007c00b0c9a49a46ad80dd00720082005c0850012007400d80848013021484e80190012034c8a88227243a025c0e080268013021400491f501f6000a004c08500120eb403340098016003c0be8008801f0764042400980260024062800f02a2002c0658019213a4e0c40b90d7252207d48d7803f05c5004e00480c5001602ec0658085213a00a41ff859f004e00ac02282d50ca1002e0428009018a000c0658019213a06bc32592690ba20ffc013800b2406043c064829902d20652005c007004617d40e94009801219341d780dc8013003c04280090b2e4abc06e81510c9e076468c91392062136c27686b103ea076a004c085001217541dc81d88013003c0d7808502f2002c57985cb0012004a005c0850016082c0ec401382ca0b0c00a805309b613b409a86af011207d402b4009810a42740d780090025003e042909d035e428c112829700920f7c57983650b2e00a400780138026082c0d2810f00060014077807700ba015410383e1004d003e0b28049213a06bc00a805309b613b409a811504a2003c44380368053032c062881707fe0114013402180ce0212001c0290042000c11380d3006100a6010803300350086014802d000600cc00280210c9e06d412c8495004e0f940c18221024d00860148033034e047c002802d0006111401880210c8e016412c80071762017c013860b235e181c88d850d02e2031c29783fd0c2e039c2758043049a0fdc11a81548067000c0194029800600a4019c64d008d00a6001802901de00c2014c2590052346432780030ce6172c1e68005005a221c00383eb00be009c305900902e2008c0b1936100660bd4030888b04721bbc13a8ab280c318ac00240338066001202fc06b006718ac15b4029805a000c0028055005200142dd864f040e108412c857717b500a60028033005200b402e81ed000d01560c1821b02b100ce404803300aa036c0de405d812a086c0c840558006200c01840338006200c019402d805a0824001809f01b6011e3258030805b00b4325802d000600ce3268030805b03c400282210232202405780030066096402385cb079a11440a180710936001c1f580e9005a02c48a280c70101011e12c8003093600c2001c25909362ecc02a8003008e001c84e811f038a0d1c0d585b0808f126c02380d1235e42641df40598282088409b40558c9a000c325805500b24be4994800904b2143440381dc80b3084c12c4055800e00c40a5825900de2ecc8e040538252005201ec5f5004500c61ff8109004d00560b28166801f00ac8048053070201640078aa500ba325a007c0592012015455c816100a600c4176803d06a6024c007828d00be285401182050b7a1e22007c0070022003c144832d047e038c00a810480ab0164030800f00a90186804803d0262017e305829b0d12144c26580630cde04f42cf82e480b3014c0428381003e01640ea900901710166804805e80a7014c00f900900b2065c030405fa0c60962029c0592012065c072805920122ae40cb8053004603b424c860700be09c466382c3033a285405981232225017e28383b507fe0fec03b807b09d60b0c061828480b3017c02c406180a60ac202fc6fd023a008a02cc577007a014c02ac6f70045014e0078203053500e601c80d509362f048d78fa300a6194427f92910415014e24d8fa3235e13fc0a440418046000400f86ef061e07c456a89a320e229fa01cc0d5007100fe0f5820e805b008c01682f5141d00e68d780388003120c02f8001007e0104312841d01aa0c6a020c0cf023d00fe029804125ee00fc000805f090601bc92a8647010a009c0d881b50042002c1f383e1077e056c711821d1bfd014e02083cb0a1a0742020c483008214c423280c7008214c424181ee8083120c01f862508c2119426b80c70afd00fe2418bb30002017c08f848300de00fc8e980470796097a01fc03f25e2009c000805f023e120c04281cb035201041f3850f0af606fa01fd2f1004e017c07980850002017c08f84830396030406883e707c604e432380648003000400383eb0a6200fc030802700a601bc2af91c100be120c0428055018e11943238109008a09241e685d501e60d14035899680ab021401f8061004e014c03780010abe470402f848300aa037432384e3008900fe00085310906016423183d3007d016602c803f807e01841f5807e80c301bc000855f238214c424183cb0a1a11fc32383fa80a7030400085310906118c26b804080030214000806f016a4994000806100be120c06280c7213a434c2bf802709ae01142098816808b042410381e907c20f9c0f28e5c800302140228483260a014c036806f223642bc013800100c243a402f856f0f5601cc005803f0212008c00385f503d2485c312846480e706bc579844b0b2e05b404d854301150116241806d000201bc2b78045265901b62a0806c80a7) (ReplayFast.packedGroup 3 0x46070864b0201001624d83eb0ade00040038009010a07d400291af006a143488d80d50a5e14cc29a800325a200440098057014e42741ff83fd0c8e13a430b40138c960244160401181f6043c003838d0136003c08d864b036e06e2007c345052900161f5800103ea008c0048291000e0214013804b0bea001406780c500724aac021809d25ae2032002c38d0046001c01385f503ea000c009806b1c8238f4325857b03cd0006042800f000a0044000829100de0cf41a28abd156e2acc55a8a750c5618d421780cd21c2009a009c345132d0046002800f09360fac004829100de0214001806901aa00e48d791450b06)) (q (ReplayFast.packedGroup 2 0x2ad43209303100900361a28a428017000c00540058006021419e8258800700040048085000a000c0bf86f90045000e377801f000e0e340f8833d0502000c9558184800b126c2b78001000e00240428005178243a400b850f02fe0354068852f0a6614d41c6800325a2043c007809b01f2004405282990019) (ReplayFast.packedGroup 1 0x18001000e002404280050016096408786bf001a0d1453a8a97024a0dd4007818906ea1d343a7878b0eea0b7c9b980230c664d0a007c0a9015a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28017 : (runProg 6 (evenMask 217) (s28017,get4 s28017 0) p28017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3159 := (m.upC 61 0 [60, 63, 57] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [15] [40, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  intro h16 h62 h64 h72 h78 h88 h92 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28017 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,Z7619,(R u1 Z5 1)⟩,⟨Z1065,(R Z5002 u96 96),Z1065,Z1065⟩,⟨Z1887,(R Z5527 u87 87),Z1887,Z1887⟩,⟨(R u120 Z2659 120),Z6725,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4158 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1321,(R Z5115 u78 78),Z1321,Z1321⟩,⟨(R u72 Z2082 72),Z5686,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2999,(R Z6925 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z480,(R Z4404 u87 87),Z480,Z480⟩,⟨Z1477,(R Z5226 u87 87),Z1477,Z1477⟩,⟨(R u43 Z2251 43),Z5972,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3318,(R Z7183 u16 16),Z3318,Z3318⟩⟩,⟨⟨Z724,Z4698,Z724,Z724⟩,⟨Z1614,(R Z5382 u84 84),Z1614,Z1614⟩,⟨(R Z2484 u128 128),Z6336,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3561,(R Z7368 u16 16),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,(R Z7739 u92 92),(R u65 Z31 65)⟩,⟨Z1114,Z5028,Z1114,Z1114⟩,⟨Z1955,(R Z5572 u87 87),Z1955,Z1955⟩,⟨(R u113 Z2720 113),Z6785,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z272,(R Z4216 u96 96),Z272,Z272⟩,⟨Z1352,(R Z5135 u78 78),Z1352,Z1352⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5740,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3067,Z6962,Z3067,Z3067⟩⟩,⟨⟨(R u43 Z519 43),Z4484,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1516,Z5262,Z1516,Z1516⟩,⟨(R u45 Z2305 45),(R Z6062 u92 92),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3373,Z7259,Z3373,Z3373⟩⟩,⟨⟨(R u72 Z812 72),(R Z4918 u78 78),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5420 u86 86) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2512 113),Z6426,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3615,Z7435,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4068 u87 87),Z7779,(R u65 Z65 65)⟩,⟨Z1257,(R Z5061 u78 78),Z1257,Z1257⟩,⟨Z1990,(R Z5610 u96 96),Z1990,Z1990⟩,⟨(R u120 Z2821 120),(R Z6843 u92 92),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R Z4268 u84 84),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1397,(R Z5158 u78 78),Z1397,Z1397⟩,⟨(R u43 Z2212 43),(R Z5769 u96 96),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3150 109),Z7012,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4556 u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u62 Z1537 62),Z5302,(R u62 Z1537 62),(R u62 Z1537 62)⟩,⟨(R u109 Z2325 109),Z6160,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3454,(R Z7305 u16 16),Z3454,Z3454⟩⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R Z4943 u84 84),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1780,(R (R Z5454 u86 86) u96 96),Z1780,Z1780⟩,⟨(R u49 Z2531 49),(R Z6542 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3675,Z7469,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4112,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1305,(R (R Z5087 u78 78) u84 84),Z1305,Z1305⟩,⟨Z2043,Z5654,Z2043,Z2043⟩,⟨(R u62 Z2959 62),Z6870,(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4338 u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1423,(R (R Z5193 u84 84) u86 86),Z1423,Z1423⟩,⟨(R u107 Z2234 107),Z5827,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3258 u128 128),Z7120,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u45 Z628 45),Z4612,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1579,(R Z5347 u84 84),Z1579,Z1579⟩,⟨(R u109 Z2357 109),(R Z6259 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3500,(R Z7330 u16 16),Z3500,Z3500⟩⟩,⟨⟨(R Z988 u87 87),(R Z4976 u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1849,(R Z5489 u86 86),Z1849,Z1849⟩,⟨(R u113 Z2602 113),Z6616,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3716,Z7535,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3793,(R Z7695 u92 92),(R u65 Z19 65)⟩,⟨(R (R Z1090 u86 86) u87 87),Z5009,(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨(R u45 Z1892 45),(R Z5539 u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2668,(R Z6748 u16 16),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z225 65),(R Z4166 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1325,(R Z5119 u78 78),Z1325,Z1325⟩,⟨Z2086,Z5699,Z2086,Z2086⟩,⟨(R u107 Z3031 107),(R Z6929 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z489,(R Z4430 u96 96),Z489,Z489⟩,⟨Z1490,Z5235,Z1490,Z1490⟩,⟨(R u107 Z2271 107),Z5994,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3324,(R Z7192 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R Z749 u16 16),Z4728,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1621 u96 96),(R Z5391 u84 84),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u49 Z2493 49),Z6366,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3574,(R Z7388 u16 16),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R Z7744 u92 92),(R u1 Z36 1)⟩,⟨Z1160,Z5037,Z1160,Z1160⟩,⟨Z1964,(R Z5580 u87 87),Z1964,Z1964⟩,⟨Z2734,Z6797,Z2734,Z2734⟩⟩,⟨⟨Z300,Z4224,Z300,Z300⟩,⟨(R Z1356 u92 92),(R Z5142 u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2175,(R Z5753 u96 96),Z2175,Z2175⟩,⟨(R Z3099 u128 128),Z6967,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u107 Z545 107),Z4504,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1522,(R Z5268 u96 96),Z1522,Z1522⟩,⟨(R u45 Z2311 45),Z6074,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3390,Z7272,Z3390,Z3390⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4924,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1754,(R (R Z5424 u86 86) u87 87),Z1754,Z1754⟩,⟨(R u113 Z2517 113),Z6438,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3620,(R Z7447 u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4082 u96 96),Z7788,(R u65 Z69 65)⟩,⟨Z1276,(R Z5066 u78 78),Z1276,Z1276⟩,⟨Z1994,(R Z5616 u96 96),Z1994,Z1994⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6850,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R u72 Z388 72),(R (R Z4276 u84 84) u96 96),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R Z1410 u92 92),(R Z5166 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2218 43),(R Z5776 u96 96),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u62 Z3165 62),(R Z7053 u16 16),(R u62 Z3165 62),(R u62 Z3165 62)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4564 u96 96),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1567 u86 86) u96 96) u126 126),(R (R Z5314 u84 84) u86 86),(R (R (R Z1567 u86 86) u96 96) u126 126),(R (R (R Z1567 u86 86) u96 96) u126 126)⟩,⟨Z2329,Z6198,Z2329,Z2329⟩,⟨Z3460,(R Z7312 u16 16),Z3460,Z3460⟩⟩,⟨⟨(R Z934 u86 86),(R Z4951 u84 84),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u43 Z1789 43),(R (R Z5465 u86 86) u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2551 113),(R Z6556 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3684,Z7492,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z141,(R Z4124 u78 78),Z141,Z141⟩,⟨Z1309,(R (R Z5097 u78 78) u86 86),Z1309,Z1309⟩,⟨Z2048,Z5662,Z2048,Z2048⟩,⟨Z2976,(R Z6885 u16 16),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z440 65),(R Z4346 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1427,(R Z5203 u84 84),Z1427,Z1427⟩,⟨(R u107 Z2238 107),Z5838,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3263,Z7138,Z3263,Z3263⟩⟩,⟨⟨(R u109 Z660 109),Z4628,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1583,(R Z5362 u84 84),Z1583,Z1583⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6272 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3517,(R Z7351 u16 16),Z3517,Z3517⟩⟩,⟨⟨Z997,Z4984,Z997,Z997⟩,⟨Z1858,(R Z5496 u86 86),Z1858,Z1858⟩,⟨(R u113 Z2613 113),Z6658,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3724,Z7579,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,Z7702,(R u65 Z23 65)⟩,⟨Z1100,(R Z5014 u96 96),Z1100,Z1100⟩,⟨(R u109 Z1925 109),(R (R Z5544 u87 87) u96 96),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2682 49),(R (R Z6769 u16 16) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4180 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1338,(R Z5124 u78 78),Z1338,Z1338⟩,⟨(R u72 Z2090 72),(R Z5709 u96 96),(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨(R u107 Z3041 107),(R Z6936 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z505,Z4457,Z505,Z505⟩,⟨Z1497,Z5242,Z1497,Z1497⟩,⟨(R u107 Z2275 107),Z6014,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3328,(R Z7238 u92 92),Z3328,Z3328⟩⟩,⟨⟨Z758,(R Z4908 u78 78),Z758,Z758⟩,⟨Z1626,(R Z5403 u84 84),Z1626,Z1626⟩,⟨(R u49 Z2502 49),Z6388,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3589,Z7403,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3876,(R Z7764 u92 92),(R u1 Z40 1)⟩,⟨Z1165,Z5044,Z1165,Z1165⟩,⟨Z1975,Z5590,Z1975,Z1975⟩,⟨(R (R Z2785 u86 86) u126 126),Z6809,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R Z323 u8 8),Z4234,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1361,(R (R Z5148 u78 78) u96 96),Z1361,Z1361⟩,⟨Z2179,(R Z5758 u96 96),Z2179,Z2179⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z6995 u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z554 107),Z4520,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1527,(R Z5272 u96 96),Z1527,Z1527⟩,⟨(R u109 Z2315 109),Z6092,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3432,(R Z7296 u16 16),Z3432,Z3432⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4931,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1769,(R (R Z5430 u86 86) u87 87),Z1769,Z1769⟩,⟨Z2522,Z6498,Z2522,Z2522⟩,⟨Z3637,Z7454,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z88,Z4088,Z7797,Z88⟩,⟨Z1283,(R Z5072 u78 78),Z1283,Z1283⟩,⟨Z2012,Z5633,Z2012,Z2012⟩,⟨(R (R u120 Z2887 120) u128 128),Z6854,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u88 (R u72 Z393 72) 88),(R Z4312 u84 84),(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨Z1415,(R Z5173 u78 78),Z1415,Z1415⟩,⟨(R u43 Z2225 43),(R Z5787 u96 96),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u62 Z3176 62),(R Z7064 u16 16),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4572 u96 96),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R (R (R Z1571 u78 78) u86 86) u96 96) u126 126),(R (R Z5322 u84 84) u86 86),(R (R (R (R Z1571 u78 78) u86 86) u96 96) u126 126),(R (R (R (R Z1571 u78 78) u86 86) u96 96) u126 126)⟩,⟨(R u45 Z2333 45),Z6226,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3465,(R Z7321 u16 16),Z3465,Z3465⟩⟩,⟨⟨Z959,(R Z4959 u86 86),Z959,Z959⟩,⟨(R u107 Z1827 107),(R (R Z5470 u86 86) u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2555 113),Z6582,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3691,(R Z7525 u92 92),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4138 u78 78),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1313,(R (R Z5103 u78 78) u87 87),Z1313,Z1313⟩,⟨Z2054,(R Z5666 u96 96),Z2054,Z2054⟩,⟨Z2988,(R Z6901 u16 16),Z2988,Z2988⟩⟩,⟨⟨Z463,(R Z4360 u86 86),Z463,Z463⟩,⟨Z1431,(R (R Z5212 u86 86) u96 96),Z1431,Z1431⟩,⟨Z2242,Z5854,Z2242,Z2242⟩,⟨(R u64 Z3270 64),Z7149,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z676,Z4652,Z676,Z676⟩,⟨Z1587,(R Z5372 u84 84),Z1587,Z1587⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6284 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3531,(R (R Z7358 u16 16) u92 92),Z3531,Z3531⟩⟩,⟨⟨Z1004,Z4990,Z1004,Z1004⟩,⟨Z1863,(R Z5507 u86 86),Z1863,Z1863⟩,⟨Z2626,Z6690,Z2626,Z2626⟩,⟨Z3738,Z7597,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3847,(R Z7735 u92 92),(R u65 Z27 65)⟩,⟨Z1104,(R Z5020 u96 96),Z1104,Z1104⟩,⟨Z1943,(R (R Z5550 u87 87) u96 96),Z1943,Z1943⟩,⟨(R u113 Z2712 113),(R Z6775 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z247,(R Z4192 u84 84),Z247,Z247⟩,⟨Z1342,(R Z5129 u78 78),Z1342,Z1342⟩,⟨(R u120 (R u72 Z2094 72) 120),(R Z5714 u96 96),(R u120 (R u72 Z2094 72) 120),(R u120 (R u72 Z2094 72) 120)⟩,⟨Z3047,Z6941,Z3047,Z3047⟩⟩,⟨⟨Z509,Z4472,Z509,Z509⟩,⟨Z1509,Z5253,Z1509,Z1509⟩,⟨(R u45 Z2297 45),Z6044,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3352,(R Z7251 u92 92),Z3352,Z3352⟩⟩,⟨⟨Z775,(R Z4913 u78 78),Z775,Z775⟩,⟨(R (R Z1646 u16 16) u24 24),(R Z5411 u84 84),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u113 Z2508 113),Z6416,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3596,Z7417,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,Z7774,(R u1 Z44 1)⟩,⟨(R Z1172 u24 24),Z5055,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1986,Z5603,Z1986,Z1986⟩,⟨(R u120 Z2815 120),Z6833,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u72 Z333 72),(R (R Z4254 u84 84) u86 86),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1375,(R (R Z5152 u78 78) u96 96),Z1375,Z1375⟩,⟨Z2204,(R Z5763 u96 96),Z2204,Z2204⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7003,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z559,Z4534,Z559,Z559⟩,⟨(R u62 Z1532 62),Z5286,(R u62 Z1532 62),(R u62 Z1532 62)⟩,⟨(R u109 Z2321 109),(R Z6132 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3437,(R Z7301 u16 16),Z3437,Z3437⟩⟩,⟨⟨Z894,(R (R Z4937 u84 84) u86 86),Z894,Z894⟩,⟨Z1773,(R Z5440 u86 86),Z1773,Z1773⟩,⟨(R u49 Z2526 49),Z6526,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3654,Z7458,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4096,Z7812,(R u65 Z115 65)⟩,⟨Z1293,(R (R (R Z5078 u78 78) u84 84) u96 96),Z1293,Z1293⟩,⟨Z2021,Z5642,Z2021,Z2021⟩,⟨(R u113 Z2937 113),Z6863,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R Z4330 u86 86) u96 96),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1419,(R Z5182 u78 78),Z1419,Z1419⟩,⟨(R u107 Z2229 107),Z5810,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3237,Z7086,Z3237,Z3237⟩⟩,⟨⟨(R Z616 u92 92),(R Z4588 u96 96),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1575,(R (R (R Z5330 u84 84) u87 87) u96 96),Z1575,Z1575⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6244 u16 16),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3493,(R Z7325 u16 16),Z3493,Z3493⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z4966 u87 87),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1840,(R Z5480 u86 86),Z1840,Z1840⟩,⟨Z2575,Z6593,Z2575,Z2575⟩,⟨Z3710,Z7531,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),(R Z4148 u78 78),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1317,(R (R Z5109 u78 78) u87 87),Z1317,Z1317⟩,⟨Z2077,Z5672,Z2077,Z2077⟩,⟨(R Z2995 u126 126),(R Z6919 u16 16),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z474,(R (R Z4382 u87 87) u96 96),Z474,Z474⟩,⟨Z1466,(R Z5222 u87 87),Z1466,Z1466⟩,⟨(R u43 Z2246 43),(R Z5890 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7177 u16 16),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R Z694 u16 16),Z4674,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1591,(R (R Z5376 u84 84) u96 96),Z1591,Z1591⟩,⟨(R Z2457 u16 16),Z6314,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3553,(R Z7364 u16 16),Z3553,Z3553⟩⟩,⟨⟨Z1042,Z4994,Z1042,Z1042⟩,⟨Z1879,(R Z5518 u87 87),Z1879,Z1879⟩,⟨(R Z2650 u56 56),(R Z6715 u16 16),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3758,Z7601,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,Z7623,(R u1 Z8 1)⟩,⟨Z1067,Z5003,Z1067,Z1067⟩,⟨Z1888,(R Z5529 u87 87),Z1888,Z1888⟩,⟨Z2662,Z6727,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z200 1),(R Z4160 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1322,(R Z5116 u78 78),Z1322,Z1322⟩,⟨(R u120 Z2083 120),Z5688,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u43 Z3009 43),(R Z6926 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z483,(R Z4412 u87 87),Z483,Z483⟩,⟨Z1487,(R Z5230 u87 87),Z1487,Z1487⟩,⟨(R u43 Z2252 43),Z5976,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3319,(R Z7184 u16 16),Z3319,Z3319⟩⟩,⟨⟨(R Z746 u16 16),Z4700,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1617,(R Z5383 u84 84),Z1617,Z1617⟩,⟨(R Z2485 u128 128),Z6340,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3566,(R Z7379 u16 16),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R Z7741 u92 92),(R u65 Z32 65)⟩,⟨Z1115,Z5030,Z1115,Z1115⟩,⟨Z1956,(R Z5574 u87 87),Z1956,Z1956⟩,⟨(R u113 Z2725 113),Z6786,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u72 Z277 72),Z4218,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1353,(R Z5137 u78 78),Z1353,Z1353⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5744,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u64 Z3070 64),Z6963,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u43 Z522 43),Z4488,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1517,Z5263,Z1517,Z1517⟩,⟨(R u45 Z2306 45),Z6066,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3375,Z7260,Z3375,Z3375⟩⟩,⟨⟨(R u72 Z821 72),(R Z4920 u78 78),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1731,(R (R (R Z5421 u86 86) u87 87) u96 96),Z1731,Z1731⟩,⟨(R u113 Z2513 113),Z6430,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3616,Z7442,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4074,Z7782,(R u65 Z66 65)⟩,⟨Z1266,(R (R Z5063 u78 78) u96 96),Z1266,Z1266⟩,⟨Z1991,(R Z5611 u96 96),Z1991,Z1991⟩,⟨(R Z2839 u87 87),(R Z6844 u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u72 Z384 72),(R Z4270 u84 84),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R Z1407 u92 92),(R Z5160 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2213 43),(R Z5771 u96 96),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u109 Z3151 109),Z7023,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4558 u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u62 Z1538 62),Z5304,(R u62 Z1538 62),(R u62 Z1538 62)⟩,⟨(R u109 Z2326 109),Z6182,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3455,(R Z7307 u16 16),Z3455,Z3455⟩⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R Z4946 u84 84),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1781,(R Z5459 u86 86),Z1781,Z1781⟩,⟨(R u49 Z2532 49),(R Z6545 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3680,Z7475,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4118,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1306,(R (R (R Z5088 u78 78) u86 86) u87 87),Z1306,Z1306⟩,⟨Z2044,Z5656,Z2044,Z2044⟩,⟨(R u62 Z2965 62),Z6871,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4340 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1424,(R (R Z5194 u84 84) u87 87),Z1424,Z1424⟩,⟨(R u107 Z2235 107),Z5829,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3260 u128 128),(R Z7128 u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u45 Z634 45),Z4620,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1580,(R (R Z5353 u84 84) u96 96),Z1580,Z1580⟩,⟨(R u109 Z2360 109),(R Z6260 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3503,(R (R Z7343 u16 16) u92 92),Z3503,Z3503⟩⟩,⟨⟨Z991,Z4979,Z991,Z991⟩,⟨Z1850,(R Z5491 u86 86),Z1850,Z1850⟩,⟨(R u113 Z2603 113),Z6630,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3718,Z7536,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3794,Z7697,(R u65 Z20 65)⟩,⟨(R (R Z1091 u86 86) u87 87),Z5011,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u45 Z1904 45),(R Z5541 u87 87),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u120 Z2671 120),Z6758,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4168 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1326,(R Z5120 u78 78),Z1326,Z1326⟩,⟨(R u120 Z2087 120),Z5701,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u107 Z3033 107),(R Z6930 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z495,(R Z4432 u96 96),Z495,Z495⟩,⟨Z1493,Z5236,Z1493,Z1493⟩,⟨(R u107 Z2272 107),Z5996,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3325,Z7193,Z3325,Z3325⟩⟩,⟨⟨Z750,(R Z4904 u78 78),Z750,Z750⟩,⟨(R (R Z1622 u87 87) u96 96),(R Z5394 u84 84),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u49 Z2494 49),Z6368,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3575,(R Z7390 u16 16),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,(R Z7748 u92 92),(R u1 Z37 1)⟩,⟨Z1161,Z5039,Z1161,Z1161⟩,⟨Z1965,(R Z5585 u87 87),Z1965,Z1965⟩,⟨(R u62 Z2754 62),Z6798,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z318,Z4228,Z318,Z318⟩,⟨(R Z1357 u92 92),(R Z5143 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2176,(R Z5754 u96 96),Z2176,Z2176⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z6992 u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z547 107),Z4512,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u62 Z1523 62),(R Z5269 u96 96),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u45 Z2312 45),Z6078,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3412,Z7281,Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4925,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1755,(R (R Z5425 u86 86) u87 87),Z1755,Z1755⟩,⟨(R u113 Z2518 113),Z6440,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3632,(R Z7449 u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4083 u96 96),Z7791,(R u65 Z70 65)⟩,⟨Z1278,(R Z5067 u78 78),Z1278,Z1278⟩,⟨Z1995,Z5622,Z1995,Z1995⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6851,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z4280 u84 84),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R Z1411 u92 92),(R Z5169 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2222 43),(R Z5778 u96 96),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u64 (R u62 Z3169 62) 64),(R Z7055 u16 16),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨Z592,(R Z4566 u96 96),Z592,Z592⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R Z5315 u84 84) u86 86),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u45 Z2330 45),Z6199,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3462,(R Z7314 u16 16),Z3462,Z3462⟩⟩,⟨⟨Z936,(R (R Z4952 u86 86) u87 87),Z936,Z936⟩,⟨(R u107 Z1815 107),(R (R Z5466 u86 86) u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2552 113),(R Z6562 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3686,Z7513,Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4126 u78 78) u84 84),Z161,Z161⟩,⟨Z1310,(R (R Z5099 u78 78) u86 86),Z1310,Z1310⟩,⟨Z2049,(R Z5663 u96 96),Z2049,Z2049⟩,⟨Z2982,Z6886,Z2982,Z2982⟩⟩,⟨⟨(R u65 Z446 65),(R Z4348 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1428,(R Z5205 u84 84),Z1428,Z1428⟩,⟨(R u107 Z2239 107),Z5840,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7140,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u109 Z663 109),Z4632,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1584,(R (R Z5363 u84 84) u96 96),Z1584,Z1584⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6276 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3521,(R (R Z7353 u16 16) u92 92),Z3521,Z3521⟩⟩,⟨⟨Z998,Z4985,Z998,Z998⟩,⟨Z1859,(R Z5498 u86 86),Z1859,Z1859⟩,⟨(R u113 Z2614 113),Z6674,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3733,(R Z7588 u92 92),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3825,Z7703,(R u65 Z24 65)⟩,⟨Z1101,(R Z5015 u96 96),Z1101,Z1101⟩,⟨(R u109 Z1930 109),(R (R Z5545 u87 87) u96 96),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2688 49),(R Z6770 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4186 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1339,(R Z5126 u78 78),Z1339,Z1339⟩,⟨(R u120 (R u72 Z2091 72) 120),(R Z5710 u96 96),(R u120 (R u72 Z2091 72) 120),(R u120 (R u72 Z2091 72) 120)⟩,⟨(R u107 Z3042 107),Z6937,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z506 u78 78),Z4459,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1503,Z5244,Z1503,Z1503⟩,⟨(R u107 Z2276 107),Z6034,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3337,Z7239,Z3337,Z3337⟩⟩,⟨⟨Z772,(R Z4909 u78 78),Z772,Z772⟩,⟨(R u64 Z1629 64),(R Z5405 u84 84),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2505 49),Z6406,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3591,Z7407,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,Z7769,(R u1 Z41 1)⟩,⟨Z1166,Z5046,Z1166,Z1166⟩,⟨Z1976,Z5593,Z1976,Z1976⟩,⟨Z2787,Z6811,Z2787,Z2787⟩⟩,⟨⟨(R u72 Z328 72),Z4236,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1362,(R (R Z5149 u78 78) u96 96),Z1362,Z1362⟩,⟨Z2201,(R Z5760 u96 96),Z2201,Z2201⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z6997 u92 92),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z556 107),Z4524,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u62 Z1528 62),(R Z5274 u96 96),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u109 Z2316 109),Z6094,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3433,(R (R Z7297 u16 16) u92 92),Z3433,Z3433⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4932,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1770,(R (R Z5433 u86 86) u96 96),Z1770,Z1770⟩,⟨(R u49 Z2523 49),Z6499,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3639,Z7455,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4090,Z7798,(R u1 Z89 1)⟩,⟨Z1284,(R (R (R Z5073 u78 78) u84 84) u86 86),Z1284,Z1284⟩,⟨Z2017,Z5635,Z2017,Z2017⟩,⟨(R u49 Z2902 49),Z6856,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z4318 u86 86),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1416,(R Z5175 u78 78),Z1416,Z1416⟩,⟨(R u107 Z2226 107),Z5791,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 Z3183 62),(R Z7066 u16 16),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z613,(R Z4578 u96 96),Z613,Z613⟩,⟨Z1572,(R (R Z5324 u84 84) u86 86),Z1572,Z1572⟩,⟨(R u45 Z2334 45),(R Z6234 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3467,(R (R Z7322 u16 16) u92 92),Z3467,Z3467⟩⟩,⟨⟨Z960,(R Z4961 u86 86),Z960,Z960⟩,⟨(R u107 Z1828 107),(R (R Z5472 u86 86) u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2556 113),Z6586,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3696,(R Z7526 u92 92),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z165,(R Z4142 u78 78),Z165,Z165⟩,⟨Z1314,(R (R Z5104 u78 78) u87 87),Z1314,Z1314⟩,⟨Z2060,(R Z5667 u96 96),Z2060,Z2060⟩,⟨Z2992,Z6908,Z2992,Z2992⟩⟩,⟨⟨Z466,(R Z4376 u87 87),Z466,Z466⟩,⟨Z1432,(R Z5214 u86 86),Z1432,Z1432⟩,⟨(R u43 Z2243 43),Z5856,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u64 Z3271 64),(R Z7173 u16 16),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨Z688,Z4656,Z688,Z688⟩,⟨Z1588,(R (R Z5373 u84 84) u96 96),Z1588,Z1588⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6296,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3539,(R (R Z7360 u16 16) u92 92),Z3539,Z3539⟩⟩,⟨⟨Z1005,Z4991,Z1005,Z1005⟩,⟨Z1864,(R Z5510 u87 87),Z1864,Z1864⟩,⟨Z2628,Z6692,Z2628,Z2628⟩,⟨Z3739,Z7598,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,(R Z7736 u92 92),(R u65 Z28 65)⟩,⟨Z1105,Z5021,Z1105,Z1105⟩,⟨Z1947,(R Z5552 u87 87),Z1947,Z1947⟩,⟨(R u113 Z2714 113),(R Z6777 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z256,Z4208,Z256,Z256⟩,⟨Z1343,(R Z5130 u78 78),Z1343,Z1343⟩,⟨(R u120 (R u72 Z2095 72) 120),(R Z5716 u96 96),(R u120 (R u72 Z2095 72) 120),(R u120 (R u72 Z2095 72) 120)⟩,⟨Z3052,Z6942,Z3052,Z3052⟩⟩,⟨⟨(R Z510 u78 78),(R Z4474 u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1513,Z5255,Z1513,Z1513⟩,⟨(R u45 Z2299 45),Z6046,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3357,(R Z7255 u92 92),Z3357,Z3357⟩⟩,⟨⟨Z776,(R Z4914 u78 78),Z776,Z776⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5416 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2509 113),Z6418,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3598,Z7418,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4050 u78 78),Z7776,(R u1 Z45 1)⟩,⟨(R Z1173 u24 24),(R (R Z5057 u78 78) u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1987,Z5605,Z1987,Z1987⟩,⟨(R u120 Z2816 120),(R Z6839 u92 92),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u72 Z335 72),(R (R Z4256 u84 84) u86 86),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1381,(R (R Z5154 u78 78) u96 96),Z1381,Z1381⟩,⟨Z2205,(R Z5765 u96 96),Z2205,Z2205⟩,⟨(R u109 Z3143 109),Z7004,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z565,Z4536,Z565,Z565⟩,⟨Z1533,Z5291,Z1533,Z1533⟩,⟨(R u109 Z2322 109),Z6136,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3439,(R Z7302 u16 16),Z3439,Z3439⟩⟩,⟨⟨Z906,(R Z4939 u84 84),Z906,Z906⟩,⟨Z1774,(R (R Z5444 u86 86) u96 96),Z1774,Z1774⟩,⟨(R u49 Z2528 49),(R Z6534 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3656,Z7459,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4102,Z7823,(R u65 Z117 65)⟩,⟨Z1301,(R (R Z5080 u78 78) u84 84),Z1301,Z1301⟩,⟨Z2022,Z5644,Z2022,Z2022⟩,⟨Z2942,Z6864,Z2942,Z2942⟩⟩,⟨⟨(R u88 (R u72 Z399 72) 88),(R (R Z4332 u86 86) u96 96),(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨Z1420,(R Z5184 u78 78),Z1420,Z1420⟩,⟨(R u107 Z2230 107),Z5815,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3250,Z7087,Z3250,Z3250⟩⟩,⟨⟨(R Z617 u92 92),Z4592,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1576,(R (R Z5335 u84 84) u87 87),Z1576,Z1576⟩,⟨(R u45 Z2338 45),(R (R Z6256 u16 16) u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3495,(R Z7326 u16 16),Z3495,Z3495⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z4968 u87 87),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1841,(R Z5481 u86 86),Z1841,Z1841⟩,⟨(R u49 Z2576 49),Z6594,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3712,Z7532,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z4150 u78 78) u96 96),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1318,(R (R Z5110 u78 78) u87 87),Z1318,Z1318⟩,⟨(R u120 Z2078 120),Z5675,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨Z2996,(R Z6921 u16 16),Z2996,Z2996⟩⟩,⟨⟨Z475,(R (R Z4384 u87 87) u96 96),Z475,Z475⟩,⟨Z1467,(R Z5223 u87 87),Z1467,Z1467⟩,⟨(R u43 Z2247 43),Z5954,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R (R Z7178 u16 16) u92 92),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4676,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1592,(R (R Z5377 u84 84) u96 96),Z1592,Z1592⟩,⟨Z2479,Z6316,Z2479,Z2479⟩,⟨Z3557,(R Z7365 u16 16),Z3557,Z3557⟩⟩,⟨⟨Z1044,Z4997,Z1044,Z1044⟩,⟨Z1884,(R Z5521 u87 87),Z1884,Z1884⟩,⟨(R Z2651 u56 56),Z6716,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3759,Z7602,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3773,(R Z7688 u92 92),(R u1 Z12 1)⟩,⟨Z1068,Z5006,Z1068,Z1068⟩,⟨Z1889,(R (R Z5532 u87 87) u96 96),Z1889,Z1889⟩,⟨(R u120 Z2665 120),Z6739,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4162 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1323,(R (R Z5117 u78 78) u96 96),Z1323,Z1323⟩,⟨(R u72 Z2084 72),Z5693,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R u43 Z3018 43),(R Z6927 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z484,(R Z4420 u87 87),Z484,Z484⟩,⟨Z1488,(R Z5232 u87 87),Z1488,Z1488⟩,⟨(R u107 Z2269 107),Z5978,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3321,(R Z7186 u16 16),Z3321,Z3321⟩⟩,⟨⟨(R Z747 u16 16),Z4706,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z5385 u84 84),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R Z2486 u128 128),Z6350,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3569,(R Z7381 u16 16),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,(R Z7742 u92 92),(R u65 Z34 65)⟩,⟨(R Z1119 u24 24),Z5033,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1959,(R Z5576 u87 87),Z1959,Z1959⟩,⟨(R u113 Z2726 113),Z6787,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u72 Z286 72),Z4220,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R Z1354 u92 92),(R (R Z5138 u78 78) u96 96),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5746,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3076,Z6965,Z3076,Z3076⟩⟩,⟨⟨(R u43 Z531 43),Z4494,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1519,Z5265,Z1519,Z1519⟩,⟨(R u45 Z2308 45),Z6068,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3384,Z7261,Z3384,Z3384⟩⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R Z4922 u86 86),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1742,(R (R Z5422 u86 86) u87 87),Z1742,Z1742⟩,⟨(R u113 Z2515 113),Z6434,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3618,(R Z7444 u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4080,Z7783,(R u65 Z67 65)⟩,⟨Z1267,(R Z5064 u78 78),Z1267,Z1267⟩,⟨Z1992,(R Z5612 u96 96),Z1992,Z1992⟩,⟨(R u120 (R u88 Z2870 88) 120),Z6848,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z4272 u84 84),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R Z1408 u92 92),(R Z5162 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2214 43),(R Z5773 u96 96),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u64 (R u62 Z3159 62) 64),Z7027,(R u64 (R u62 Z3159 62) 64),(R u64 (R u62 Z3159 62) 64)⟩⟩,⟨⟨Z589,(R Z4560 u96 96),Z589,Z589⟩,⟨(R u62 Z1539 62),Z5306,(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨(R u109 Z2327 109),Z6190,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3456,(R (R Z7310 u16 16) u92 92),Z3456,Z3456⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z4947 u84 84),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1782,(R Z5461 u86 86),Z1782,Z1782⟩,⟨(R u113 Z2549 113),(R Z6552 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3682,Z7479,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4120,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1307,(R (R (R Z5092 u78 78) u86 86) u96 96),Z1307,Z1307⟩,⟨Z2046,Z5658,Z2046,Z2046⟩,⟨Z2970,Z6872,Z2970,Z2970⟩⟩,⟨⟨(R u65 Z434 65),(R Z4342 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1425,(R Z5196 u84 84),Z1425,Z1425⟩,⟨(R u107 Z2236 107),Z5831,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3261 u128 128),(R Z7129 u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u109 Z657 109),Z4624,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1581,(R Z5358 u84 84),Z1581,Z1581⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z6264 u16 16),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3506,(R Z7344 u16 16),Z3506,Z3506⟩⟩,⟨⟨Z992,(R Z4981 u96 96),Z992,Z992⟩,⟨Z1853,(R Z5493 u86 86),Z1853,Z1853⟩,⟨(R u113 Z2604 113),Z6638,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3719,Z7537,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,Z7700,(R u65 Z21 65)⟩,⟨(R Z1093 u86 86),(R Z5012 u96 96),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u109 Z1918 109),(R (R Z5542 u87 87) u96 96),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2678 u84 84),(R Z6764 u16 16),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4170 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1327,(R Z5121 u78 78),Z1327,Z1327⟩,⟨(R u72 Z2088 72),Z5706,(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨(R u107 Z3035 107),Z6932,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z500,Z4450,Z500,Z500⟩,⟨Z1494,(R Z5237 u96 96),Z1494,Z1494⟩,⟨(R u107 Z2273 107),Z6008,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3326,Z7200,Z3326,Z3326⟩⟩,⟨⟨Z755,(R (R Z4906 u78 78) u86 86),Z755,Z755⟩,⟨(R (R Z1623 u87 87) u96 96),(R Z5398 u84 84),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u49 Z2496 49),Z6384,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3578,(R Z7393 u16 16),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R Z7750 u92 92),(R u1 Z38 1)⟩,⟨Z1162,Z5041,Z1162,Z1162⟩,⟨Z1967,Z5587,Z1967,Z1967⟩,⟨(R u120 Z2763 120),Z6800,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z320,Z4230,Z320,Z320⟩,⟨(R Z1359 u92 92),(R Z5145 u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2177,(R Z5755 u96 96),Z2177,Z2177⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z6993 u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4514 u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1525,(R Z5270 u96 96),Z1525,Z1525⟩,⟨(R u109 Z2313 109),Z6086,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3417,(R Z7293 u16 16),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4926,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1756,(R (R Z5426 u86 86) u87 87),Z1756,Z1756⟩,⟨(R u113 Z2519 113),Z6442,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3633,(R Z7451 u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4084 u96 96),Z7792,(R u65 Z71 65)⟩,⟨Z1279,(R Z5068 u78 78),Z1279,Z1279⟩,⟨Z1997,Z5626,Z1997,Z1997⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6852,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R u72 Z390 72),(R Z4296 u84 84),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1412,(R Z5171 u78 78),Z1412,Z1412⟩,⟨(R u43 Z2223 43),(R Z5780 u96 96),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u64 (R u62 Z3171 62) 64),(R (R Z7058 u16 16) u92 92),(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩,⟨⟨Z602,(R Z4568 u96 96),Z602,Z602⟩,⟨(R (R (R (R Z1569 u78 78) u86 86) u96 96) u126 126),(R (R (R Z5317 u84 84) u86 86) u96 96),(R (R (R (R Z1569 u78 78) u86 86) u96 96) u126 126),(R (R (R (R Z1569 u78 78) u86 86) u96 96) u126 126)⟩,⟨(R u45 Z2331 45),Z6206,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3463,(R Z7316 u16 16),Z3463,Z3463⟩⟩,⟨⟨Z941,(R Z4954 u86 86),Z941,Z941⟩,⟨(R u107 Z1818 107),(R (R Z5467 u86 86) u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2553 113),Z6572,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3688,(R Z7522 u92 92),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4130 u78 78) u86 86),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1311,(R (R Z5101 u78 78) u86 86),Z1311,Z1311⟩,⟨Z2050,(R Z5664 u96 96),Z2050,Z2050⟩,⟨Z2986,Z6892,Z2986,Z2986⟩⟩,⟨⟨Z455,(R Z4350 u86 86),Z455,Z455⟩,⟨Z1429,(R Z5207 u84 84),Z1429,Z1429⟩,⟨(R u107 Z2240 107),Z5844,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7141,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u109 Z664 109),Z4640,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1585,(R Z5368 u84 84),Z1585,Z1585⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6278 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3522,(R (R Z7356 u16 16) u92 92),Z3522,Z3522⟩⟩,⟨⟨Z999,Z4986,Z999,Z999⟩,⟨Z1861,(R Z5500 u86 86),Z1861,Z1861⟩,⟨(R u113 Z2616 113),Z6676,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3735,(R Z7592 u92 92),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R Z7733 u92 92),(R u65 Z25 65)⟩,⟨Z1102,(R Z5016 u96 96),Z1102,Z1102⟩,⟨(R u109 Z1931 109),(R (R Z5546 u87 87) u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2693 49),(R Z6773 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4188 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1340,(R Z5127 u78 78),Z1340,Z1340⟩,⟨(R u120 Z2092 120),(R Z5711 u96 96),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u107 Z3044 107),Z6938,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z507 u78 78),Z4468,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1506,Z5247,Z1506,Z1506⟩,⟨(R u107 Z2277 107),(R Z6040 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3339,Z7246,Z3339,Z3339⟩⟩,⟨⟨Z773,(R Z4910 u78 78),Z773,Z773⟩,⟨(R u64 Z1632 64),(R Z5407 u84 84),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2506 113),(R Z6410 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3593,(R Z7413 u92 92),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,Z7770,(R u1 Z42 1)⟩,⟨Z1167,Z5048,Z1167,Z1167⟩,⟨Z1979,Z5595,Z1979,Z1979⟩,⟨Z2807,Z6812,Z2807,Z2807⟩⟩,⟨⟨(R u72 Z330 72),Z4244,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1365,(R (R Z5150 u78 78) u96 96),Z1365,Z1365⟩,⟨Z2202,(R Z5761 u96 96),Z2202,Z2202⟩,⟨Z3105,Z7001,Z3105,Z3105⟩⟩,⟨⟨(R u107 Z557 107),Z4528,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u62 Z1529 62),(R Z5276 u96 96),(R u62 Z1529 62),(R u62 Z1529 62)⟩,⟨(R u109 Z2317 109),(R Z6108 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3434,(R Z7298 u16 16),Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4934,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1771,(R Z5435 u86 86),Z1771,Z1771⟩,⟨(R u49 Z2524 49),Z6506,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3641,Z7456,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4092,Z7799,(R u1 Z91 1)⟩,⟨Z1286,(R (R Z5076 u78 78) u84 84),Z1286,Z1286⟩,⟨Z2018,Z5638,Z2018,Z2018⟩,⟨(R u113 Z2924 113),Z6857,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),(R Z4320 u86 86),(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨Z1417,(R Z5177 u78 78),Z1417,Z1417⟩,⟨(R u107 Z2227 107),Z5795,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3211,Z7073,Z3211,Z3211⟩⟩,⟨⟨(R Z614 u92 92),(R Z4580 u96 96),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1573,(R (R Z5326 u84 84) u86 86),Z1573,Z1573⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6236 u16 16),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3488,(R Z7323 u16 16),Z3488,Z3488⟩⟩,⟨⟨Z962,(R Z4963 u86 86),Z962,Z962⟩,⟨Z1833,(R Z5476 u86 86),Z1833,Z1833⟩,⟨(R u113 Z2557 113),Z6588,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3707,(R Z7527 u92 92),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4144 u78 78),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1315,(R (R (R Z5105 u78 78) u87 87) u96 96),Z1315,Z1315⟩,⟨(R (R Z2072 u8 8) u56 56),(R Z5669 u96 96),(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,⟨(R Z2993 u126 126),(R Z6917 u16 16),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z471,(R Z4378 u87 87),Z471,Z471⟩,⟨Z1433,(R Z5217 u86 86),Z1433,Z1433⟩,⟨(R u43 Z2244 43),Z5861,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u64 Z3274 64),(R Z7174 u16 16),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4664,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1589,(R (R Z5374 u84 84) u96 96),Z1589,Z1589⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6298,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3540,(R Z7362 u16 16),Z3540,Z3540⟩⟩,⟨⟨Z1009,(R Z4992 u96 96),Z1009,Z1009⟩,⟨Z1875,(R (R Z5511 u87 87) u96 96),Z1875,Z1875⟩,⟨Z2648,Z6694,Z2648,Z2648⟩,⟨Z3741,Z7599,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3858,(R Z7737 u92 92),(R u65 Z29 65)⟩,⟨Z1112,Z5024,Z1112,Z1112⟩,⟨Z1949,(R Z5558 u87 87),Z1949,Z1949⟩,⟨(R u113 Z2718 113),Z6780,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z267,Z4212,Z267,Z267⟩,⟨Z1350,(R Z5132 u78 78),Z1350,Z1350⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5726,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u64 Z3063 64),Z6950,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4476 u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1514,Z5257,Z1514,Z1514⟩,⟨(R u45 Z2300 45),Z6050,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3359,Z7257,Z3359,Z3359⟩⟩,⟨⟨(R u72 Z808 72),(R Z4915 u78 78),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5418 u86 86) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2510 113),Z6420,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3613,Z7419,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4056,Z7777,(R u65 Z63 65)⟩,⟨Z1254,(R (R Z5059 u78 78) u87 87),Z1254,Z1254⟩,⟨Z1988,(R Z5608 u96 96),Z1988,Z1988⟩,⟨(R u120 Z2818 120),(R Z6840 u92 92),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4262 u84 84),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1382,(R (R Z5156 u78 78) u96 96),Z1382,Z1382⟩,⟨Z2206,(R Z5767 u96 96),Z2206,Z2206⟩,⟨(R u109 Z3145 109),Z7005,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z579,Z4544,Z579,Z579⟩,⟨(R u62 Z1534 62),Z5298,(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u109 Z2323 109),Z6140,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3451,(R Z7303 u16 16),Z3451,Z3451⟩⟩,⟨⟨Z907,(R Z4940 u84 84),Z907,Z907⟩,⟨Z1778,(R Z5449 u86 86),Z1778,Z1778⟩,⟨(R u49 Z2529 49),(R Z6536 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3671,Z7463,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4103,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1302,(R (R Z5083 u78 78) u84 84),Z1302,Z1302⟩,⟨Z2028,Z5646,Z2028,Z2028⟩,⟨Z2946,Z6865,Z2946,Z2946⟩⟩,⟨⟨(R u72 Z401 72),(R Z4334 u86 86),(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1421,(R Z5186 u78 78),Z1421,Z1421⟩,⟨(R u107 Z2232 107),Z5823,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3252,Z7098,Z3252,Z3252⟩⟩,⟨⟨Z618,Z4596,Z618,Z618⟩,⟨Z1577,(R (R Z5339 u84 84) u87 87),Z1577,Z1577⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6257 u16 16),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3496,(R Z7327 u16 16),Z3496,Z3496⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R Z4969 u87 87) u96 96),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1844,(R Z5485 u86 86),Z1844,Z1844⟩,⟨(R u49 Z2579 49),Z6595,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3713,Z7533,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R Z4152 u78 78) u96 96),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1319,(R (R Z5112 u78 78) u87 87),Z1319,Z1319⟩,⟨Z2080,Z5679,Z2080,Z2080⟩,⟨(R Z2997 u126 126),(R (R Z6922 u16 16) u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z477,(R Z4388 u87 87),Z477,Z477⟩,⟨Z1468,(R Z5224 u87 87),Z1468,Z1468⟩,⟨(R u43 Z2249 43),Z5956,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u64 Z3283 64),(R Z7179 u16 16),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z696,Z4684,Z696,Z696⟩,⟨Z1610,(R (R Z5379 u84 84) u96 96),Z1610,Z1610⟩,⟨(R Z2482 u128 128),Z6332,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3559,(R Z7366 u16 16),Z3559,Z3559⟩⟩,⟨⟨Z1045,Z4999,Z1045,Z1045⟩,⟨Z1885,(R (R Z5522 u87 87) u96 96),Z1885,Z1885⟩,⟨(R Z2653 u56 56),Z6722,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3760,Z7608,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3774,(R Z7691 u92 92),(R u1 Z18 1)⟩,⟨(R (R Z1089 u86 86) u87 87),Z5007,(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z1890,(R Z5537 u87 87),Z1890,Z1890⟩,⟨(R u120 Z2666 120),Z6742,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4164 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1324,(R Z5118 u78 78),Z1324,Z1324⟩,⟨(R u120 (R u72 Z2085 72) 120),Z5695,(R u120 (R u72 Z2085 72) 120),(R u120 (R u72 Z2085 72) 120)⟩,⟨(R u107 Z3028 107),(R Z6928 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z488,Z4428,Z488,Z488⟩,⟨Z1489,(R Z5234 u87 87),Z1489,Z1489⟩,⟨(R u107 Z2270 107),(R Z5992 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3322,Z7191,Z3322,Z3322⟩⟩,⟨⟨(R Z748 u16 16),Z4708,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1620 u87 87) u96 96),(R Z5387 u84 84),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u49 Z2490 49),(R Z6364 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3572,(R Z7384 u16 16),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z3866,(R Z7743 u92 92),Z35⟩,⟨Z1159,Z5035,Z1159,Z1159⟩,⟨Z1962,(R Z5578 u87 87),Z1962,Z1962⟩,⟨Z2731,Z6789,Z2731,Z2731⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4222,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1355 u92 92),(R Z5140 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2155,Z5751,Z2155,Z2155⟩,⟨Z3092,Z6966,Z3092,Z3092⟩⟩,⟨⟨(R u107 Z542 107),Z4496,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1521,Z5267,Z1521,Z1521⟩,⟨(R u45 Z2310 45),Z6072,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3388,Z7263,Z3388,Z3388⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4923 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1745,(R (R Z5423 u86 86) u87 87),Z1745,Z1745⟩,⟨(R u113 Z2516 113),Z6436,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3619,(R Z7445 u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4081 u96 96),Z7787,(R u65 Z68 65)⟩,⟨Z1275,(R Z5065 u78 78),Z1275,Z1275⟩,⟨Z1993,(R Z5614 u96 96),Z1993,Z1993⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6849,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R u88 (R u72 Z387 72) 88),(R (R Z4274 u84 84) u96 96),(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨(R Z1409 u92 92),(R Z5164 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2216 43),(R Z5774 u96 96),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u64 (R u62 Z3162 62) 64),(R Z7037 u16 16),(R u64 (R u62 Z3162 62) 64),(R u64 (R u62 Z3162 62) 64)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4562 u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1540,Z5311,Z1540,Z1540⟩,⟨(R u109 Z2328 109),(R Z6194 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3458,(R Z7311 u16 16),Z3458,Z3458⟩⟩,⟨⟨(R Z933 u84 84),(R Z4949 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1784,(R (R Z5464 u86 86) u96 96),Z1784,Z1784⟩,⟨(R u113 Z2550 113),(R Z6554 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3683,Z7484,Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z139,(R Z4122 u78 78),Z139,Z139⟩,⟨Z1308,(R (R Z5094 u78 78) u86 86),Z1308,Z1308⟩,⟨Z2047,Z5660,Z2047,Z2047⟩,⟨Z2975,Z6879,Z2975,Z2975⟩⟩,⟨⟨(R u65 Z437 65),(R Z4344 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1426,(R (R Z5198 u84 84) u96 96),Z1426,Z1426⟩,⟨(R u107 Z2237 107),Z5836,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3262 u128 128),(R Z7132 u92 92),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u109 Z659 109),Z4626,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1582,(R Z5360 u84 84),Z1582,Z1582⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6269 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3512,(R Z7348 u16 16),Z3512,Z3512⟩⟩,⟨⟨Z993,Z4982,Z993,Z993⟩,⟨Z1856,(R Z5494 u86 86),Z1856,Z1856⟩,⟨(R u113 Z2605 113),Z6646,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3721,Z7541,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,Z7701,(R u65 Z22 65)⟩,⟨(R Z1094 u87 87),(R Z5013 u96 96),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u109 Z1924 109),(R (R Z5543 u87 87) u96 96),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2681,(R Z6766 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z231 65),(R Z4172 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1330,(R Z5122 u78 78),Z1330,Z1330⟩,⟨(R u120 Z2089 120),(R Z5708 u96 96),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u107 Z3037 107),Z6933,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z501,Z4452,Z501,Z501⟩,⟨Z1495,Z5241,Z1495,Z1495⟩,⟨(R u107 Z2274 107),Z6012,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3327,Z7218,Z3327,Z3327⟩⟩,⟨⟨Z756,(R (R Z4907 u78 78) u87 87),Z756,Z756⟩,⟨(R Z1624 u87 87),(R Z5402 u84 84),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u49 Z2499 49),Z6386,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3581,Z7402,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R Z7755 u92 92),(R u1 Z39 1)⟩,⟨Z1164,Z5042,Z1164,Z1164⟩,⟨Z1969,(R Z5588 u96 96),Z1969,Z1969⟩,⟨(R u120 Z2772 120),Z6802,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z321 u8 8),Z4232,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1360,(R Z5147 u78 78),Z1360,Z1360⟩,⟨Z2178,(R Z5756 u96 96),Z2178,Z2178⟩,⟨(R Z3102 u92 92),(R Z6994 u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4516 u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u62 Z1526 62),(R Z5271 u96 96),(R u62 Z1526 62),(R u62 Z1526 62)⟩,⟨(R u109 Z2314 109),Z6088,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3418,(R Z7294 u16 16),Z3418,Z3418⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4927 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1768,(R (R Z5428 u86 86) u87 87),Z1768,Z1768⟩,⟨(R u113 Z2521 113),Z6497,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3635,Z7453,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z87,Z4086,Z7794,Z87⟩,⟨Z1281,(R Z5070 u78 78),Z1281,Z1281⟩,⟨Z2006,Z5629,Z2006,Z2006⟩,⟨(R u120 (R u88 Z2885 88) 120),Z6853,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R Z4304 u84 84),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1414,(R Z5172 u78 78),Z1414,Z1414⟩,⟨(R u43 Z2224 43),(R Z5782 u96 96),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u64 (R u62 Z3173 62) 64),(R Z7062 u16 16),(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩,⟨⟨Z604,(R Z4570 u96 96),Z604,Z604⟩,⟨(R (R (R Z1570 u78 78) u86 86) u126 126),(R (R Z5321 u84 84) u86 86),(R (R (R Z1570 u78 78) u86 86) u126 126),(R (R (R Z1570 u78 78) u86 86) u126 126)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6218,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3464,(R Z7318 u16 16),Z3464,Z3464⟩⟩,⟨⟨Z958,(R (R Z4956 u86 86) u96 96),Z958,Z958⟩,⟨(R u107 Z1819 107),(R (R Z5468 u86 86) u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2554 113),Z6574,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3690,(R Z7523 u92 92),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4132 u78 78) u86 86),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1312,(R (R Z5102 u78 78) u87 87),Z1312,Z1312⟩,⟨Z2051,(R Z5665 u96 96),Z2051,Z2051⟩,⟨Z2987,Z6897,Z2987,Z2987⟩⟩,⟨⟨Z459,(R Z4352 u86 86),Z459,Z459⟩,⟨Z1430,(R (R Z5208 u86 86) u87 87),Z1430,Z1430⟩,⟨(R u107 Z2241 107),Z5846,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7142,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R Z665 u78 78),Z4648,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1586,(R Z5370 u84 84),Z1586,Z1586⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6280 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3524,(R (R Z7357 u16 16) u92 92),Z3524,Z3524⟩⟩,⟨⟨Z1003,Z4988,Z1003,Z1003⟩,⟨Z1862,(R Z5502 u86 86),Z1862,Z1862⟩,⟨(R u113 Z2617 113),Z6682,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3737,(R Z7593 u92 92),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3842,(R Z7734 u92 92),(R u65 Z26 65)⟩,⟨Z1103,(R Z5018 u96 96),Z1103,Z1103⟩,⟨Z1939,(R (R Z5548 u87 87) u96 96),Z1939,Z1939⟩,⟨(R u49 Z2694 49),(R Z6774 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z244,(R Z4190 u84 84),Z244,Z244⟩,⟨Z1341,(R (R Z5128 u78 78) u96 96),Z1341,Z1341⟩,⟨(R u72 Z2093 72),(R Z5712 u96 96),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R u107 Z3045 107),Z6940,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z508 u78 78),Z4470,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1507,(R Z5248 u96 96),Z1507,Z1507⟩,⟨(R u107 Z2278 107),Z6042,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3351,(R Z7248 u92 92),Z3351,Z3351⟩⟩,⟨⟨Z774,(R (R Z4911 u78 78) u96 96),Z774,Z774⟩,⟨(R u64 Z1638 64),(R Z5409 u84 84),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2507 113),Z6414,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3595,Z7414,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3884,Z7772,(R u1 Z43 1)⟩,⟨Z1168,Z5050,Z1168,Z1168⟩,⟨Z1981,(R Z5598 u96 96),Z1981,Z1981⟩,⟨(R Z2810 u56 56),Z6814,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u72 Z331 72),Z4252,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1371,(R (R Z5151 u78 78) u96 96),Z1371,Z1371⟩,⟨Z2203,(R Z5762 u96 96),Z2203,Z2203⟩,⟨(R u62 (R u45 Z3108 45) 62),Z7002,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R u107 Z558 107),Z4532,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1531,Z5284,Z1531,Z1531⟩,⟨(R u109 Z2320 109),Z6118,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3436,(R Z7300 u16 16),Z3436,Z3436⟩⟩,⟨⟨Z883,Z4936,Z883,Z883⟩,⟨Z1772,(R Z5438 u86 86),Z1772,Z1772⟩,⟨(R u49 Z2525 49),Z6518,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3653,Z7457,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4094,Z7803,(R u1 Z100 1)⟩,⟨Z1287,(R (R Z5077 u78 78) u84 84),Z1287,Z1287⟩,⟨Z2020,Z5640,Z2020,Z2020⟩,⟨(R u113 Z2928 113),Z6858,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z397 72),(R Z4328 u86 86),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1418,(R Z5180 u78 78),Z1418,Z1418⟩,⟨(R u107 Z2228 107),Z5804,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u64 Z3218 64),Z7078,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4586 u96 96),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1574,(R (R Z5328 u84 84) u87 87),Z1574,Z1574⟩,⟨(R u45 Z2336 45),(R Z6242 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3489,(R Z7324 u16 16),Z3489,Z3489⟩⟩,⟨⟨Z982,(R Z4965 u86 86),Z982,Z982⟩,⟨Z1837,(R Z5478 u86 86),Z1837,Z1837⟩,⟨(R u113 Z2558 113),Z6592,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3708,(R Z7529 u92 92),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4146 u78 78),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1316,(R (R Z5108 u78 78) u87 87),Z1316,Z1316⟩,⟨(R (R Z2075 u8 8) u56 56),(R Z5671 u96 96),(R (R Z2075 u8 8) u56 56),(R (R Z2075 u8 8) u56 56)⟩,⟨(R Z2994 u126 126),(R Z6918 u16 16),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z472,(R Z4380 u87 87),Z472,Z472⟩,⟨Z1435,(R Z5219 u86 86),Z1435,Z1435⟩,⟨(R u43 Z2245 43),Z5867,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7175 u16 16),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4672,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1590,(R (R Z5375 u84 84) u96 96),Z1590,Z1590⟩,⟨Z2435,(R Z6312 u92 92),Z2435,Z2435⟩,⟨Z3542,(R Z7363 u16 16),Z3542,Z3542⟩⟩,⟨⟨(R Z1014 u24 24),Z4993,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1876,(R Z5516 u87 87),Z1876,Z1876⟩,⟨(R Z2649 u56 56),Z6696,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3756,Z7600,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3859,(R Z7738 u92 92),(R u65 Z30 65)⟩,⟨Z1113,Z5026,Z1113,Z1113⟩,⟨Z1950,(R Z5560 u87 87),Z1950,Z1950⟩,⟨(R u113 Z2719 113),Z6784,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4214 u96 96),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1351,(R Z5133 u78 78),Z1351,Z1351⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5738,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u64 Z3065 64),(R Z6961 u92 92),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z512,Z4480,Z512,Z512⟩,⟨Z1515,(R Z5258 u96 96),Z1515,Z1515⟩,⟨(R u45 Z2301 45),Z6058,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3372,Z7258,Z3372,Z3372⟩⟩,⟨⟨Z810,(R Z4916 u78 78),Z810,Z810⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5419 u86 86) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2511 113),Z6422,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3614,(R Z7434 u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4058 u84 84),Z7778,(R u65 Z64 65)⟩,⟨Z1255,(R Z5060 u78 78),Z1255,Z1255⟩,⟨Z1989,(R Z5609 u96 96),Z1989,Z1989⟩,⟨(R u120 Z2819 120),(R Z6842 u92 92),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u72 Z381 72),(R Z4266 u84 84),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1385,(R Z5157 u78 78),Z1385,Z1385⟩,⟨(R u43 Z2211 43),(R Z5768 u96 96),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u109 Z3147 109),Z7006,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4554 u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u62 Z1535 62),Z5300,(R u62 Z1535 62),(R u62 Z1535 62)⟩,⟨(R u109 Z2324 109),Z6154,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3452,(R Z7304 u16 16),Z3452,Z3452⟩⟩,⟨⟨Z929,(R (R Z4942 u84 84) u96 96),Z929,Z929⟩,⟨Z1779,(R Z5453 u86 86),Z1779,Z1779⟩,⟨(R u49 Z2530 49),(R Z6538 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3672,Z7464,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4104,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1304,(R (R Z5085 u78 78) u84 84),Z1304,Z1304⟩,⟨Z2041,(R Z5653 u96 96),Z2041,Z2041⟩,⟨(R u62 Z2958 62),Z6869,(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨Z406,(R Z4336 u86 86),Z406,Z406⟩,⟨Z1422,(R Z5191 u78 78),Z1422,Z1422⟩,⟨(R u107 Z2233 107),Z5825,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3255,Z7119,Z3255,Z3255⟩⟩,⟨⟨(R u45 Z622 45),Z4604,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1578,(R (R Z5342 u84 84) u96 96),Z1578,Z1578⟩,⟨(R u109 Z2356 109),(R Z6258 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3498,(R Z7328 u16 16),Z3498,Z3498⟩⟩,⟨⟨(R Z986 u84 84),(R Z4974 u87 87),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1847,(R Z5487 u86 86),Z1847,Z1847⟩,⟨(R u49 Z2588 49),Z6596,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3715,Z7534,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4154 u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1320,(R (R Z5114 u78 78) u87 87),Z1320,Z1320⟩,⟨(R u120 Z2081 120),Z5681,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R Z2998 u126 126),(R Z6923 u16 16),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z478,(R Z4392 u87 87),Z478,Z478⟩,⟨Z1471,(R (R Z5225 u87 87) u96 96),Z1471,Z1471⟩,⟨(R u43 Z2250 43),(R Z5968 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3317,(R Z7182 u16 16),Z3317,Z3317⟩⟩,⟨⟨(R Z697 u16 16),Z4692,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1611,(R (R Z5381 u84 84) u96 96),Z1611,Z1611⟩,⟨Z2483,Z6334,Z2483,Z2483⟩,⟨Z3560,(R Z7367 u16 16),Z3560,Z3560⟩⟩,⟨⟨Z1063,Z5001,Z1063,Z1063⟩,⟨Z1886,(R Z5526 u87 87),Z1886,Z1886⟩,⟨(R Z2654 u56 56),Z6724,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3761,Z7613,Z3761,Z3761⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28017 ok28017)
