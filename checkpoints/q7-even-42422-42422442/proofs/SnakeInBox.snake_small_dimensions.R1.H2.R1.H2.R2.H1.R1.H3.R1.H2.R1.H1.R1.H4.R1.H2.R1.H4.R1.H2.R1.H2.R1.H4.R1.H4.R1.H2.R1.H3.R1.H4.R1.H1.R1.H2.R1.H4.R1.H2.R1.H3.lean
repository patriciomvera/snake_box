import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s40566 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490079) (lf 140747018305550) (lf 57349)) (node (lf 102815948431499) (lf 109964249989192) (lf 140751447654460) (lf 102815948431499)) (node (lf 57729796874311) (lf 9371810775139363586092) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676933) (lf 1144026463994839116) (lf 15906676933) (lf 15906676933))) (node (node (lf 5033517067) (lf 3490133) (lf 8707628904894762926116) (lf 5033517067)) (node (lf 1450033) (lf 7084324430306089467934) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132676) (lf 7527172397661583638574) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930605) (lf 122606552842276) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12282224791) (lf 756694358199435294) (lf 936839987327369254) (lf 12282224791)) (node (lf 31339772796967) (lf 954849990474891294) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632852) (lf 8855392018564662329398) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 140751649931332) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 100617059360903) (lf 954870335063883822) (lf 1071953475719888944) (lf 100617059360903)) (node (lf 12953510047) (lf 8855355982071061905448) (lf 12953510047) (lf 12953510047)) (node (lf 2056347) (lf 918839885153534016) (lf 2056347) (lf 2056347)) (node (lf 13872496543863466164312) (lf 8707691939896383438856) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1597587) (lf 3326251) (lf 9002749779680795328532) (lf 1597587)) (node (lf 59926672416805) (lf 954876383787122766) (lf 9003074065242245660740) (lf 59926672416805)) (node (lf 114912455614601) (lf 7822347323339725979692) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577847527) (lf 1008922873085821012) (lf 16577847527) (lf 16577847527))) (node (node (lf 3154370575) (lf 3539297) (lf 8781451909986754379812) (lf 3154370575)) (node (lf 97318524526761) (lf 6863008537417445982238) (lf 97318524526761) (lf 97318524526761)) (node (lf 8781650092566125265038) (lf 927837189072076846) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8855504637150434525356) (lf 950360687853895722) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3959676955) (lf 1008913529518686238) (lf 7674638261661448142890) (lf 3959676955)) (node (lf 16577388723) (lf 7379472340983537303592) (lf 16577388723) (lf 16577388723)) (node (lf 2023641) (lf 7822284280641524072506) (lf 2023641) (lf 2023641)) (node (lf 141303419314385) (lf 639585917903945736) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 31338833174537) (lf 927848737836482614) (lf 1153049059767681072) (lf 31338833174537)) (node (lf 1144019870952112302) (lf 9371954888128416448552) (lf 1144019870952112302) (lf 1144019870952112302)) (node (lf 778319) (lf 1008911877969543232) (lf 778319) (lf 778319)) (node (lf 1144052310303654074) (lf 8707800026287440527368) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 13221666949) (lf 3522875) (lf 801722101559345172) (lf 13221666949)) (node (lf 26941189349415) (lf 123158389522528) (lf 1153052362060709992) (lf 26941189349415)) (node (lf 8560262142083443769480) (lf 1080958476891324460) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751488355205487591464) (lf 1144046255204171888) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 3288457225) (lf 3211631) (lf 7674728330355460833316) (lf 3288457225)) (node (lf 3959873587) (lf 837756400163045406) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192781) (lf 7084387493895012302902) (lf 62128917192781) (lf 62128917192781)) (node (lf 110621361574202983892762670) (lf 950373882396278832) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 999886538786652302) (lf 1080971124227833896) (lf 1062942977796046890) (lf 999886538786652302)) (node (lf 12416639145) (lf 7084369471799921393704) (lf 12416639145) (lf 12416639145)) (node (lf 6510288969) (lf 918836586618650682) (lf 6510288969) (lf 6510288969)) (node (lf 16577880243) (lf 8560027915313891016712) (lf 16577880243) (lf 16577880243))) (node (node (lf 128104447402149) (lf 1080971125435793466) (lf 9003056040948131495986) (lf 128104447402149)) (node (lf 1614019) (lf 783720901215895596) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 8265096218100487585864) (lf 876647) (lf 876647)) (node (lf 17249067259) (lf 6493992582353198022670) (lf 17249067259) (lf 17249067259)))) (node (node (node (lf 11208417415) (lf 3457353) (lf 1153029266679037972) (lf 11208417415)) (node (lf 97318524477583) (lf 6420223629252828135454) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249052440094493458500) (lf 7600896323561772761134) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7449976939) (lf 950352989393338382) (lf 7449976939) (lf 7449976939))) (node (node (lf 1243039678052057092) (lf 3187075) (lf 765703200144965670) (lf 1243039678052057092)) (node (lf 7852236851) (lf 900806794946347038) (lf 7852236851) (lf 7852236851)) (node (lf 132506252353737) (lf 8265042165009354391606) (lf 132506252353737) (lf 132506252353737)) (node (lf 9372022478413690945710) (lf 1098994319904112696) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 95119098552453) (lf 954870334929666092) (lf 9003083058147849257002) (lf 95119098552453)) (node (lf 1126002723126591642) (lf 7600923341861002149928) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 614427) (lf 9372026955618059157562) (lf 614427) (lf 614427)) (node (lf 16443539668) (lf 8707628889501600137224) (lf 16443539668) (lf 16443539668))) (node (node (lf 128105521160329) (lf 1080971125838446656) (lf 1153049060304551992) (lf 128105521160329)) (node (lf 8412670172896167502018) (lf 7527109346167288709164) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1597603) (lf 8265069198701746569292) (lf 1597603) (lf 1597603)) (node (lf 3187075) (lf 6789194530728616263694) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 8781587005880947834894) (lf 1106053)) (node (lf 8633913991695816810658) (lf 927853686511222860) (lf 140753058463804) (lf 8633913991695816810658)) (node (lf 57730333745221) (lf 8265042159511796252716) (lf 57730333745221) (lf 57730333745221)) (node (lf 15369543845) (lf 954876378753957966) (lf 15369543845) (lf 15369543845))) (node (node (lf 1663115) (lf 3424599) (lf 6567833613938326896676) (lf 1663115)) (node (lf 3288719401) (lf 7822194193255813709854) (lf 3288719401) (lf 3288719401)) (node (lf 100949364644900102929465414) (lf 8855337970971087274030) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110016382146554406048989228) (lf 1062972118612672548) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12416376969) (lf 878297595452440606) (lf 1098969576328626214) (lf 12416376969)) (node (lf 11437233557518980268054) (lf 1008893186003435550) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 8117540287063797563540) (lf 8855446061760190873654) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419363561) (lf 1099005866588143720) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 8486322024707362447522) (lf 1008913530592428078) (lf 8560172052492199690288) (lf 8486322024707362447522)) (node (lf 17114341535) (lf 8265069178910537269288) (lf 17114341535) (lf 17114341535)) (node (lf 6510321741) (lf 8265069192104676802624) (lf 6510321741) (lf 6510321741)) (node (lf 13872496542763149099064) (lf 882780298319200264) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 4630585349) (lf 3211569) (lf 6567806583544469602324) (lf 4630585349)) (node (lf 97318390292645) (lf 113262784905294) (lf 1153055658179723332) (lf 97318390292645)) (node (lf 114912455598217) (lf 927836089560449068) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266164902) (lf 9372026969911710318676) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113810124955787) (lf 3342691) (lf 8560118002699601379364) (lf 113810124955787)) (node (lf 132503030849705) (lf 7600878300367170224158) (lf 132503030849705) (lf 132503030849705)) (node (lf 53331750412365) (lf 954858786836348974) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 1044951123436044330) (lf 1957999) (lf 1957999))) (node (node (lf 1269899) (lf 89620801880094) (lf 9002803834970951778346) (lf 1269899)) (node (lf 1515577) (lf 8264916056523206393896) (lf 1515577) (lf 1515577)) (node (lf 1728663) (lf 864793391358541882) (lf 1728663) (lf 1728663)) (node (lf 9445818464107210014928) (lf 1152999579059339272) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 26940786647049) (lf 1080971125167358006) (lf 1153052358302613552) (lf 26940786647049)) (node (lf 1144016572148727966) (lf 92367299215400) (lf 1144016572148727966) (lf 1144016572148727966)) (node (lf 1827023) (lf 9372026958916594040896) (lf 1827023) (lf 1827023)) (node (lf 14020088513050675347516) (lf 8707908112678497615880) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1543577607) (lf 3440961) (lf 828743699323617300) (lf 1543577607)) (node (lf 61026184060967) (lf 1144037463741677664) (lf 1153055660998295662) (lf 61026184060967)) (node (lf 5167996939) (lf 1144008871808827436) (lf 5167996939) (lf 5167996939)) (node (lf 128108608430249) (lf 950352988990685192) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5436219407) (lf 3441009) (lf 9002947946860493013028) (lf 5436219407)) (node (lf 133602945163411) (lf 7527136360068471586846) (lf 133602945163411) (lf 133602945163411)) (node (lf 6510223433) (lf 837769594571014198) (lf 6510223433) (lf 6510223433)) (node (lf 132507192058063) (lf 1062965522348212272) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 794689) (lf 878297596391964716) (lf 7674728333653995716650) (lf 794689)) (node (lf 33539064487979) (lf 819747499211669544) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564368585) (lf 927843786141843514) (lf 14564368585) (lf 14564368585)) (node (lf 66528306159701) (lf 6789149491433807593480) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 101716168335497) (lf 1144021520219095098) (lf 882806686598266936) (lf 101716168335497)) (node (lf 46734412161093) (lf 7084369473998944649260) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 9371900862525073948744) (lf 1990885) (lf 1990885)) (node (lf 17114783983) (lf 9002749776382260445198) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 4899282953) (lf 3440973) (lf 1153051256911921172) (lf 4899282953)) (node (lf 131403519221903) (lf 7379454321087469649950) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082885) (lf 837765196256067630) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960235) (lf 950373880114577422) (lf 16040960235) (lf 16040960235))) (node (node (lf 1745045) (lf 3416479) (lf 792724797909237798) (lf 1745045)) (node (lf 4094107685) (lf 8265060166213724373022) (lf 4094107685) (lf 4094107685)) (node (lf 1080987069898670280) (lf 9371846809433940754486) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946225) (lf 127557509644348) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 8412490009117514285188) (lf 1080971124496269356) (lf 9002812845468741419056) (lf 8412490009117514285188)) (node (lf 4094124077) (lf 864783495485456424) (lf 4094124077) (lf 4094124077)) (node (lf 1810643) (lf 7527172407557188288576) (lf 1810643) (lf 1810643)) (node (lf 8523800691) (lf 7231916385199915925512) (lf 8523800691) (lf 8523800691))) (node (node (lf 8560118005452542083208) (lf 107215269625920) (lf 1153052358839484472) (lf 8560118005452542083208)) (node (lf 8412670172895966150788) (lf 8855274919476792344620) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 8855392030659290234956) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 8781442890692871716878) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 8781713106670514438158) (lf 1597573)) (node (lf 1417261) (lf 1008918479804039244) (lf 1099009158747635772) (lf 1417261)) (node (lf 99135754527527676485877828) (lf 9371846803936382615596) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274535) (lf 1008919574550937678) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624500363) (lf 3440987) (lf 7674638258362913259556) (lf 13624500363)) (node (lf 7583703087) (lf 774706005648179230) (lf 7583703087) (lf 7583703087)) (node (lf 114912858300615) (lf 7822338317239982850094) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507057873069) (lf 950352991003951142) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14564139145) (lf 864780749256523806) (lf 1153049059096592422) (lf 14564139145)) (node (lf 12416639155) (lf 1080950780309930014) (lf 12416639155) (lf 12416639155)) (node (lf 729111) (lf 1080963974181027894) (lf 729111) (lf 729111)) (node (lf 141303419363505) (lf 1099008066416705644) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1384489) (lf 107214061666350) (lf 8560226095687728234544) (lf 1384489)) (node (lf 12550791327) (lf 8265096200508301541416) (lf 12550791327) (lf 12550791327)) (node (lf 8389369933) (lf 9371873836529263165504) (lf 8389369933) (lf 8389369933)) (node (lf 8389615675) (lf 1071931485487333384) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1122437) (lf 3359031) (lf 6567833605142233874452) (lf 1122437)) (node (lf 130303739125925) (lf 1080980471888609364) (lf 8781713142954398154832) (lf 130303739125925)) (node (lf 128107668971721) (lf 954857687056285740) (lf 128107668971721) (lf 128107668971721)) (node (lf 66528037642313) (lf 1080987063925211232) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113811198697607) (lf 3309929) (lf 1153022670682914852) (lf 113811198697607)) (node (lf 132504104607917) (lf 819742001653530654) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843434569) (lf 1008901982364893230) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574767) (lf 1099000916034355242) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12550660251) (lf 878296496611885096) (lf 828755793951522858) (lf 12550660251)) (node (lf 66524816023607) (lf 9371720700947792756776) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023623) (lf 8265042167208377647162) (lf 2023623) (lf 2023623)) (node (lf 9445818464106941382832) (lf 1153002877594271752) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 57727112224777) (lf 107214598537270) (lf 8707691962986127622194) (lf 57727112224777)) (node (lf 4362575921) (lf 6862972516317008347180) (lf 4362575921) (lf 4362575921)) (node (lf 12986944728738600517712) (lf 7600977402648716738632) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2089087) (lf 1153051256106614792) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617434119) (lf 3178821) (lf 882786895388966932) (lf 2617434119)) (node (lf 61026049810447) (lf 131954482577520) (lf 61026049810447) (lf 61026049810447)) (node (lf 15772278987) (lf 8264961095818015064110) (lf 15772278987) (lf 15772278987)) (node (lf 132506789159081) (lf 1004403881100640264) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 663601) (lf 3391859) (lf 1153049058962374692) (lf 663601)) (node (lf 1089973376418857106) (lf 8855301933377975222302) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123709085573325) (lf 7600923349557583544374) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507191861423) (lf 1099000916437008432) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 352291) (lf 878307491996762156) (lf 8560226092389193351210) (lf 352291)) (node (lf 11585104750433446215706) (lf 7822257249148155150376) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1777865) (lf 954865383906115642) (lf 1777865) (lf 1777865)) (node (lf 8389599349) (lf 9002758780282980319240) (lf 8389599349) (lf 8389599349))) (node (node (lf 97318121808009) (lf 918841539252813888) (lf 1071957873766400056) (lf 97318121808009)) (node (lf 117111747322053) (lf 7822239236948668891180) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990887) (lf 9371954905720602493000) (lf 1990887) (lf 1990887)) (node (lf 141304358772929) (lf 9002758783581515202574) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 110512261111943) (lf 3408207) (lf 747687702123823140) (lf 110512261111943)) (node (lf 11745452175) (lf 8264898036627138740254) (lf 11745452175) (lf 11745452175)) (node (lf 121510062301381) (lf 7527136368864564609070) (lf 121510062301381) (lf 121510062301381)) (node (lf 16846282987) (lf 950356288330924052) (lf 16846282987) (lf 16846282987))) (node (node (lf 3691241495) (lf 3539325) (lf 1153018272770555942) (lf 3691241495)) (node (lf 7852204069) (lf 9371864810638310735902) (lf 7852204069) (lf 7852204069)) (node (lf 1728707) (lf 918834387595395126) (lf 1728707) (lf 1728707)) (node (lf 62129722695761) (lf 129757338239036) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 30239724216359) (lf 107213927448620) (lf 8560118009296671146032) (lf 30239724216359)) (node (lf 8389140541) (lf 7822320299542938452008) (lf 8389140541) (lf 8389140541)) (node (lf 1827019) (lf 8855337980866691924032) (lf 1827019) (lf 1827019)) (node (lf 16577880247) (lf 9002803816279254106120) (lf 16577880247) (lf 16577880247))) (node (node (lf 32438747504683) (lf 1144021520621748288) (lf 1062957271447273532) (lf 32438747504683)) (node (lf 15503794375) (lf 7379562415175108132908) (lf 15503794375) (lf 15503794375)) (node (lf 7315693605) (lf 8855446073854818779212) (lf 7315693605) (lf 7315693605)) (node (lf 3326217) (lf 9002839848374808018958) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597575) (lf 3326247) (lf 6493992585651732906004) (lf 1597575)) (node (lf 33538124898341) (lf 112161125793868) (lf 9002947964452679057476) (lf 33538124898341)) (node (lf 114912455614661) (lf 8855355984270085161004) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040927463) (lf 113258020143182) (lf 16040927463) (lf 16040927463))) (node (node (lf 1679493) (lf 3440993) (lf 9002803831672416895012) (lf 1679493)) (node (lf 4362477609) (lf 8264925058224903012382) (lf 4362477609) (lf 4362477609)) (node (lf 131405666967695) (lf 9371864819434403758126) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057627309) (lf 1044957720237375526) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 972878684649324680) (lf 918841536971112478) (lf 6567833617236861780010) (lf 972878684649324680)) (node (lf 101717107859607) (lf 1144001175227432990) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038938879508502) (lf 1144014369366966326) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507057856689) (lf 140753864745076) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 57727112241189) (lf 864791194952532022) (lf 1153035865627951152) (lf 57727112241189)) (node (lf 17114259631) (lf 9371900844932887904296) (lf 17114259631) (lf 17114259631)) (node (lf 14832804045) (lf 954868682440998976) (lf 14832804045) (lf 14832804045)) (node (lf 17114816747) (lf 8707745983091911983112) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1220741) (lf 3522871) (lf 8707655917696434176020) (lf 1220741)) (node (lf 15906250925) (lf 116561319788628) (lf 8781713156148537688168) (lf 15906250925)) (node (lf 8560262142083443769540) (lf 1008900882584829996) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205487820872) (lf 1144037459111116896) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 927837190347636870) (lf 3244397) (lf 1062939679261163556) (lf 927837190347636870)) (node (lf 1080969475564880044) (lf 7527109338470707314718) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 7583965263) (lf 9372026949020989390894) (lf 7583965263) (lf 7583965263)) (node (lf 110621361578709332567834670) (lf 1004403883784994864) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1302559) (lf 927848736896958504) (lf 1153022671085568042) (lf 1302559)) (node (lf 8120639529) (lf 8264925063722461151272) (lf 8120639529) (lf 8120639529)) (node (lf 1777753) (lf 7600977394952135344186) (lf 1777753) (lf 1777753)) (node (lf 16577896691) (lf 6789140484234552836104) (lf 16577896691) (lf 16577896691))) (node (node (lf 57728185999369) (lf 927848738104918074) (lf 1062947375842558002) (lf 57728185999369)) (node (lf 17248559289) (lf 7600842279266732589100) (lf 17248559289) (lf 17248559289)) (node (lf 1153045214564942040) (lf 918844283200045128) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1720444884563640414) (lf 6272559595874242691086) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 13355786375) (lf 3342661) (lf 1071938082557100052) (lf 13355786375)) (node (lf 11879702699) (lf 13087244408) (lf 11879702699) (lf 11879702699)) (node (lf 59928551710789) (lf 9371765740242601426990) (lf 59928551710789) (lf 59928551710789)) (node (lf 1049465172316979368) (lf 1098994316682887176) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12013723795) (lf 3424633) (lf 1153052357497307172) (lf 12013723795)) (node (lf 3825623061) (lf 7527172388865490616350) (lf 3825623061) (lf 3825623061)) (node (lf 132506252353743) (lf 864791192066850870) (lf 132506252353743) (lf 132506252353743)) (node (lf 9372026984762366017710) (lf 140752455090226) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1400995) (lf 918841537910636588) (lf 1153049059365027882) (lf 1400995)) (node (lf 12550758555) (lf 837761897989619752) (lf 12550758555) (lf 12550758555)) (node (lf 680011) (lf 1008908579434659898) (lf 680011) (lf 680011)) (node (lf 16443654372) (lf 765686707470549000) (lf 16443654372) (lf 16443654372))) (node (node (lf 128104447385737) (lf 954870336271843392) (lf 1153029269094957112) (lf 128104447385737)) (node (lf 117111478853765) (lf 819749698503360556) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925315) (lf 109959485259848) (lf 1925315) (lf 1925315)) (node (lf 141304291655872) (lf 7674611224670521081870) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 13490266249) (lf 3375445) (lf 6789167521225479897124) (lf 13490266249)) (node (lf 16040452263) (lf 9371702681051725103134) (lf 16040452263) (lf 16040452263)) (node (lf 15906513101) (lf 8855301942174068244526) (lf 15906513101) (lf 15906513101)) (node (lf 15772246187) (lf 950356289404665892) (lf 15772246187) (lf 15772246187))) (node (node (lf 1499287) (lf 3441023) (lf 8707691956389057855526) (lf 1499287)) (node (lf 7852236821) (lf 927828392710619166) (lf 7852236821) (lf 7852236821)) (node (lf 48933972254741) (lf 8265069186607118663734) (lf 48933972254741) (lf 48933972254741)) (node (lf 13577312605488510992464) (lf 17181597756) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 88859811120682653817520134) (lf 900827139535339566) (lf 882802288551755824) (lf 88859811120682653817520134)) (node (lf 12953542831) (lf 9371846801737359360040) (lf 12953542831) (lf 12953542831)) (node (lf 2056403) (lf 7600977398250670227520) (lf 2056403) (lf 2056403)) (node (lf 1144050111280365750) (lf 828737102253850632) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 90068884532267569981440010) (lf 954873085252239432) (lf 1044949469739221052) (lf 90068884532267569981440010)) (node (lf 8486430125394151096454) (lf 8265006130714777223212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443580645) (lf 1080976068808933452) (lf 16443580645) (lf 16443580645)) (node (lf 3359007) (lf 1044913185855340558) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 90119) (lf 3522847) (lf 7674728318260832927758) (lf 90119)) (node (lf 129205167038635) (lf 109962102538312) (lf 1062977062656868412) (lf 129205167038635)) (node (lf 57729259986953) (lf 7527172396562072010796) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676901) (lf 1144026463994871884) (lf 15906676901) (lf 15906676901))) (node (node (lf 1171595) (lf 3539285) (lf 8781415881189735350308) (lf 1171595)) (node (lf 35737416622125) (lf 7379472335485979164702) (lf 35737416622125) (lf 35737416622125)) (node (lf 1695823) (lf 7600959373956556062766) (lf 1695823) (lf 1695823)) (node (lf 62129722466349) (lf 1004417077119418404) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12282159239) (lf 878294296917508126) (lf 1044926379994873894) (lf 12282159239)) (node (lf 31339772698647) (lf 954849990743326750) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704738771093) (lf 954863184614424630) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419363565) (lf 140752455237700) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 127005875364007) (lf 1008901980485435427) (lf 1098975073886765104) (lf 127005875364007)) (node (lf 17114341559) (lf 918826691014000680) (lf 17114341559) (lf 17114341559)) (node (lf 9224371956932425629850) (lf 918839885421969472) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13872496543863466164280) (lf 8781478916191355863048) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 7158066364012550996100) (lf 3391789) (lf 1153011674492731412) (lf 7158066364012550996100)) (node (lf 59927477755949) (lf 1008919579315667022) (lf 1153051260133146692) (lf 59927477755949)) (node (lf 128106595147913) (lf 8265069181109560524844) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 9371954912317672259668) (lf 16040911015) (lf 16040911015))) (node (node (lf 5301854223) (lf 3162467) (lf 9002812838871671652388) (lf 5301854223)) (node (lf 106114751783085) (lf 7084369466302363254814) (lf 106114751783085) (lf 106114751783085)) (node (lf 8781650092016033906830) (lf 8265096203806836424750) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080994218401956012) (lf 116009885728810) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 3959644171) (lf 1080953531370700830) (lf 8560081977201117233194) (lf 3959644171)) (node (lf 12282290327) (lf 7527046293573482151976) (lf 12282290327) (lf 12282290327)) (node (lf 1777815) (lf 8265006138411358617658) (lf 1777815) (lf 1777815)) (node (lf 141303419314353) (lf 7231763262812585050120) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 57728185999399) (lf 1008906383028650038) (lf 8781713125362212110384) (lf 57728185999399)) (node (lf 1144019870952112286) (lf 1080956277599633448) (lf 1144019870952112286) (lf 1144019870952112286)) (node (lf 1040479) (lf 9371954901322555981888) (lf 1040479) (lf 1040479)) (node (lf 68727732084845) (lf 8781587002582412951560) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 8707664924895688933396) (lf 13221798021)) (node (lf 26941189349391) (lf 123156242071648) (lf 1153055660595642472) (lf 26941189349391)) (node (lf 8560262142083443753096) (lf 9372026947921477763116) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751488355205353373736) (lf 139646433460344) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5435940873) (lf 3244399) (lf 8560172045895129923620) (lf 5435940873)) (node (lf 7717969971) (lf 837756400431480862) (lf 7717969971) (lf 7717969971)) (node (lf 6510223437) (lf 7527109351664846848054) (lf 6510223437) (lf 6510223437)) (node (lf 140203907735787) (lf 1004417077924724784) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 532511) (lf 92369916461096) (lf 1071950177185005610) (lf 532511)) (node (lf 12953526441) (lf 7822239234749645635624) (lf 12953526441) (lf 12953526441)) (node (lf 8120967257) (lf 918836586887086138) (lf 8120967257) (lf 8120967257)) (node (lf 16846315699) (lf 8707601867903835865096) (lf 16846315699) (lf 16846315699))) (node (node (lf 101716705222823) (lf 107214866939962) (lf 9003074055346641010738) (lf 101716705222823)) (node (lf 1630403) (lf 783720901484331052) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 8855392028460266979400) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358953199) (lf 738668408241160206) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 13356032135) (lf 3490121) (lf 1153035863748902932) (lf 13356032135)) (node (lf 131403519221927) (lf 6715371534432717832222) (lf 131403519221927) (lf 131403519221927)) (node (lf 12249124497688531386436) (lf 7822257252446690033710) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315742763) (lf 950356287928270862) (lf 7315742763) (lf 7315742763))) (node (node (lf 1220755) (lf 3219847) (lf 9002776811174164250662) (lf 1220755)) (node (lf 3422855189) (lf 900806795214782494) (lf 3422855189) (lf 3422855189)) (node (lf 1008921229322191048) (lf 8855337975369133785142) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1974385) (lf 116011630624828) (lf 1974385) (lf 1974385))) (node (node (lf 125905692598437) (lf 1008900885470511148) (lf 1153055656434892842) (lf 125905692598437)) (node (lf 4362575931) (lf 7822284270745919422504) (lf 4362575931) (lf 4362575931)) (node (lf 1007643) (lf 102262903865402) (lf 1007643) (lf 1007643)) (node (lf 2023543) (lf 1153014972222357512) (lf 2023543) (lf 2023543))) (node (node (lf 6789194545579406164104) (lf 105564055994432) (lf 8781713129760258621496) (lf 6789194545579406164104)) (node (lf 7822338331541218279556) (lf 7600896322462261133356) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 8855365009061525962828) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 792711603769704462) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 9002947934765865107470) (lf 1138821)) (node (lf 8633859947400709554314) (lf 954875282128011340) (lf 1071986461069115452) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 8855337969871575646252) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003074085041038983332) (lf 954876379022393422) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11476787339) (lf 3490135) (lf 6789194542823244169252) (lf 11476787339)) (node (lf 62125695688745) (lf 8264916051025648255006) (lf 62125695688745) (lf 62125695688745)) (node (lf 100948774286038799349235726) (lf 900815591039369262) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110016824868412175078228012) (lf 1098994318561935396) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12416360585) (lf 819744752982736926) (lf 140748628918310) (lf 12416360585)) (node (lf 11437512781245968695334) (lf 1008893186271871006) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 9003002018649834406036) (lf 1008906380142968886) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192074449) (lf 140753059340392) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 8486285992611741450374) (lf 1080959579020197934) (lf 8707746005082144538672) (lf 8486285992611741450374)) (node (lf 12550856879) (lf 8855364989270316662824) (lf 12550856879) (lf 12550856879)) (node (lf 8389402717) (lf 8855365002464456196160) (lf 8389402717) (lf 8389402717)) (node (lf 2056315) (lf 936823494652952584) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483200005) (lf 3326257) (lf 6789167512429386874900) (lf 2483200005)) (node (lf 11879686315) (lf 1144027568137027662) (lf 8707908152260916215888) (lf 11879686315)) (node (lf 128107668906181) (lf 9371873825534146887724) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 116556555026516) (lf 1908841) (lf 1908841))) (node (node (lf 113811198697611) (lf 3178857) (lf 8707691955289546227748) (lf 113811198697611)) (node (lf 132504104607919) (lf 7822239229252087496734) (lf 132504104607919) (lf 132504104607919)) (node (lf 62127843434573) (lf 9371900848231422787630) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856929839) (lf 1062965521945559082) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1532059) (lf 107212987924510) (lf 1153018273038991402) (lf 1532059)) (node (lf 4362543159) (lf 8855211866882985787432) (lf 4362543159) (lf 4362543159)) (node (lf 1827015) (lf 9371810782835944980538) (lf 1827015) (lf 1827015)) (node (lf 9445818464107210014896) (lf 6789068426640514777096) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 57727649128485) (lf 100066497855542) (lf 1153055656837546032) (lf 57727649128485)) (node (lf 1581121) (lf 1144006672785539112) (lf 1581121) (lf 1581121)) (node (lf 2089183) (lf 105561438748736) (lf 2089183) (lf 2089183)) (node (lf 14020088513050675216444) (lf 9003056017858387312648) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 2617319431) (lf 3506497) (lf 8707691946493453205524) (lf 2617319431)) (node (lf 61026184060943) (lf 131952335061104) (lf 61026184060943) (lf 61026184060943)) (node (lf 13893214411) (lf 6863008546213539004462) (lf 13893214411) (lf 13893214411)) (node (lf 132506789388489) (lf 950356287525617672) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 401417) (lf 3457393) (lf 1153035864822644772) (lf 401417)) (node (lf 837769598262853778) (lf 7600923336363444011038) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 7583965257) (lf 9371783759039157452854) (lf 7583965257) (lf 7583965257)) (node (lf 132507192058031) (lf 1062972119417978928) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 158336117375006) (lf 819749701120606252) (lf 8560172049193664806954) (lf 158336117375006)) (node (lf 11584825526706189451290) (lf 819747499480105000) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1777877) (lf 8265096210403906191418) (lf 1777877) (lf 1777877)) (node (lf 8121131123) (lf 747672308961034248) (lf 8121131123) (lf 8121131123))) (node (node (lf 128105521160359) (lf 900825489529700416) (lf 936849882932019256) (lf 128105521160359)) (node (lf 97926681079912863791333380) (lf 7379517379178834346028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 8855446071655795523656) (lf 1876163) (lf 1876163)) (node (lf 9445881521099734106334) (lf 6494001589552452780046) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 9740205152082650513412) (lf 3457357) (lf 1153055654958497812) (lf 9740205152082650513412)) (node (lf 11745452199) (lf 7527028273677414498334) (lf 11745452199) (lf 11745452199)) (node (lf 14027432139) (lf 837765196524503086) (lf 14027432139) (lf 14027432139)) (node (lf 16846266603) (lf 1004417075643023374) (lf 16846266603) (lf 16846266603))) (node (node (lf 14295408773) (lf 3441021) (lf 8560081975002093977638) (lf 14295408773)) (node (lf 4094107669) (lf 8855355976573503766558) (lf 4094107669) (lf 4094107669)) (node (lf 1080987069898653896) (lf 7822338321638029361206) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856913489) (lf 129749620514876) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1026913085091496068) (lf 94568939716652) (lf 1153019372953288752) (lf 1026913085091496068)) (node (lf 8389107771) (lf 864783495753891880) (lf 8389107771) (lf 8389107771)) (node (lf 1810635) (lf 7600959383852160712768) (lf 1810635) (lf 1810635)) (node (lf 7986896951) (lf 7674638242969750470664) (lf 7986896951) (lf 7986896951))) (node (node (lf 8560118009301034123400) (lf 1144019866924613667) (lf 1153055657374416952) (lf 8560118009301034123400)) (node (lf 1630279) (lf 837764096744439852) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 954875279242330188) (lf 7047258149) (lf 7047258149)) (node (lf 3514795) (lf 9002803819577788989454) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 9003074035555431710734) (lf 1138823)) (node (lf 26941055131685) (lf 1080976071694614604) (lf 140753461166140) (lf 26941055131685)) (node (lf 99135164195684672269221896) (lf 7600977387255553949740) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449927719) (lf 1080977168320561230) (lf 7449927719) (lf 7449927719))) (node (node (lf 1417355) (lf 3318163) (lf 8560081973902582349860) (lf 1417355)) (node (lf 3288703017) (lf 9371720695450234617886) (lf 3288703017) (lf 3288703017)) (node (lf 131405666967755) (lf 8265060175009817395246) (lf 131405666967755) (lf 131405666967755)) (node (lf 130307900154029) (lf 950356289538883622) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 101165137297544) (lf 878307491057238046) (lf 1153051258119880742) (lf 101165137297544)) (node (lf 101717107957927) (lf 9372026940224896368670) (lf 101717107957927) (lf 101717107957927)) (node (lf 974919) (lf 1080963974449463350) (lf 974919) (lf 974919)) (node (lf 132507191877809) (lf 140753327775852) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 26940786663461) (lf 1144009973803499566) (lf 8707800048277673082928) (lf 26940786663461)) (node (lf 17114292399) (lf 8855392010868080934952) (lf 17114292399) (lf 17114292399)) (node (lf 15101305045) (lf 8265096213702441074752) (lf 15101305045) (lf 15101305045)) (node (lf 8523833459) (lf 1098953083654209544) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 10000343173) (lf 3408183) (lf 6789194534027151147028) (lf 10000343173)) (node (lf 15906218155) (lf 116559172272212) (lf 1153051260938453072) (lf 15906218155)) (node (lf 119311039013001) (lf 954857687324721196) (lf 119311039013001) (lf 119311039013001)) (node (lf 66528037642281) (lf 1080987064193646688) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113811198828687) (lf 3342697) (lf 882795691481989156) (lf 113811198828687)) (node (lf 132504104607913) (lf 819742001921966110) (lf 132504104607913) (lf 132504104607913)) (node (lf 5436465225) (lf 9371954891426951331886) (lf 5436465225) (lf 5436465225)) (node (lf 62129856700463) (lf 140752455024682) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1269909) (lf 783718705078321192) (lf 8560118005998136262698) (lf 1269909)) (node (lf 66524279136297) (lf 6715398561528040243240) (lf 66524279136297) (lf 66524279136297)) (node (lf 1630359) (lf 900822188109135930) (lf 1630359) (lf 1630359)) (node (lf 9445818463007429755056) (lf 6125057697579801018376) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 31339370061833) (lf 864793393975787578) (lf 8781478939281100046386) (lf 31339370061833)) (node (lf 4362543153) (lf 7084333445201925619756) (lf 4362543153) (lf 4362543153)) (node (lf 141302345441489) (lf 7822338331533634011208) (lf 141302345441489) (lf 141302345441489)) (node (lf 14093884496544902529118) (lf 9003083039456151584776) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4765048839) (lf 3195205) (lf 936830091722719252) (lf 4765048839)) (node (lf 61026049777679) (lf 1144046257687216240) (lf 61026049777679) (lf 61026049777679)) (node (lf 13893197963) (lf 8855256906177794457646) (lf 13893197963) (lf 13893197963)) (node (lf 1080992019110461640) (lf 116007604027400) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1225023082331226120) (lf 3252619) (lf 8781713118765142343716) (lf 1225023082331226120)) (node (lf 8929061901273685835922) (lf 864777997927317534) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132505178595533) (lf 7822284278442500816950) (lf 132505178595533) (lf 132505178595533)) (node (lf 131407143362735) (lf 140751649767472) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 417827) (lf 900814494413422636) (lf 8707800044979138199594) (lf 417827)) (node (lf 12550824107) (lf 8264979106917989695528) (lf 12550824107) (lf 12550824107)) (node (lf 761931) (lf 9371900854828492554298) (lf 761931) (lf 761931)) (node (lf 8121131093) (lf 1153012773199069192) (lf 8121131093) (lf 8121131093))) (node (node (lf 128104984289445) (lf 927847087293972544) (lf 1098979471933276216) (lf 128104984289445)) (node (lf 125907840344261) (lf 8264961094718503436332) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892547) (lf 1080973869785677896) (lf 1892547) (lf 1892547)) (node (lf 141303419248833) (lf 6494019603950962294798) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 11342520453) (lf 3440975) (lf 8560036937906308562980) (lf 11342520453)) (node (lf 16040452267) (lf 8855193846986918133790) (lf 16040452267) (lf 16040452267)) (node (lf 130306155323589) (lf 7600923345159537033262) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943819) (lf 1004393987374891044) (lf 16040943819) (lf 16040943819))) (node (node (lf 1237139) (lf 3359103) (lf 9002812839971183280166) (lf 1237139)) (node (lf 7852204053) (lf 7822347315643144585246) (lf 7852204053) (lf 7852204053)) (node (lf 1990867) (lf 918834387863830582) (lf 1990867) (lf 1990867)) (node (lf 62129722695729) (lf 130856044576828) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 88858040197222780681601030) (lf 1144008874291871788) (lf 8707691961886615994416) (lf 88858040197222780681601030)) (node (lf 68723839311917) (lf 8265042157312772997160) (lf 68723839311917) (lf 68723839311917)) (node (lf 2056415) (lf 900825486644019264) (lf 2056415) (lf 2056415)) (node (lf 17114783975) (lf 1153018270757289992) (lf 17114783975) (lf 17114783975))) (node (node (lf 90068884532267570048622626) (lf 918844288233209928) (lf 1071964470836232252) (lf 90068884532267570048622626)) (node (lf 13490512007) (lf 7527136367765052981292) (lf 13490512007) (lf 13490512007)) (node (lf 7852564549) (lf 1008918474770874444) (lf 7852564549) (lf 7852564549)) (node (lf 3457297) (lf 1153022669206519822) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204363) (lf 3162411) (lf 6567779561946705330196) (lf 1204363)) (node (lf 59926403964965) (lf 112163273277516) (lf 1153035866970128452) (lf 59926403964965)) (node (lf 128106595147973) (lf 918828890037256236) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 1144027563506499662) (lf 16577798375) (lf 16577798375))) (node (node (lf 1679533) (lf 3473761) (lf 1153018272636338212) (lf 1679533)) (node (lf 7583703081) (lf 8855220868584682405918) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125297862) (lf 7822347324439237607470) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 130307497500845) (lf 950356289807319082) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118759605059720) (lf 927848736225869854) (lf 6789194546121779052586) (lf 118759605059720)) (node (lf 135802102669479) (lf 6715389554328785485864) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777875) (lf 7379562422871689527354) (lf 1777875) (lf 1777875)) (node (lf 141303419347153) (lf 6051171642093026263048) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 31339370061863) (lf 878307492667850806) (lf 8707908134668730171440) (lf 31339370061863)) (node (lf 17114259615) (lf 8855446054063609479208) (lf 17114259615) (lf 17114259615)) (node (lf 1810645) (lf 9371900858127027437632) (lf 1810645) (lf 1810645)) (node (lf 17114816699) (lf 9002893888271801679880) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1351813) (lf 3359035) (lf 9002803822876323872788) (lf 1351813)) (node (lf 15906218149) (lf 1144030866671910996) (lf 9003074085033454960744) (lf 15906218149)) (node (lf 7969930299079227113608) (lf 1008900882853265452) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751488355205487820840) (lf 1144037459111149664) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 927837191354310794) (lf 3309933) (lf 1071946878650122276) (lf 927837191354310794)) (node (lf 1080969475564880040) (lf 7822257243650597011486) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 53331750395977) (lf 95665834098734) (lf 53331750395977) (lf 53331750395977)) (node (lf 110620845065368920025317422) (lf 116010288382000) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10551960965571011592206) (lf 1008898686447255592) (lf 882798990016872490) (lf 10551960965571011592206)) (node (lf 66524816023593) (lf 783718702192640040) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510288981) (lf 7822338323837052616762) (lf 6510288981) (lf 6510288981)) (node (lf 16846332147) (lf 738665109706276872) (lf 16846332147) (lf 16846332147))) (node (node (lf 97318121824421) (lf 954870335869190202) (lf 1071954575231516722) (lf 97318121824421)) (node (lf 17248559281) (lf 7822203208151649861676) (lf 17248559281) (lf 17248559281)) (node (lf 1153045214564942032) (lf 918844283468480584) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 14093884496544902529118) (lf 6493920524759159963662) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 10134610055) (lf 3375433) (lf 1098959680723976212) (lf 10134610055)) (node (lf 97318524510351) (lf 139651063988344) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928820162629) (lf 7084387489496965791790) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080992019110232232) (lf 140751649439752) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 1153055656032239652) (lf 7748434236364146507923)) (node (lf 7852204083) (lf 7822320294045380313118) (lf 7852204083) (lf 7852204083)) (node (lf 123709085556937) (lf 864791192335286326) (lf 123709085556937) (lf 123709085556937)) (node (lf 8855513644349823500462) (lf 1044951124375568440) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1466531) (lf 927836092177694764) (lf 8781713122063677227050) (lf 1466531)) (node (lf 16845856939) (lf 9371783751342576058408) (lf 16845856939) (lf 16845856939)) (node (lf 1007699) (lf 9371954898024021098554) (lf 1007699) (lf 1007699)) (node (lf 16443654356) (lf 7231889363602151653384) (lf 16443654356) (lf 16443654356))) (node (node (lf 101716705222793) (lf 1008911880586788928) (lf 1153035866164822072) (lf 101716705222793)) (node (lf 125907571875973) (lf 9371765739143089799212) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925283) (lf 1144024264971583560) (lf 1925283) (lf 1925283)) (node (lf 1157564758318907584) (lf 8707628892800135020558) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 900812293645844612) (lf 3391829) (lf 765702100633337892) (lf 900812293645844612)) (node (lf 131403384938639) (lf 6420241643651337650206) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832738501) (lf 864786794020339758) (lf 14832738501) (lf 14832738501)) (node (lf 9224444023324234301610) (lf 1004399484933111844) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671546515) (lf 3473791) (lf 9002839861568947552294) (lf 10671546515)) (node (lf 7852040213) (lf 927828392979054622) (lf 7852040213) (lf 7852040213)) (node (lf 64327135043605) (lf 8855364996966898057270) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510795824) (lf 17180647484) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 100617059377319) (lf 918841538044854318) (lf 936845484885508144) (lf 100617059377319)) (node (lf 12953542815) (lf 7600977385056530694184) (lf 12953542815) (lf 12953542815)) (node (lf 1728667) (lf 7822338327135587500096) (lf 1728667) (lf 1728667)) (node (lf 66528440393833) (lf 7231952413996934955016) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 102816082665643) (lf 1008916280780783688) (lf 1062963868517138492) (lf 102816082665643)) (node (lf 1646665) (lf 8855301941074556616748) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 1080976069077368908) (lf 15638241477) (lf 15638241477)) (node (lf 3408159) (lf 1062927584633257998) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 548871) (lf 3178785) (lf 8560226076996030562318) (lf 548871)) (node (lf 129205167055019) (lf 109964250021960) (lf 1071984262045827132) (lf 129205167055019)) (node (lf 57729796874309) (lf 7600959372857044434988) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 8265096221399022469198) (lf 16443547845) (lf 16443547845))) (node (node (lf 1269899) (lf 3359063) (lf 9002776810074652622884) (lf 1269899)) (node (lf 3288719405) (lf 7527046288075924013086) (lf 3288719405) (lf 3288719405)) (node (lf 61028331806735) (lf 7822320302841473335342) (lf 61028331806735) (lf 61028331806735)) (node (lf 68726792233005) (lf 1044957720103157796) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10134659209) (lf 774708756708950046) (lf 1062940778772791334) (lf 10134659209)) (node (lf 65424767508519) (lf 9371900839435329765406) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470204565) (lf 954863184882860086) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107217) (lf 1044951125986181200) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 127005338427527) (lf 1008901984982138926) (lf 140749300006960) (lf 127005338427527)) (node (lf 12953444511) (lf 918826691282436136) (lf 12953444511) (lf 12953444511)) (node (lf 1810525) (lf 9371864829330008408128) (lf 1810525) (lf 1810525)) (node (lf 13872496543863466033208) (lf 9002839845076273135624) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1409359877) (lf 3457327) (lf 6494001592850987663380) (lf 1409359877)) (node (lf 59927477723173) (lf 1080977173353726030) (lf 9003083072441500418116) (lf 59927477723173)) (node (lf 119311039013061) (lf 8855364991469339918380) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577781927) (lf 1080980466855444564) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301985295) (lf 3195235) (lf 1153019372147982372) (lf 5301985295)) (node (lf 132503030849709) (lf 7379517371482252951582) (lf 132503030849709) (lf 132503030849709)) (node (lf 1712209) (lf 8855392014166615818286) (lf 1712209) (lf 1712209)) (node (lf 1067481769849749676) (lf 122606955495466) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1302683) (lf 1080971123556745246) (lf 8707655929791062081578) (lf 1302683)) (node (lf 16577388711) (lf 7600833269868454576168) (lf 16577388711) (lf 16577388711)) (node (lf 1728711) (lf 8855301948771138011194) (lf 1728711) (lf 1728711)) (node (lf 132506789224625) (lf 7674485120582419595272) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 57727112241161) (lf 1008913531129298998) (lf 9003074054247129382960) (lf 57727112241161)) (node (lf 1144019870952046750) (lf 1080956277868068904) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 778271) (lf 1080969471739166784) (lf 778271) (lf 778271)) (node (lf 68727329366077) (lf 9002947931467330224136) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1105927) (lf 3375425) (lf 9002812830075578630164) (lf 1105927)) (node (lf 61026184060971) (lf 123158389555296) (lf 1153052362329145452) (lf 61026184060971)) (node (lf 1663051) (lf 94566322470956) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 1004392885984198664) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 401423) (lf 3342703) (lf 8560226089090658467876) (lf 401423)) (node (lf 7718002739) (lf 9371783745845017919518) (lf 7718002739) (lf 7718002739)) (node (lf 7583965261) (lf 8264979114614571089974) (lf 7583965261) (lf 7583965261)) (node (lf 132507192090831) (lf 1044951123838697520) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 794655) (lf 107213658980392) (lf 1098971775351881770) (lf 794655)) (node (lf 105565532897448) (lf 8264961092519480180776) (lf 105565532897448) (lf 105565532897448)) (node (lf 8120901705) (lf 9371864826031473524794) (lf 8120901705) (lf 8120901705)) (node (lf 9224480056519836713138) (lf 1153011673687425032) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 97318121824393) (lf 102265521143866) (lf 9003083062545895768114) (lf 97318121824393)) (node (lf 1663171) (lf 9371729710346070769708) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 954873080219074632) (lf 1892581) (lf 1892581)) (node (lf 17249067255) (lf 7674584203072756809742) (lf 17249067255) (lf 17249067255)))) (node (node (node (lf 7305658333200028598407) (lf 3375437) (lf 1153049057888632852) (lf 7305658333200028598407)) (node (lf 11879702671) (lf 6862945487022662680606) (lf 11879702671) (lf 11879702671)) (node (lf 12249124504285802504266) (lf 8264979110216524578862) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7449960491) (lf 950360685974847502) (lf 7449960491) (lf 7449960491))) (node (node (lf 14295408787) (lf 3375485) (lf 6567833615037838524454) (lf 14295408787)) (node (lf 7852154917) (lf 9371846796239801221150) (lf 7852154917) (lf 7852154917)) (node (lf 1080978823360118984) (lf 900819989085880374) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129856946281) (lf 116012436029500) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 774711505958748292) (lf 1008913530458210348) (lf 6789203556619568693296) (lf 774711505958748292)) (node (lf 35738222026797) (lf 8265006128515753967656) (lf 35738222026797) (lf 35738222026797)) (node (lf 104576584825608356753915930) (lf 1144016568390189114) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523817079) (lf 6789194527430081380360) (lf 8523817079) (lf 8523817079))) (node (node (lf 8560118009301034123428) (lf 107215269593152) (lf 9003074058645175894072) (lf 8560118009301034123428)) (node (lf 8412634141899923931268) (lf 7822257251347178405932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 927853681746493516) (lf 7315726437) (lf 7315726437)) (node (lf 3227907) (lf 7231916388498450808846) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 8781695092272004923406) (lf 1204357)) (node (lf 8633913990596238000266) (lf 954875284275494988) (lf 1099008059235991612) (lf 8633913990596238000266)) (node (lf 57729796874249) (lf 900814491527741484) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 8855446074954330406990) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624270987) (lf 3359067) (lf 792723698397610020) (lf 13624270987)) (node (lf 4362477615) (lf 8855211861385427648542) (lf 4362477615) (lf 4362477615)) (node (lf 100949364644900102929465358) (lf 900815591307804718) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016824881924623227781164) (lf 140751649669156) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 14563844233) (lf 878301993499017246) (lf 1153029267886997542) (lf 14563844233)) (node (lf 11437512781245968695318) (lf 9371954882630858309662) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 729159) (lf 1008906380411404342) (lf 729159) (lf 729159)) (node (lf 132507192074417) (lf 140753059438696) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 8486322021408760414342) (lf 1080971124630487086) (lf 9002893910262034235440) (lf 8486322021408760414342)) (node (lf 12550856863) (lf 927833890268758056) (lf 12550856863) (lf 12550856863)) (node (lf 6241820749) (lf 927847084408291392) (lf 6241820749) (lf 6241820749)) (node (lf 8523849851) (lf 1044909887320457224) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 4630683653) (lf 3375413) (lf 9002776801278559600660) (lf 4630683653)) (node (lf 130304007577771) (lf 1008922877850550356) (lf 8781695128555888640080) (lf 130304007577771)) (node (lf 119310502109321) (lf 8265096202707324796972) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642343) (lf 1144030862041350228) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 96217938911367) (lf 3211625) (lf 8781478931584518651940) (lf 96217938911367)) (node (lf 106114751766697) (lf 8264961087021922041886) (lf 106114751766697) (lf 106114751766697)) (node (lf 5436465229) (lf 8855446057362144362542) (lf 5436465229) (lf 5436465229)) (node (lf 62129856897071) (lf 1062972119015325738) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10671579283) (lf 1144021518340046878) (lf 6789203553321033809962) (lf 10671579283)) (node (lf 3825655849) (lf 774711502937882664) (lf 3825655849) (lf 3825655849)) (node (lf 2023647) (lf 7527172404258653405242) (lf 2023647) (lf 2023647)) (node (lf 8892402629997261095088) (lf 666607515668217864) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 31338833158153) (lf 107214598504502) (lf 828760191998033970) (lf 31338833158153)) (node (lf 35738222010417) (lf 1144006672785571880) (lf 35738222010417) (lf 35738222010417)) (node (lf 1826975) (lf 1144019866925072448) (lf 1826975) (lf 1826975)) (node (lf 14020088513050138345532) (lf 1153049057083326472) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4764803079) (lf 3522881) (lf 9002839851673342902292) (lf 4764803079)) (node (lf 25841409253391) (lf 131954482544752) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772262603) (lf 7084369475098456277038) (lf 15772262603) (lf 15772262603)) (node (lf 132506789388457) (lf 1004399483054063624) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 663561) (lf 3482023) (lf 8707908128071660404772) (lf 663561)) (node (lf 1089973376620322978) (lf 7822284265248361283614) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7584096337) (lf 7379562420672666271798) (lf 7584096337) (lf 7584096337)) (node (lf 140203907735759) (lf 1071972721602969648) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 303139) (lf 878301994438541356) (lf 8707746001783609655338) (lf 303139)) (node (lf 11585104750433446281258) (lf 9371765736944066543656) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 15101272265) (lf 8855392020763685584954) (lf 15101272265) (lf 15101272265)) (node (lf 7852679253) (lf 7674593206973476683784) (lf 7852679253) (lf 7852679253))) (node (node (lf 128104447402121) (lf 900827140743299136) (lf 1044936275599523896) (lf 128104447402121)) (node (lf 97926681115941660810297348) (lf 7527091331768779194412) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 1008916275747618888) (lf 1876131) (lf 1876131)) (node (lf 141304358904033) (lf 747675607495917582) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 11342520455) (lf 3490125) (lf 6494001601647080685604) (lf 11342520455)) (node (lf 96218744414351) (lf 7600815249972386922526) (lf 96218744414351) (lf 96218744414351)) (node (lf 13758980293) (lf 9371783754641110941742) (lf 13758980293) (lf 13758980293)) (node (lf 15906726091) (lf 1062972117136277518) (lf 15906726091) (lf 15906726091))) (node (node (lf 14295408773) (lf 3473789) (lf 8781442903887011250214) (lf 14295408773)) (node (lf 7852236857) (lf 918821193455861790) (lf 7852236857) (lf 7852236857)) (node (lf 696403) (lf 8265060179407863906358) (lf 696403) (lf 696403)) (node (lf 62129856913457) (lf 129756532932668) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1026915284114751620) (lf 107213927415852) (lf 828759092486406192) (lf 1026915284114751620)) (node (lf 68723570860077) (lf 9371810772940340330536) (lf 68723570860077) (lf 68723570860077)) (node (lf 2056413) (lf 7822320312737077985344) (lf 2056413) (lf 2056413)) (node (lf 8523800631) (lf 8560081958509419560968) (lf 8523800631) (lf 8523800631))) (node (node (lf 8560118009301034107016) (lf 1144019869408149568) (lf 936856480001851452) (lf 8560118009301034107016)) (node (lf 5302198343) (lf 837764097012875308) (lf 5302198343) (lf 5302198343)) (node (lf 7852630117) (lf 954875279510765644) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 1153018271159943182) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 9003083042754686468110) (lf 1204359)) (node (lf 33538393350187) (lf 1080976073842098252) (lf 140753863868476) (lf 33538393350187)) (node (lf 99135754527527676485877768) (lf 7822338316140471222316) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7986798631) (lf 1080977168588996686) (lf 7986798631) (lf 7986798631))) (node (node (lf 1679499) (lf 3375457) (lf 8707655926492527198244) (lf 1679499)) (node (lf 4362477613) (lf 6862972508620426952734) (lf 4362477613) (lf 4362477613)) (node (lf 114912858300559) (lf 918829989548884014) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057823949) (lf 1004399485067329574) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 118757323341960) (lf 900809546275553310) (lf 9003083055948826001446) (lf 118757323341960)) (node (lf 12416639143) (lf 86869741076510) (lf 12416639143) (lf 12416639143)) (node (lf 581655) (lf 9372026953419035902006) (lf 581655) (lf 581655)) (node (lf 141303419347177) (lf 140753327874156) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 31338833174565) (lf 1144021519413788718) (lf 8781587024572645507120) (lf 31338833174565)) (node (lf 17114292383) (lf 954855488033030184) (lf 17114292383) (lf 17114292383)) (node (lf 15101305037) (lf 8855392024062220468288) (lf 15101305037) (lf 15101305037)) (node (lf 8523833403) (lf 140746615652360) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11074084997) (lf 3424567) (lf 792714902304587796) (lf 11074084997)) (node (lf 11879686309) (lf 116561319755860) (lf 1153052360450097232) (lf 11879686309)) (node (lf 128107132035209) (lf 9371900847131911159852) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129453998121) (lf 9372026976508780085344) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 783713206178758790) (lf 3178861) (lf 936838887815741476) (lf 783713206178758790)) (node (lf 864788446912544936) (lf 9371765731446508404766) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 62128917192783) (lf 1080959576134516782) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826438094895) (lf 950357389721616432) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1810581) (lf 864783498371137576) (lf 8707691958588081111082) (lf 1810581)) (node (lf 4362543145) (lf 7084333443002902364200) (lf 4362543145) (lf 4362543145)) (node (lf 2023575) (lf 900822188377571386) (lf 2023575) (lf 2023575)) (node (lf 1990771) (lf 6272631650169745866760) (lf 1990771) (lf 1990771))) (node (node (lf 57728186064937) (lf 878307492936286266) (lf 9002839868166017318962) (lf 57728186064937)) (node (lf 1441187618913452080) (lf 7379481350381815316524) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 9445746397716005191888) (lf 8265060189303468556360) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 1720444884832141406) (lf 1153052355618258952) (lf 1720444884832141406) (lf 1720444884832141406)))) (node (node (node (lf 9597689991) (lf 3227973) (lf 1044916484390223892) (lf 9597689991)) (node (lf 11142328842871013425166) (lf 1144046259834699888) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 8634004080183119200394) (lf 819750797746552878) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080992019110461608) (lf 122604673794056) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 3422724115) (lf 3375481) (lf 9003074047650059616292) (lf 3422724115)) (node (lf 4094107699) (lf 864777998195752990) (lf 4094107699) (lf 4094107699)) (node (lf 123709085573321) (lf 8265006136212335362102) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203773255855) (lf 140752455073840) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1351843) (lf 900827139401121836) (lf 1153035865225297962) (lf 1351843)) (node (lf 12550824091) (lf 8855274917277769089064) (lf 12550824091) (lf 12550824091)) (node (lf 1007709) (lf 8855446063959214129210) (lf 1007709) (lf 1007709)) (node (lf 8389566549) (lf 6494019600652427411464) (lf 8389566549) (lf 8389566549))) (node (node (lf 101716168319113) (lf 927848738507571264) (lf 140749836877880) (lf 101716168319113)) (node (lf 112713432342661) (lf 8855256905078282829868) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892515) (lf 1080973870054113352) (lf 1892515) (lf 1892515)) (node (lf 141304291786976) (lf 765690006005432334) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 13490004101) (lf 3457359) (lf 1153012775078117412) (lf 13490004101)) (node (lf 131403384971407) (lf 756691606870229022) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027432133) (lf 7822284274044454305838) (lf 14027432133) (lf 14027432133)) (node (lf 16040943787) (lf 950352990869733412) (lf 16040943787) (lf 16040943787))) (node (node (lf 1302679) (lf 3383707) (lf 828753594928267302) (lf 1302679)) (node (lf 4093943829) (lf 8265069173412979130398) (lf 4093943829) (lf 4093943829)) (node (lf 1728659) (lf 9371864823832450269238) (lf 1728659) (lf 1728659)) (node (lf 62129722499121) (lf 134154579509308) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 88859811120685952419553314) (lf 1144021519279570988) (lf 9002839867066505691184) (lf 88859811120685952419553314)) (node (lf 8389107757) (lf 900812292504485928) (lf 8389107757) (lf 8389107757)) (node (lf 1826971) (lf 900825486912454720) (lf 1826971) (lf 1826971)) (node (lf 17114783927) (lf 6789203534629336137736) (lf 17114783927) (lf 17114783927))) (node (node (lf 90068884478223274941366282) (lf 927851487487967304) (lf 1098986069003108412) (lf 90068884478223274941366282)) (node (lf 15503843527) (lf 7600923344060025405484) (lf 15503843527) (lf 15503843527)) (node (lf 6778560549) (lf 1008918475039309900) (lf 6778560549) (lf 6778560549)) (node (lf 3522833) (lf 882783596854083598) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335435) (lf 3195179) (lf 6789140490831622602772) (lf 1335435)) (node (lf 59927477723179) (lf 1144026466477916236) (lf 8707908145663846449220) (lf 59927477723179)) (node (lf 110514274869385) (lf 918828890305691692) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257863) (lf 8855446078252865290324) (lf 15638257863) (lf 15638257863))) (node (node (lf 112161729888388) (lf 3490145) (lf 6789203550022498926628) (lf 112161729888388)) (node (lf 7583834161) (lf 783713204634501150) (lf 7583834161) (lf 7583834161)) (node (lf 8191291231262545068174) (lf 8265069182209072152622) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080994218402152652) (lf 1004399485335765034) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 118759605043336) (lf 954870333990141982) (lf 792726996932493354) (lf 118759605043336)) (node (lf 12282388647) (lf 6862963506918730334248) (lf 12282388647) (lf 12282388647)) (node (lf 1827033) (lf 7527136375461634375738) (lf 1827033) (lf 1827033)) (node (lf 141303419347121) (lf 6493893499862860808200) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 26940786663433) (lf 900827140072210486) (lf 8781695110963702595632) (lf 26940786663433)) (node (lf 17114194079) (lf 1008898683561574440) (lf 17114194079) (lf 17114194079)) (node (lf 1810637) (lf 8855446067257749012544) (lf 1810637) (lf 1810637)) (node (lf 16846315707) (lf 1153029265873731592) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1613957) (lf 3391803) (lf 1153018271562596372) (lf 1613957)) (node (lf 1062946280693907620) (lf 1080987068958376032) (lf 1153051262549065832) (lf 1062946280693907620)) (node (lf 8560226109437932765320) (lf 9371954890327439704108) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807456308923179341512744) (lf 131949717815408) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 927837191354310790) (lf 3342701) (lf 1098968476816998436) (lf 927837191354310790)) (node (lf 1080969475564863656) (lf 8264979101420431556638) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 62127843418185) (lf 1144009971320422446) (lf 62127843418185) (lf 62127843418185)) (node (lf 110621361578709332567638062) (lf 122607358148656) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10671579279) (lf 1008913530189774888) (lf 936842186350624810) (lf 10671579279)) (node (lf 106115288719529) (lf 9371729708147047514152) (lf 106115288719529) (lf 106115288719529)) (node (lf 5973385289) (lf 8265060181606887161914) (lf 5973385289) (lf 5973385289)) (node (lf 16443662515) (lf 7231862342004387381256) (lf 16443662515) (lf 16443662515))) (node (node (lf 101716168335525) (lf 1008908582051905594) (lf 1098976173398392882) (lf 101716168335525)) (node (lf 140750441873584) (lf 8264925065921484406828) (lf 140750441873584) (lf 140750441873584)) (node (lf 1153045214564909264) (lf 9371864833728054919240) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 141304358985975) (lf 666610814203101198) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 11208351879) (lf 3408201) (lf 140747420958740) (lf 11208351879)) (node (lf 131403519221931) (lf 139651063988348) (lf 131403519221931) (lf 131403519221931)) (node (lf 59929625468997) (lf 7379535394676855488558) (lf 59929625468997) (lf 59929625468997)) (node (lf 1080992018976014504) (lf 140752454746120) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1220629) (lf 3473785) (lf 6494019617145101828134) (lf 1220629)) (node (lf 4094058533) (lf 8265042151815214858270) (lf 4094058533) (lf 4094058533)) (node (lf 132505178579145) (lf 9371810780636921724982) (lf 132505178579145) (lf 132505178579145)) (node (lf 9372026984762365821102) (lf 1044957721445335096) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 3020234789) (lf 927848737165393964) (lf 9003074050948594499626) (lf 3020234789)) (node (lf 102816351084699) (lf 7379562412976084877352) (lf 102816351084699) (lf 102816351084699)) (node (lf 679963) (lf 1080966173204283450) (lf 679963) (lf 679963)) (node (lf 134706416615636) (lf 7674611221371986198536) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 128105521225897) (lf 1008913531800387648) (lf 8707908139066776682552) (lf 128105521225897)) (node (lf 125908377247941) (lf 7084387488397454164012) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 1144024264971616328) (lf 1990851) (lf 1990851)) (node (lf 1157564758318907584) (lf 9002776797980024717326) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 2885804043) (lf 3424597) (lf 7674611236765148987428) (lf 2885804043)) (node (lf 16040452239) (lf 6715389548831227346974) (lf 16040452239) (lf 16040452239)) (node (lf 15906480325) (lf 864786794288775214) (lf 15906480325) (lf 15906480325)) (node (lf 1941613) (lf 1004403882979688484) (lf 1941613) (lf 1941613))) (node (node (lf 12282159251) (lf 3506559) (lf 1153022670817132582) (lf 12282159251)) (node (lf 11363716799950966112276) (lf 8265096195010743402526) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 102762974726248130400632900) (lf 927841587118587958) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488242360368) (lf 17181696060) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 96218610196615) (lf 927848737299611694) (lf 1044931877553012784) (lf 96218610196615)) (node (lf 17114341563) (lf 7822338313941447966760) (lf 17114341563) (lf 17114341563)) (node (lf 2056395) (lf 8265060184905422045248) (lf 2056395) (lf 2056395)) (node (lf 66528440295481) (lf 7674674271766769500168) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 96218878664843) (lf 1080973872671359048) (lf 1071971067906097212) (lf 96218878664843)) (node (lf 57729259987013) (lf 864785694508711980) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 9372026965513663807564) (lf 15638241445) (lf 15638241445)) (node (lf 3440927) (lf 1071934784022216718) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 8707800029585975410702) (lf 77978150488493595035746308)) (node (lf 6862972516324592599178) (lf 1144024269602144328) (lf 1099005860212703292) (lf 6862972516324592599178)) (node (lf 44535120437257) (lf 7822320301741961707564) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 8855392031758801862734) (lf 16443547813) (lf 16443547813))) (node (node (lf 1400971) (lf 3408215) (lf 1153014974101405732) (lf 1400971)) (node (lf 35737416622121) (lf 7600833264370896437278) (lf 35737416622121) (lf 35737416622121)) (node (lf 61028197556239) (lf 8265042160611307880494) (lf 61028197556239) (lf 61028197556239)) (node (lf 110016824881924623630630956) (lf 1062965521542905892) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 12416376981) (lf 878296495940796446) (lf 1071947978161750054) (lf 12416376981)) (node (lf 30239992635415) (lf 8855446048566051340318) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002018649834406084) (lf 9371900852629469298742) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107185) (lf 1044957723055947856) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 6715398561535624495238) (lf 1008901980485607470) (lf 7674728336952530599984) (lf 6715398561535624495238)) (node (lf 17114341551) (lf 9371864816135868874792) (lf 17114341551) (lf 17114341551)) (node (lf 6510321749) (lf 7822347334334842257472) (lf 6510321749) (lf 6510321749)) (node (lf 13872496543862660726840) (lf 1153022668803866632) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 2483101701) (lf 3178801) (lf 747678906030800916) (lf 2483101701)) (node (lf 11068532865974057410602) (lf 113262784872526) (lf 1153052359644790852) (lf 11068532865974057410602)) (node (lf 128107132035269) (lf 927836089292013612) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 1080980467123880020) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938911371) (lf 3228003) (lf 828752495416639524) (lf 96217938911371)) (node (lf 106114751783081) (lf 7527091324072197799966) (lf 106114751783081) (lf 106114751783081)) (node (lf 44535523156041) (lf 954858786567913518) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080994217999302828) (lf 950367284923760682) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1269907) (lf 107212987891742) (lf 8781442906086034505770) (lf 1269907)) (node (lf 9076626847213796245654) (lf 7822194198753371848744) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023635) (lf 864793391090106426) (lf 2023635) (lf 2023635)) (node (lf 141303419117745) (lf 9002650693891923230728) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 31339370061861) (lf 1080963977066709046) (lf 1153051258790969392) (lf 31339370061861)) (node (lf 1144019870683611294) (lf 9372026945722454507560) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 1843423) (lf 1080969472007602240) (lf 1843423) (lf 1843423)) (node (lf 14020088513050675347548) (lf 1153035862943596552) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1006706695) (lf 3408193) (lf 1153019371074240532) (lf 1006706695)) (node (lf 26941189316623) (lf 1144037461594194016) (lf 1153055660864077932) (lf 26941189316623)) (node (lf 5302231115) (lf 1144008871808794668) (lf 5302231115) (lf 5302231115)) (node (lf 132506789404841) (lf 1004393985495842824) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 663567) (lf 3375473) (lf 8707800041680603316260) (lf 663567)) (node (lf 133603213631667) (lf 7379562407478526738462) (lf 133603213631667) (lf 133603213631667)) (node (lf 62128917192777) (lf 8855274924974350483510) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192090799) (lf 1044957720908464176) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 6510092319) (lf 783720904101576748) (lf 140748897353770) (lf 6510092319)) (node (lf 1531963) (lf 8855256902879259574312) (lf 1531963) (lf 1531963)) (node (lf 15101272277) (lf 927843785873408058) (lf 15101272277) (lf 15101272277)) (node (lf 2007157) (lf 6494001586253917896712) (lf 2007157) (lf 2007157))) (node (node (lf 128104984289447) (lf 107214866972730) (lf 1153055656971763762) (lf 128104984289447)) (node (lf 1613893) (lf 6863008545114027376684) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 954873080487510088) (lf 1925349) (lf 1925349)) (node (lf 17249067247) (lf 8707601871202370748430) (lf 17249067247) (lf 17249067247)))) (node (node (node (lf 1122313) (lf 3391821) (lf 9003074038853966594068) (lf 1122313)) (node (lf 16040468655) (lf 7084306415907579953182) (lf 16040468655) (lf 16040468655)) (node (lf 12249124504285802504260) (lf 8855274920576303972398) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 7181262891) (lf 1004403881503293454) (lf 7181262891) (lf 7181262891))) (node (node (lf 1220741) (lf 3391869) (lf 6789194543922755797030) (lf 1220741)) (node (lf 7852154901) (lf 7822338308443889827870) (lf 7852154901) (lf 7852154901)) (node (lf 1080987069898670284) (lf 900819989354315830) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129856946257) (lf 122609505796156) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1026915284316102818) (lf 1080958479508570156) (lf 801737494722134064) (lf 1026915284316102818)) (node (lf 68723839311931) (lf 8855301938875533361192) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827037) (lf 1144016568390221882) (lf 1827037) (lf 1827037)) (node (lf 8121147447) (lf 792708305234821128) (lf 8121147447) (lf 8121147447))) (node (node (lf 8560081976655523119240) (lf 105564056027200) (lf 1153051259327840312) (lf 8560081976655523119240)) (node (lf 8412670170696942895236) (lf 8264979109117012951084) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 8265096220299510841420) (lf 7852597349) (lf 7852597349)) (node (lf 3252619) (lf 7674638246268285353998) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 9003056021156922195982) (lf 1335429)) (node (lf 8633913991695749628042) (lf 1008918477656555596) (lf 140753326932028) (lf 8633913991695749628042)) (node (lf 57730333745161) (lf 900814491796176940) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986815079) (lf 1008919574282502222) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476885643) (lf 3391835) (lf 7231916400593078714404) (lf 11476885643)) (node (lf 62126769446959) (lf 774706005379743774) (lf 62126769446959) (lf 62126769446959)) (node (lf 100949364644900102929432590) (lf 9371846805035894243374) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057873101) (lf 140752454975524) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14564139157) (lf 878304192522305566) (lf 1153035864956862502) (lf 14564139157)) (node (lf 11437512781245968597014) (lf 1080950780041494558) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 974937) (lf 9371954895824997842998) (lf 974937) (lf 974937)) (node (lf 141303419363537) (lf 1099008065611399276) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 8486322024707295297670) (lf 107214061633582) (lf 1153029268558086192) (lf 8486322024707295297670)) (node (lf 17114292407) (lf 927833890537193512) (lf 17114292407) (lf 17114292407)) (node (lf 8389369941) (lf 927847084676726848) (lf 8389369941) (lf 8389369941)) (node (lf 8389615731) (lf 1062924286098374664) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 4630814725) (lf 3506485) (lf 1153014973027663892) (lf 4630814725)) (node (lf 11611234469) (lf 1080980469741125716) (lf 1153049061915164752) (lf 11611234469)) (node (lf 128106595131529) (lf 8855392013067104190508) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642341) (lf 1144030862041382996) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 113810124955783) (lf 3228009) (lf 9002839860469435924516) (lf 113810124955783)) (node (lf 132503030833321) (lf 8855256897381701435422) (lf 132503030833321) (lf 132503030833321)) (node (lf 53331750412361) (lf 1008901982096457774) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574799) (lf 1098994318964588586) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671579275) (lf 774711505823563816) (lf 9002812842170206535722) (lf 10671579275)) (node (lf 8120639543) (lf 774711503206318120) (lf 8120639543) (lf 8120639543)) (node (lf 1826967) (lf 7822320309438543102010) (lf 1826967) (lf 1826967)) (node (lf 9445818464107209818288) (lf 7674512142180183867400) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 57728185999397) (lf 100066497888310) (lf 8560118010396182773810) (lf 57728185999397)) (node (lf 4362575929) (lf 6715398563727063498796) (lf 4362575929) (lf 4362575929)) (node (lf 1843297) (lf 1144019866925105216) (lf 1843297) (lf 1843297)) (node (lf 14020088509751603462204) (lf 9003074032256896827400) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 2617368583) (lf 3547567) (lf 1153022669609173012) (lf 2617368583)) (node (lf 61026049810471) (lf 131952335093872) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980235) (lf 7822239238048180518958) (lf 13758980235) (lf 13758980235)) (node (lf 128108474212521) (lf 950360685572194312) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 5436219401) (lf 3506545) (lf 9003056033251550101540) (lf 5436219401)) (node (lf 1089971177395601554) (lf 8265006123018195828766) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 114912858317001) (lf 7527136373262611120182) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203907735727) (lf 1098994319367241776) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 319523) (lf 864785697394393132) (lf 1153029268155433002) (lf 319523)) (node (lf 11585104750433446281242) (lf 7084387486198430908456) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1843417) (lf 954865383637680186) (lf 1843417) (lf 1843417)) (node (lf 68727597867093) (lf 8560036922513145774088) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 101716705222821) (lf 918839888039215168) (lf 1062950674377441336) (lf 101716705222821)) (node (lf 97926681115943859833552900) (lf 7600878308063751618604) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 1008916276016054344) (lf 1925351) (lf 1925351)) (node (lf 141304358904001) (lf 7674593210272011567118) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 13490004103) (lf 3359055) (lf 6789149506826970382372) (lf 13490004103)) (node (lf 131403384971431) (lf 7822176178857304195102) (lf 131403384971431) (lf 131403384971431)) (node (lf 15906480331) (lf 7379562416274619760686) (lf 15906480331) (lf 15906480331)) (node (lf 15906726059) (lf 950352989795991572) (lf 15906726059) (lf 15906726059))) (node (node (lf 1237015) (lf 3506557) (lf 9002803832771928522790) (lf 1237015)) (node (lf 3825508373) (lf 918821193724297246) (lf 3825508373) (lf 3825508373)) (node (lf 1745107) (lf 8855355989767643299894) (lf 1745107) (lf 1745107)) (node (lf 62129856716849) (lf 129749620613180) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1368103) (lf 94568939749420) (lf 7674674293757002055728) (lf 1368103)) (node (lf 4362575917) (lf 7527172394363048755240) (lf 4362575917) (lf 4362575917)) (node (lf 1810587) (lf 8265042170506912530496) (lf 1810587) (lf 1810587)) (node (lf 17114783987) (lf 8707655911099364409352) (lf 17114783987) (lf 17114783987))) (node (node (lf 1400875) (lf 1144019866924638272) (lf 1044942872669356092) (lf 1400875)) (node (lf 13893181639) (lf 9371783753541599313964) (lf 13893181639) (lf 13893181639)) (node (lf 7315693637) (lf 9371900864724097204300) (lf 7315693637) (lf 7315693637)) (node (lf 3293449) (lf 9002812826777043746830) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335431) (lf 3309863) (lf 1153055654555844622) (lf 1335431)) (node (lf 59926672416811) (lf 112163273244748) (lf 8707800059272789360708) (lf 59926672416811)) (node (lf 99135754527527676485861384) (lf 8265060173910305767468) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6912794663) (lf 9372026966613175435342) (lf 6912794663) (lf 6912794663))) (node (node (lf 1417349) (lf 3408225) (lf 8781442902787499622436) (lf 1417349)) (node (lf 7583703085) (lf 7084333437505344225310) (lf 7583703085) (lf 7583703085)) (node (lf 114912858267791) (lf 918829989817319470) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057823917) (lf 116009617293350) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118759605059732) (lf 900827138461597726) (lf 1153055656166457382) (lf 118759605059732)) (node (lf 16577405111) (lf 1144001175227400222) (lf 16577405111) (lf 16577405111)) (node (lf 974871) (lf 100063880609846) (lf 974871) (lf 974871)) (node (lf 132507057856721) (lf 140753864646772) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 22542605918217) (lf 878304194132918326) (lf 9002947953457562779696) (lf 22542605918217)) (node (lf 12282355871) (lf 954855488301465640) (lf 12282355871) (lf 12282355871)) (node (lf 1843421) (lf 954868682172563520) (lf 1843421) (lf 1843421)) (node (lf 17114816755) (lf 7674728314962298044424) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 13221568645) (lf 3506487) (lf 7674638249566820237332) (lf 13221568645)) (node (lf 130304007577765) (lf 116559172304980) (lf 1153055658985029712) (lf 130304007577765)) (node (lf 128107668906121) (lf 8855446056262632734764) (lf 128107668906121) (lf 128107668906121)) (node (lf 66527500509225) (lf 123153624793184) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 927828394254614662) (lf 3195245) (lf 1044925280483246116) (lf 927828394254614662)) (node (lf 1080961229026328744) (lf 7084387480700872769566) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6510223439) (lf 1080959576402952238) (lf 6510223439) (lf 6510223439)) (node (lf 110621361578709332567834702) (lf 950360688256548912) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14765211796) (lf 900827139132686376) (lf 9002839863767970807850) (lf 14765211796)) (node (lf 8120705081) (lf 7527055300772736909352) (lf 8120705081) (lf 8120705081)) (node (lf 9076798002143725928598) (lf 9371846811632964010042) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 111830139851395719213236274) (lf 6493992579054663139336) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 57727649128457) (lf 900827140340645946) (lf 1153022671622438962) (lf 57727649128457)) (node (lf 12953526449) (lf 7527055302971760164908) (lf 12953526449) (lf 12953526449)) (node (lf 1013431976714764496) (lf 8855355999663247949896) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1720444884832075870) (lf 1153055654153191432) (lf 1720444884832075870) (lf 1720444884832075870)))) (node (node (node (lf 11208302727) (lf 3293509) (lf 1062930883168141332) (lf 11208302727)) (node (lf 97318524510375) (lf 10939760760) (lf 97318524510375) (lf 97318524510375)) (node (lf 1679437) (lf 819750798014988334) (lf 1679437) (lf 1679437)) (node (lf 8855486620552901755048) (lf 1062965519663857672) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12013707411) (lf 3408249) (lf 1153051257985663012) (lf 12013707411)) (node (lf 3825623077) (lf 9371810767442782191646) (lf 3825623077) (lf 3825623077)) (node (lf 132505178595529) (lf 8855301946572114755638) (lf 132505178595529) (lf 132505178595529)) (node (lf 9372026984762366017742) (lf 1098994319501459506) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1368227) (lf 918828892922937388) (lf 8707908131370195288106) (lf 1368227)) (node (lf 16845856947) (lf 837761897721184296) (lf 16845856947) (lf 16845856947)) (node (lf 761883) (lf 1008908579166224442) (lf 761883) (lf 761883)) (node (lf 134706416615636) (lf 6789167505832317108232) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 128105521160357) (lf 954868685058244672) (lf 9002893914660080746552) (lf 128105521160357)) (node (lf 125908377215173) (lf 819749698234925100) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990891) (lf 9372026963314640552008) (lf 1990891) (lf 1990891)) (node (lf 141304291786944) (lf 7231889366900686536718) (lf 141304291786944) (lf 141304291786944)))) (node (node (node (lf 110512261111941) (lf 3490127) (lf 6494019616045590200356) (lf 110512261111941)) (node (lf 11745419407) (lf 756691607138664478) (lf 11745419407) (lf 11745419407)) (node (lf 14832771277) (lf 8265006131814288850990) (lf 14832771277) (lf 14832771277)) (node (lf 16846250155) (lf 1004396186398179364) (lf 16846250155) (lf 16846250155))) (node (node (lf 1237127) (lf 3408255) (lf 8560118003799113007142) (lf 1237127)) (node (lf 7852236837) (lf 8855364983772758523934) (lf 7852236837) (lf 7852236837)) (node (lf 1744981) (lf 7822347328837284118582) (lf 1744981) (lf 1744981)) (node (lf 62129454063665) (lf 17180549180) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 88859811084653856798556166) (lf 878307492130979886) (lf 1153022671488221232) (lf 88859811084653856798556166)) (node (lf 12953542839) (lf 900812292772921384) (lf 12953542839) (lf 12953542839)) (node (lf 1728715) (lf 9371846814931498893376) (lf 1728715) (lf 1728715)) (node (lf 16577781943) (lf 7674647250169005228040) (lf 16577781943) (lf 16577781943))) (node (node (lf 90068884532266470469812234) (lf 954873083104755784) (lf 140750642249788) (lf 90068884532266470469812234)) (node (lf 13893165191) (lf 7822284272944942678060) (lf 13893165191) (lf 13893165191)) (node (lf 15906709733) (lf 9371954907919625748556) (lf 15906709733) (lf 15906709733)) (node (lf 3178773) (lf 936826793187835918) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597579) (lf 3244331) (lf 738671706776043540) (lf 1597579)) (node (lf 33538393350181) (lf 1144026468625399884) (lf 9003056050843736145988) (lf 33538393350181)) (node (lf 128107132035271) (lf 9371864818334892130348) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257831) (lf 1008922872817385556) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171471) (lf 3514795) (lf 801730897652367396) (lf 1171471)) (node (lf 91882494649641645491191848) (lf 783713204902936606) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 8781650092566125297806) (lf 927837188803641390) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080994218402152620) (lf 950357389318963242) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1269787) (lf 1008895937332641822) (lf 7231916403891613597738) (lf 1269787)) (node (lf 12282388631) (lf 7084324435803647606824) (lf 12282388631) (lf 12282388631)) (node (lf 1777863) (lf 7600923351756606799930) (lf 1777863) (lf 1777863)) (node (lf 132507057660081) (lf 6789041405042750504968) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 57727649128487) (lf 918834390481076278) (lf 9003056039848619868208) (lf 57727649128487)) (node (lf 864793395251757214) (lf 1008898683830009896) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 794719) (lf 1008911877701107776) (lf 794719) (lf 794719)) (node (lf 16846250171) (lf 8560226073697495678984) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11074183301) (lf 3440955) (lf 6789203541226405904404) (lf 11074183301)) (node (lf 1433647) (lf 123156242038880) (lf 9003083092232709718120) (lf 1433647)) (node (lf 8560262138234951729288) (lf 1080958476622889004) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751456828358694338600) (lf 1144046255204139120) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 122889) (lf 3162479) (lf 140748494700580) (lf 122889)) (node (lf 1466419) (lf 8855274911780210950174) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 1144009971320455214) (lf 5436448841) (lf 5436448841)) (node (lf 110621361578709332299202606) (lf 950367285326413872) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10671546511) (lf 1080956280485314600) (lf 1044928579018129450) (lf 10671546511)) (node (lf 12953526455) (lf 6863008542915004121128) (lf 12953526455) (lf 12953526455)) (node (lf 8120901717) (lf 8855355991966666555450) (lf 8120901717) (lf 8120901717)) (node (lf 16846348531) (lf 7674584199774221926408) (lf 16846348531) (lf 16846348531))) (node (node (lf 92919941079177) (lf 1008913531397734458) (lf 140749434224690) (lf 92919941079177)) (node (lf 565315) (lf 8855220876281263800364) (lf 565315) (lf 565315)) (node (lf 843877) (lf 8855365006862502707272) (lf 843877) (lf 843877)) (node (lf 141304358985967) (lf 6272631653468280750094) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 13355835527) (lf 3424585) (lf 9002893894868871446548) (lf 13355835527)) (node (lf 11879702695) (lf 6346436652957855711262) (lf 11879702695) (lf 11879702695)) (node (lf 100344827939109294114947140) (lf 7527109347266800336942) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1925227) (lf 1004392886386851854) (lf 1925227) (lf 1925227))) (node (node (lf 5704425491) (lf 3506553) (lf 6789167522324991524902) (lf 5704425491)) (node (lf 4094058517) (lf 8855337962174994251806) (lf 4094058517) (lf 4094058517)) (node (lf 132506252353741) (lf 7822320307239519846454) (lf 132506252353741) (lf 132506252353741)) (node (lf 9372026984762097385646) (lf 1062965522885083192) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 88255274378863047984037892) (lf 954857689941966892) (lf 1153051258388316202) (lf 88255274378863047984037892)) (node (lf 138001260109995) (lf 7527136365566029725736) (lf 138001260109995) (lf 138001260109995)) (node (lf 1007691) (lf 1080966173472718906) (lf 1007691) (lf 1007691)) (node (lf 134706416615636) (lf 8560054936911655288840) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 128104984289417) (lf 1080969474624847936) (lf 9003056044246666379320) (lf 128104984289417)) (node (lf 117111747289221) (lf 7379535393577343860780) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990819) (lf 7822347340931912024140) (lf 1990819) (lf 1990819)) (node (lf 141303352131776) (lf 6567833601843698991118) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 2885902347) (lf 3473749) (lf 8560054952304818077732) (lf 2885902347)) (node (lf 8781442908838841073806) (lf 6862963501421172195358) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15906611405) (lf 9371810776238875213870) (lf 15906611405) (lf 15906611405)) (node (lf 68727060930637) (lf 116009483075620) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10671546503) (lf 3539327) (lf 882796790993616934) (lf 10671546503)) (node (lf 1499191) (lf 8855392005370522796062) (lf 1499191) (lf 1499191)) (node (lf 102762089264516544363790356) (lf 8265096208204882935862) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312604388730732592) (lf 1098994320709419076) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 100616656707719) (lf 954858789453594670) (lf 1062946276330930224) (lf 100616656707719)) (node (lf 12953510063) (lf 8265060171711282511912) (lf 12953510063) (lf 12953510063)) (node (lf 1663131) (lf 8855355995265201438784) (lf 1663131) (lf 1663131)) (node (lf 66528306077753) (lf 8560117987306438590472) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 129204361732267) (lf 1080973874818842696) (lf 1098992666072973372) (lf 129204361732267)) (node (lf 40136939708425) (lf 864785694777147436) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 112158508515404) (lf 16443613413) (lf 16443613413)) (node (lf 3473695) (lf 1098956382189092878) (lf 3473695) (lf 3473695)))))))
set_option maxRecDepth 524288 in
private def p40566 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5aa453c05f0a6d20a61e083e89037018c29b48158f8e1b620b6c687053e05b445b42c580ba062a0b6c8e31051059e0c381890026173c10741638c0e054e0aa8166800b05b40aa816302da054c00281550c0e1f847d28f5d1f160d241768f7710363df20b6c153000a0d1c0aa881502da3df44538f77058a3e9417988a8858b0554959416d902a4ba40a9800502aa3e940b68f7710363e2a0b6c1d71f3e179c0de8f4d0c2220540c88153000a4af40aa82c505820b9c797803f02da180c3048fa11f2e0efc45e8f5d251e198c0ba85c31026238c45248bda4a2054c002834702aa021c10648a99e5e00fc06b816d0b920b4240ec1552551206e1a38311059a0b2c39e80d71f4a0be4797481590363ddc40a8f8a903708bc7ae8153000a0d247c547e98fd222f240ac153000a0d1c0aa881501ae3cbc17c82eb1f4a3df439e8311059920560a98005068e055497d481191c220420a9c155029e05440a98f4d1eba3ddc40a81bd1efa3e2c17582ed1e5e3e9406b8353258120560a887e11eb905960aa81648fc308bc975400582aa00143f08165842205923f0c00502aa1f84301816b007e3e2c79782f905be3e949698f768fc300140aa8163000a0b0c7d292eb045e3d747d085ed257a3dac0aa85c90bfa3e7c3798f8b05c20be43d28f771e5e498c92688b525fe1f8440d92f08fc70554021860902d50b0e0aa860702c700ec0b5400582c63ddc9678815045e205496f81d71f3e06f47a686111f46058c7bb81911eba4bcc97882c3103a1f8c4098177000a4be47d085e511514be611d88158076058c7bb815502da181c7d282e11f151f9e3f3881491530b1c33188210b861fa445452df84224af47b58155007605b43018fa104463e2a453c15505b20b6c79788a71f493e8e0b18f77257a3e8c94781bd259f4b3c7be4fa3847e4af47b58155259e3df40de8f4d0492091c7d18f250cea022c968c22f04154b3e16a8f8a914f00fc303816c858f198c0f94163a5be3cbc0aa803f02c605b42e4924d0c0e3e9497c8f8a82c74b7c7978191257a3dac0aa821125fa3d740b18f7d037a075c9798f4d251e3e7c17f92f10c22493440d881d103e17442eb87350e7a1f843f187e71f4a209c40988a70bce05dc95380051e4a170c3328fa31f1609f416383b1053d0b1e37186d90f8e3e9a0b1d2df1e5e05540b1924d0e7a4b420b1d2cf02c60b1c7c582ed0eb23e92981c69d260319ac3368582a5e3084497852cfa5fa4b7c79780d702aa4b041658fa505fe4bcc9678f7ca5ff0c7494752f39eba08440c892bd25e54bf696f8f2f01ae05547c5835325f74b041658fa525f30bb41888f7ca5ef20444708826a5bf4b7c97086071f4a0be47c552f582aa181c39e816d001a0b3a96fc1631f160be496f52f3837a075c7a6928f1f3e18440ba88130fc62074978c1f30cc608ec7d052df9f4a4b4e39e8758a57b055411a92bd1efa4b4c79782f325bd4bbe471881ca5db06ec97652cb8376055412b92ef02d217142e392caa5df0024005818b0b9e082a976c23525d705540b2c03b02c94b7e7d2860725bd4ba630392e0a5cf05540b652e58c0e4b8e11a92e182aa4b7e01d816ca5bb099415c52db8782010c30483e4a5b30f04021860907cd4b5e0aa85fd02cd4b56470881aa5a700fc11a92bd1efa05540b6860725a33e94967c2ed1f154b362a5811aa597062c009820aa5930fcc2a88440a58f1524962c59b0a154b0e4698854a5831cf416852bd80764af295fc259040d4af60e792bb82aa059295cc155008618240b452b79172202e469880aa56b19e4048820ca567181c39e82d1001a05b2958c7e7114e170a957c67504154ab634492ab9036238445a52a985960b3400685c902d91a9e2c985470b6d1a8e35185c70d4d4a9e0a8804f049a05da3fcc8f50ff14a9630c8652817b14643fe88db111102ee05d801301794a7e39e875c9b7f3cfc7c582f51e5d36c694f8db11b6e12b46df4db1898a12e46d852a382b6049c09582d0a5431d446dd529f899612fc2598de2a5374a6c921529d809618440bb529ba48e1b9492452998122160a94bc73d252b17e43ab5293811619bc1074a6991b2236c424465d8cba29a4570863315bd4a4646e8861919a2182947cf4d1ed609047ae465d8cba29d43188a728cbb18d431b8b0e8cb719742e2865aa51b1c9c15d528b85220a145fd5289833e064c7a05287824a0502935c5a924d54a16215841b0a6d4a0e1a982d30bae083a940c67704151cfe04280890a6e160c39f85e30f321de23cec36108871e7c3ce85e2887b110c28f843ca4ff0f04282860507d119ce0aa860902d919c633986710b0549f622885830ce2128a93dc551023149e60938129004549de2a8811aa4eb225c321c8e910f5190632185bf0c8149ce4748896a4e3111c230526f88a6128a43bc15502ae07a23dec5ab0a6e1ef42c147eb8fd621da936c5a907de112c267849ca4d70fbc250526987de169c26a849ca4cf112c24052658f361d0c16846df8cea083a36ec6df0b9e1b7208ec207041604ac33b86790b05044e08e85230225498e3318686a4c3183433286baa4bf09ec0c7525d8656496e160830ca4b30b041b182fca4af1bac3739202a4ab49540a481431611495656981451b3d494e04280890b0549462ed85c7249f00fc0b6524d81ae0b3a925c14d02bd) (ReplayFast.packedGroup 6 0x6e47a253ad894a12dc2618bf5275a2fca9ebc7630ece14dc07c8bc8a7ab044c08a80f906894e561f79394a7a714cc08a53d18f0e1abc876d0ed11b9220644f8880a767169c9d947f5909e1fd29e7c8f510dd4f362d1876527994dfe0ac937ea79b1ac437e87b927834dec463535189de4d429d8c6370a8a01a41f684b3082943b637e88cb919a232a86ed0dd1f96094487653a182e20c3a598c4d724d52cbe47d8825919a2092593c78511cf2c9c4734b2da6de211a595d3cb0f092ca622585828f67163c3d94b2791d2235a3d9c78d0eca13b429f874f0f652c963c8875116470dac3d54b1fa7421e0258ec0e901f2152c08b4a5f89da1d3c280487b893202ea41ad3b1163a297c2d28835165a03e49e08b290b4e153c2dc8b25163e0cfc3e887d3022e2cbc5988b2b01ba03a459187650f1a2c9c276853f0b1e1ece280887b110223a444f88d711ee23bc3c087b30dca1e9a592cb1d16494f2e32188d6a7832c749e053b1963a297c2cb814516514de619b83b4963b4ec45948597106a04941cd8b310b462cb43b28381163e0e3458e87950f6a23cc47a88d526f22c9c29f93c9866e4f163a98784a76320d41c093b0a7871d949b252c789de4b1a590c30d16370d3c419883d91d220f2498c4ed079213f2497c78d26ed20d69e18b290b2e169c58d892f14be03c45978b21165a153c2dc87d116621e349bb88f911b620d449893c4a78f00c404e53c5a7862ca459085a70b2e153c2dc87d116622c6c597878d26ee23cc47a887916462cb409b937901ba2c9c276853f0b1e14029dcd3b9061920c647a8830a78724bc9e0c14514bd4e1646b8784926304ac92d8b1c925f2c844978389166124be9c28b29126224bc59093878b2e04942d680f50a9e4a1c2dc83b9270e04da9c2cb2f0b162cb42a1878d0b462c6c3b387b511e623d443c8895270a16c29dfc7510f554e160929385164e4ef62cd9378a70b2cbc2c58b2d0e9e4e129ddc78527734b7c41853b5a6f62352442c8f5110a14629c8c76f0ee6178a962c4ef25892136427884ca6cf037409b4b21963e2c84592c14314bd2c8658d8b2d163e0cc43b385ad27622ca42cb93b50a9e03d42db9287013e2cbc5908b2b0fae0a741ca8b1d06ce0ed4423884911d2236c47388d916464e2c3c285910a8a4d9a591cb2d0e8e1d3c9c84b21894a1f3426c84df09c22cc45928b231642168c3c683ed088e4ddc24593b791f621d64668874a76b4ec459485970b5a4ece2a785b8a763052458f53af8ea21e129d6c6cd07de112c24d525b8ece0cbc92d53ab8a8a18c43c353898b464e229d4c541098e16c29d3c4f30b054e9630f8656a7232c9c2779390a747494c01153a18a261052995c4ef2655200e4278802a73f0bdc852539d861a4e6e46d8834a73319fc923539791ea20c41865357a6ae23ca9cac6cd09351e663cc87970bc51d1627987970e89142e277850aa72717dc34f450789de141a44ec89f11394e46074850aa71f03fc9c6c3f30a6d4e2e3c883670f554e2635887b6a70f046c041805526e54e1629d84ed0a02037409281370b3a130c59153838b2e04da41cc84f10714e061b89354a6c34d8443d537f8cde082a9bec89526f723d4479537981d204da9bbc5a30eda1ed29bac76d26c94dce07380e300454dc61f78440a6df23a4473487d90fa1eac46d88eaa6db105c9b5c87b11d221729b4c8db10f94d9e59084db16454d962d1878d26aa1ed49b1c8e726c323a447b535f81ea045a939d27311cd4d7607c8116a6b7158c3d54801913e20029acc89d113e237a9abc8f510894d563c687aa8d4f169c353415f805e057a9a9c5490b3614229a8c59907a21422957c08704de4aba9a7c6270c4a14da97cc1570c4e4be29a6c5db0b9e015c0c552fb8c0a4bea9a5c5f70ca94d262fc8654a68f17ec9428658a68b084434f53438ba21d627bbc5d70eb136fe7c58dbf1eee001416e8f3ea5ff19bc04392fea677187c99d5337811e160a95fc087257d4c1e0ad93069b7f36fc7be8005266e3cfa9a0c5c90ca94cfe9518582a67b175c34f533b80ba063a99cc7190bee187c0e38654a66f0ba47c553358cca094403e81f4a667098430f81c705894cc605a805b0a6d4cbe06b82cb82b60b2a996c07d049a07d2995c5930a154c9e04593269f4b021c04e4dbf862236fc7d28f8aa653056c39e82ce90af224c42b532784b6082a7d2c15b000a3cfc17b8fa5059d4c962fb869ca647204440353218b92175c352531f88de11fc2c14dbf800a035c6df531d87e2110298dc5ff0eb14c662fc8758a62f11b42c153158cc61a2a989c61b0bc54c461db826505754c1637293049e5f1b94797530f87e6008a986c3bf09f60f32985c15b002a0b3a984c15b0b9e175c0c7801505a54c1e009801b031e174416953058cc21a1a97fc23304194b4e2fc92d2a5fb152429b52fb8a0a1d8297cc063031949fe020927ea5e7020c05a48af91a622ba978c6690d3d4b862fe92e0a5bf23d446a52d1903e1f9c95348158c321c2440a4fa58e7a3e92967c6030d3d4af633a8155011609d4968413f827e02d2959c6ed0c754aa633b8582a51f234c45c524f84224b821f4c3c108fa0fa27d1c3bf0be613ec1e74f9782aa493a7a6c31106893cbe330860d1e5d05ae0aa816a9e5f1a1c2e188b511c2228a0b5c5fd02d522f630188a982aa)) (q (ReplayFast.packedGroup 6 0xfbc5fe8bf509525222964d49927ae19444a7895109ba4b229ebd3d710694b26964809526e54f5e5fb8bff27ae2fcc5fe855109865222a4cc551292f04549edc0f529254f5e5fb8bff0aa2161c29d894f12a2167426e8bfd0e9e4f5c9f1864326d20ce446b88eb0f0a1e2459287650c562f746008441259204ac2d5879b0a4a4f6c9b953d78aa2044c08a83290a5214bc29993d708761e141e39420a91f523c5fb5493828a2a02a47cbf917f613342c3853b17fe16c444b88a110ce190c9b787f527c6524c5f9867f291e51baa4ac55f08c9524e2668551129e2544a49806700ea01e40379279106a0a6c04a80d30046051404f80f302822a02a49c11501320254a48c0f72821523e3aa8bfea91b4dec9e7878d0d5e1eec289848ea9170fbc05b54898e9e161c29d85b1282e226406e8893022a044c294852f0a660ca49eb8784a7c703749f15487878e1d1c283548589de160c284803d08da518aa41d29108294db61e4858d26da13faa40cb2b0a014fb69f68784a8ff1424a3ec03d07c951ee9ff87a6a8af515c47d547989124edc3dd5477815e4a1aa3ac083013951ce3218500a8e30404943546f88ca51b62af87a6a8cf1e343b29466a71b016c9c6546b8f1a1eeaa34c5170f09519e35787baa8cb157c3dd5463a4a60272a30c5e328bf1144362849aa8bb19842f2863d28b71a24a2cc8a31159515e43a848ca8ab1e34a29c7650f754dae9b584fca8a34e443e5544f8f2a51363b287b4a8970254011544987da122aa23c03707c551163a78631163d510e1ce8397072230045e493eb17b951062ff869ea87f11342c140fd820603f2a1ec78d0f4d50ee93a84fca8730f2427f845f286f21ac43f54359062496aa01c5870ea6500aa19c48f276e1eda9c7d38f250d50c627f8643112e16c29fdc58d07924fec27f48cf8fd6233aa17c0fb004550b63b2942b8f1a1ed2a14c14102620e82a13c67f0df5509628c88f90f75508e30283e4a8434f2c27e541f8896126a3b0c6b3091d1d6e3b085c90eb550762cb85b6a837111c24554198bd6492aa0bc5870e9e500e2d892750a014fc607d80daa7c71d5428053958c46063a338c6710db54e3e04f848aa65b1e543da53058bf60f9295fc7810a26104294ec44709114a2e35887b8a5131e349c45283806600dc284527d8206497e02c853681fb03f40115259a79e219239fc01d0e7d23d62c593f0823b056408e48e98a7a4f8a471c76d274123862d4927c8ce700ec33948db82b64a0a46cc32b24b1234e17c940291a3135c9ca415f8bea057a466c5ad271d059e0ac8166918b179498248bf84564afa45bc14f265922ce0ce9288914b0a34945489f834a4a72163c151058d05ce0a78172909f055c92f4177829e05da0bac14f02e907d60a881f483ef05440fb41f382a207ca0fcc15103f10f2e1df83ca879b0efc1e643cf877e0f3a245c5a109151406276850089fb13b427e45b18b3e16c23dac5a30f6904ee2d2813a8f6f168c3db47bb8b461eea247c5a1091d12262d08488891b16842464841909e2102443c89f110d218e44f8862800f234c003488d91c62232429c8e310a5202647188089147238c45b486b919a21aa3f9c8cd0fe5146646d85189127236c46c473791d21cda444c8e91111219e4748866904723a4411488b91ea222a41dc8f51075210e42188c49123210c4594859908621623f7c8930fdd170e47085c2911f238445f473791a21cda2e1c8a30b85223645285c28acb22442b2488b911a1592444c88f0ac914664448518910f222c28c47e5910e1462003c7e5000d50563088179829e05e29d4c59f2751504e1a982090bae081c00d82d08f73168c3dc535389de4d4a7d1c02d1f454cee0ab933aa66b054499a532782b24c9a162c15705894abe0ac92aea50f16b4943529382b24a4a960c15b25814a060ac9280a4df16a4937526582b6499236fc1590dbd0f861e083e087cf0f041f340db89ea036a0b4c15502d106360ab818c831f055c0c7420782b2081a2ddc5a70b7516de2d385b68b6b169c2da418b82ae062a0c4c1570311061e0ab81868a1313bc2844455878a11521f1c3c107c50f961e083e4893b16a424e45bd8b4e16f21fcc3c307f1083e0ac820e84130564104420d82b20832105c1590415127e2d4849e893716a424d44a18b521282251c5a909451f2e2d587ca9e7f001479f42d182b60b42169c15b05a50b3e0ad82ce859b056c166524d82b649320a0c5ad02814a3e2a6928e8e8b1dbc3a252ff82b24bfa999c15726654ad60ac92b4a59708a4965541180464dcc0798114a7c712fc9f1540f8b2e16e62d3854d0b7150362cb85a70a9a13842db540b8f121d445ff53ad8b564eb2a04c3f10a6d501e29a8116a80b16a41f78536a8070bcc17d90a68ff720f43fd53f9884614da947c5a727f121569478854a80323bc436c89f10d94ffe44088eea7fb05c488553fba6d610429fcc59509b616da9f8c54327e14fde19987670f094fd62ca93f389a212029f8cb270f5529a653483b4a6af037408b52dfa6ae0ed2437d2df10dd217e46d885ea7df1e1c9f6c8d511e723d42d188f30f694fae3ca9376a7d313d429b53e78d660e645d953e586661d9c3c353e38c6e01a41e48416a7c34f3c42d44ff89da13fa9efc5a70b714f761f6841491931bfc46c88db11914f6e2278582a7b3) (q (ReplayFast.packedGroup 6 0x4daa99c12b026d52de2c683c9296d54c62c594da905f1d9ca6f42fd8a0220bc17e552f8d0a1eb2a96c7670eca3462a95c76529e9536e3a894daaa53084c110821f2281549e10c821b22fd549601f95238c0e4b9aa90c0f124b520e641c9518aa3f0104414542587da5092a8ec7b92a374df42d855198b1a1402a8bc431083e14daa8ac61d0c3614daa89c6d704fd54462c38500a86f163423294370a01543e0a8821302bd539610c821f22554e7ea72950f273e46faa87c2e105ca42faa72d0db29ca4852a86c587099a23caa85c76d11e723cc2d848838c06542a41cc8391105542e11d92e6aa1316b42d583a8aa0f161ca4055058eca537aa81d1ab018a405aa80c53f29ff1d4c2c69480a9fb14fca7dc58d0ea61d9ca4044ff879213faa7cd3ff26a953de2c785911bd553d63a893ed8f1a4fb2a79c89d0b6153c63c293590b6153be3b287671a1d53b639e924ca9d70f24a4154e989b216eaa73c23326fd3b667478efd05ba3b62a72c2dd238d538e10185e2a9c320e447f54df8a7e1d3c2c79480905f220441754dd89be16eaa6dcb2716494e763b6939d11f153661f784d70881535e03c834101f249daa6ac3d901da4d4aa5fd4bf0871534e3f4868891e723cc44a54d18e9e1e12a1cc53d2871533e14886b10df9533605984a2a59f19bc96754cb85b20d3aa64c0870415531e36894c589a6127aa61c4c30992300aa60c2cf0036003404e54bf806e20a2a5ec3c50b0551fe366849aa8871d5459152598f321f2a912c7650f0930060bd81e496471e445914bff8f1a1d943d387810dca1eea5fec2630db52fee2ce858297ef06a48bb4bf590b2203a5f9d18f09f640f25d9c54f11491d8630083e48a171d84074850a929f04bc05481408a17253c3b08bb30b26153c284850b0c0a13bc2d3947f07b20274a4f925297e30fe429b4bb3929e1d84540c5930a9e1a9c23a85088ec3253c2a78761114b165c9ef4761a4b22a0407a8bff17ee1d845f9858d129e153c94394bd01ba1d545fe8bf717fe253c2a7876124b22a0407a8597250e16dca5e875501ce12945f9858d10f221fc9b4937b10d6232c4759443176622945f883e3079251b45fd84d90f9a1c3c3ad8bf518021ad491248a5929e153c2cb85b7094a503426a8bfb114a2fd433f86b30df552f608a803128e92ff6280853f17f952ee47287a6a91b028ca24525997fe2fdc3b08bf30b1a253c2a785970b6e5234286853d17e2135492c8bf4a91b253c2a785970b6e12945ff8bf70eaa1d845f9858d291a2fd426a84d917e22fec1e4867f296f13f4a1b8466a91b253c2a785970b6e12945ff8bf70eaa04e43b08bf309061d6ca4183c917e213845fd86a3014619fc8098083013a002405b54838b1a49c4a1b84fca4b3111c252894f09c22fec051867f09164964232540b90da23f29e5d3cb0f014f9e3c8888a9793224c42f85190f0e10540778329296d1d864a7928f17e22fdc29e8bff0b1e520c06e8bc915021d542808879279e4dec07a894f251e2fc42a785950b6e13445fa83ed09be2fec25292872886027c3b08bb29793520c5fb8bff129e153c2ca85b709a22fd4051858f251e2fc41f685a109be2fec29e84a509da4f8c43c93690eaa4f3ca4688eb091e122c600855f0f4e2ff4372940b27ce2f22a41cbf717fe253c9478bf10a9e16542db84d117ea0fb42d084df17f614f425284ed0eaa520c54094a3824a04daa49c3910171520e4a7854f17fa18c4a058bc901f2045408b80672906528aa05c32f01e21d9ca058887910e237aa42c0f127b724bc3b68bf98a3223e25eec751242925461a78841908223c24a7cbdd129e25445fc93db01d2152c2cd850b0a121814a58949328fe1d6493c80950e761cf4a4280230a5e036aa4fc73b0eb12fe65ee854b01d2166c9ed8bf90226045c941949781ee01ea5fccbf927b62f742a580e92926525c084949f00f5524e2cd850b0a1218141ef947ea7b72f742a580e917f2524c9ed8116a9272f742a580e926a2166c28483d917f2253c4a8949700de042493c809d01060504a49549797ba152c074949717f152e61978784a96f019c08d54b587de126aa59c0f9023552c603680f7022952be31983390f1151b633f946d08bd52b62908535022952ae01e83e2a95300f430283e6a94f0fb494e549f80aa4a1ca494bdd97ba2fe4a4f94a717fd50c62c3853b09760f24a1854a781ba2fc45fb85870a76529c2808643112e13242d854a78eaa2fdaa52c0a7015a008a427c05d109d527e5ee8bf117f22fdc2c3853b17fe52945f984bb079216c444b8643293d52965ee8bf117f213245ff8bdd17e22fe45fb85870a7616c444c889310be1d545fe94a30226529441a807300da253c4a8949ca4cf134c93354a580d218dc58f54a386521e243c286370ece20d41a08bc8a93f1d5427e548f891e030437e544590be224ca2253ad8c1220a2964c0f5250d2f765fc948f259201e441a8bf70a762ffc5ee80dd02161d545fe875b282e0ce49d687d923d52f765ff8bf9291e4b2403c883517ee161c29d949f17e6130c5fe874f0b62225c44c936f11264fdc5e48b2517ba0e34a4954a18ad204daa4fc94f12a201d4037949da4f252662ce8136a91314d408d53d790ea226a964d3d70ca215445fb8bff25925264252948917f9526e07a811aa9332fcc5fb85510882) (ReplayFast.packedGroup 6 0x48b691591910dd248b2b2dc7652aa956be36c84a2ab4b07440b4500d8d5e028c8064f4f8b1256ba7a3d5a5147922ce7a3965b116641cc0d48f4eace30f041e1966f8aa210fab36d55324ed0d661ac8582acd756fc11e566986860acc1de566785620ef2b32c5ab09e20f0c856c7752159598e8bc8ff5048644eab30d661095212ec4fa5661941212bc4f955b98a9656e2b2fc1250b0559761e283c328fd596e7a38f6d2126065c87551bb83a64b5a8d9c59b0a1142b607c8536a14342848d990ad05ba47428d9c2d705aa42ea850d0a123660ba48dd5659a5ce0ab4454565793a20f244ec4a3b943e281c1e48a3aacab573c34e866b0f95590629d85b0a8f7163ca3d8500a84f1314a1355d9a12645c4174917ca82f164c284434d8a0a0f9a1a5c34d0ac60d2a3d7c297282d1ea63d485550f5d505e34086fa9d4b028c0508bb89d3b150ca0b4e7b811619d4aec4e779cf63a74752821f1ced3a7610a96409cf73af473d82191d39539e04394e706f24bfab27d64f1891594e2fc8658ac7f0024765c01301393a26b1f8e89043e08947654e899cf6088c74443e9807a18041f456459d1e3bf410f8ed49d07591474156518d961b1c2f1564f98521abc6204eb39d66086477e55a38b52169cad1564d814a2beab25cf151dfa08947475649810e539ab23c15b02b20d82756cead1d4a086c7784ead84320894756489f829e227ab22cec3043e3b9ab21d5570c7559061098e80ac7f3bc475e82211d0158f60438206ac770c54b1cc61f031158de2d585a70fb158d62fe81d92c6700d40b45627839a589ab17c1df0e4a0af2b06c5ab0b4e1c9c3ed4eb983fe07f4b17960d031939f630f8e4d8e2a4d2a722ce7d1c8a39ec0d68e4c9c8b06cc0d38e449cfb3ae473e81a91ca158c621a807aac5f174c0c28022ac5b015c02a827eac57024c0115629959a0f2456356278c3e589602b818cac47198c0fa562198fa36bc35a8d8eac3f36840a28ad4a5574aac99a4e958c460622739c05d030d391e7238e951c9a065c73d4e479c8e064c0ce8e449c8f391c0d48e72ac3b028c639561b8cc21a22b0cc48524c1585e019807aac2b015c0c5561380ae061a74cc61f03153a16b098e851ce606ac74c4e85833e064c74256139cf63b1c0cc8e94ac231bb414f560f8aea15cc2d585ad07460e9c0fd8360ac1b00642f1560b809657dab04c6230315581e0258178ac0b16a42d680832bd1580e33281f4ac031bb4affc60d0c7957f61a983a2abf7013c12995f6abf3015c01147378e6e1f92afbc61302ed57d637195ce8d271a4c2f155f3810602daaf8c08b0dbd57be0bb95ed8c7a57ae4488818abd3015405b55e58c460b1276ed5e51dba3ae40d58e7cabcf0bac17790bcabcb579476381af1cf557960d381b51d090c2e85791df035645d2184c30b0a2e0c22af1c1ab03623d92af0c08b04da082aaefc02724955776337822d264d576e95b8688abb309d410545bf8b7e1704344503fabb240fc17a909cabb30b7c16e901cabaf1ad43db55d587da12bc24555d3941a282c01155d18a9e045a844c2ef05b24222ae7c6690d39573636483f5093552de29e94b6ab9706aca0c55c98a8212bc2d855c78a8257162c585b09e5f179479753898f2a4e22ae1c4b50d5e57043dd850f0a2616c49eb8488ab8323ec47e8875113a122428685b0ab7f021c10755bd806e17ec21783e4ab77097410555b981d214220d0d5b9215241cc0d08f40ab7356e40ca81ad1e9d56e67bf819721ed56de465889aab3f0fec3294f479e8e06ac0cf81b71e653d1eacf81b103323d1aacfd59f1e6d56d6ada913f216e084c8be55b5ab6a085410f907eab6b424c10c9122ab6719d4a644b7d8d9a138c3994b43972a2df45a18b91065e56baad8c0d705a556be2a184c129e156b68ac821921a156ae0cc819f211956a6380934aab4f05c441a55a5948218c44fd55a388f2139a87cd06f110643e2842d08521aa085c84c55a180e601b4011559f834a41b2acec1d125755516aa28ab0ab37355c1608d0aab3305145605597ab2e566485182f32035566617882ef2089565e8da903f05f64272acac60302a5213e311884eab27164c2a393deab23186c3bc558f8ca25362ac6c5890b61562e2e685df0eb156262e585dd0eb1561e2c484c10b61561605780a90045560e27195818e661264395557f82ae05540f3557d8b36141aabdc5592af3028c24555778a925362abac59b2a6555ce32386cb0e61117e2c8845eaae3157c2444417878e105a22fc78d0cfe151c2c986a7094a111ca3388f710ce4dbc22f94870f4d502e22386af08ca502c3dd556f8eb21814284556d8ca21102ab5d34f031d4d46274935109cd55a62298022a6a315249a855678a921102ab2c039007a1422ab1c0cb2309220e01d8882aac31e443d5555f810602e2aaec4d70d9a1cc2aadc5c90599556631e95579122203aa4cc125293155563ca88f2aaa7148c299843eaaa3175c3ae554f86d64852aa6c0f129c34faca70925aaa971d9ca6d55498ff60d3aaa3c2e1061955161608ac0aa872fd41e553f1825a4fc2a9dc12106d61e44a9d483781e254840908837100204eaaa0c78511ce1ebaa9fc49909cd54f6223848ca85f03fca17553b85822c6ca904887855a1a8a3c3c8870f0d54e6367872aa9bb1654a6e55378f2219fc3d65535824e)))) (q (q (ReplayFast.packedGroup 6 0x5c7e719814516214eee19793baa9f73454a7d8e28ae3b0cbca80571bae2a3532b8cc7472e2f152cb4b57158ea61402b89c1f106a15c4607496e72e1f4a0c08a570d91ce1e0ab85c74f2d454efe1b893beae130ed459687a8ae0f1accb8188cf0df55c1626286b32e06233ca1357038d6654f2b80c009001602d29b8c54d09aa4dc2b7fc299052a20d2a4ac55529295bf607280ed00455bee3a8867f0f515be63b285910f1a1d4433f87812def239c3d356f582b2021c01156f38c8e19343cc5125a12a549c8924cdd8ece1d9466e56f195aa363c66d8d29014620da7edc7510ea636627e3cffb1f8e08647ed55138baa05642ed9512addf44d43bf915caddb028c56656eb841a171c97356e9878613c429b557f8b9a1754329957ea84314fca1056e7933a152ca119696a923148ca4856e58a3614a408a5085a10a5b94110821322b95b968d2821b22515b8e2e385cf0cb15b8607980daadbf146c2948116a80f1484a0356dd81ee0192b6dc5cd0baa547c32a9552adb315ec93c85370baa0fe2b6bc15b02ae0c9ab6ac52709e60b4419354f381f253cc08d56d3a2f2460c27d9034a7a7147c9e956d1ada20ebc1d99184ada345dc1d891d4ad9f110421d85fb10515b362cd854b2d315b2e02a96c9806201eab63c551022a045c03c8344ad8b05240a18b0aa78b050c0a48afc9ccf14fc9e24e659cce399429b56c38aa22674074842902295b06a27879506c60b04b5fc8f7107a0d3ab5ed3df0b6e13843eb56bb89da163444456b9aa7a233c37e53d18eca4f429b5d36b08211e0e3c1850f0f115ade25e863126d95ad636894b4ad671d942c8875106e24d92b58c8d52d5f4deca2756ad81d228c45179372ad571d9435796a98f725a9e9db953cad4b3754b508d12ad47163429f96a2a1db43b4a5756a38c620f24a10d4210f114f9e09093e6a7771d9c9dd9520ad431d9c595569f8682046ab3ac53f2ce9242e485890d00455a76494892b00455a6e07b806f02295a664ce96970c0a55941f24b2b8a8a16341e4875316555a5e07492c4ad270d9cb4955518b8e5542b4ac7750ede0b3ab49c7650b1a1d3c9b25691a6ce537ab47c54d09aa16dab46c67f0d0a2a32b3cc591079259e2b45c29506ca0ed227fc58d09fd54de2c89536a807150ca01536d8a7a4db29fdc53d27f5578e0d795e2a5171db494540fb81f60502af3c2f32bcd549e1099526ac83161cb20434d8c0a0d32ad4c6192b5156ee33a95baab3b00d4ace48d18b5623420afc14d02bd22fe0ac88bead13168c3d954178a8e505ab43c33f01f25742b42c6af2ae21edaab4c4a1093e0fdcab444c7a752131c44d968391961bfa97ec4ef25f959e63a78b2b965613f2244c4af07da1222593c765164e4d52ae9c1310281570e1e085dd0b96166cb3c55b98f2a570aa85d153232608548fd540ba816542c17682f72155542e8e7920d05e242e2a79c521064d502e8f290d505d248329fac7530ea228e243ec75510f94fce9ff8500a47753cc477487d90fa140290fc59128dd285650a867f0d0a25a250aca150d022562808c6531e8e48ea806c5dd0b961d7a805c53b2a15281e47b936f0f4d27e633f89f38956502a4cec59b2b7124de2ee85cb0eb224da4a0d36f26a924de4ce8941201a17642e9859713e6281c49b867f0b721f4436b87d1003e04e400c80b720161d445138a5b014627e2805d013018a0eec8d24a07803e04e400c899d016e0f04b4089410bb2174c52c8a391452028c5d987d114ba1b5c3578753202927ce4ce89f314364a3c50387d1176527ce2cb801f027200644ce80b7128217642e9900b0ea227cc94785b914121f440518a1f0dae1abc80a500b803e04e400c80b7128240342ec85d3142e289c051809b12da2ecc34087d114b61b5c4fcc6af202127ce2e585d30ca6007c09c8019133a02dc4a0900d0ea227cc04d89f9014627d44ae86310d0248ea4fcd013201e1a04318895493e7007c09c8019016e13946d88a090146402a4cec941201a174c2e5899d0ca63f2490f8a1b13f21d444f9521f8b96174c4ce865307825a044a0893714b2281451c863107921d4c90f4fc987820f149fa49f387825a040088021003e00642cb8fc92ba627cc29f86312486487c3e88a3b0eca48863c08a2511a93f261e083c527e527e61e083c527ea285a49bc3c12d022504806867f126e280451a83c90eaa488249bc751126d26762a684d5283924de2e585d30ca6250433f859108ae0f04b40900d0b4a491c91d92210fa218c43198a3b13f224dc3c680dd06861e9cae888e501f24dec497899c92832934528967f0b2e28c42c7853f0e9e4ecc2a787d10b6e29544a084d509a227fc50a83c909fa21e4512d37b285925062cb93b30fa229542a785b714a22934b3f8a310e9e14fc27685cb0bba1d5c80685d9003e174c00c85a5027202dc51286d70146404c80a86b5131a250450a928f13fe0fb4a42837f1351250600885cb08ae1a14272896905463fac0658f27086a01e48078941035622a47e456818a8e164c283567f878217742e585470b2659e2b3ec74f248559ee1e085dd0b96152cb3cc7590a0d281e2e985d90dae007c09c8019016e172c3298a06acef1e842c1500d8b96176434f809b0d39281e52c8a5114ba28a45028631201927e64fc89ff140e1ecc50056758e9e51eab39d36f1649) (q (ReplayFast.packedGroup 6 0x4843c896ba861f0c3c3ea837d07560c3c46f867f0faa5f6c3a8875b0b220e0cbee853f299633143b380f1065e474c3c294df27730b7c9dc54cb8f22532cb3a57dd9a9654ec67f4941846a5672187c7cf12820eec1bc837729de5f6c3a885912fba0374bf0942d11ee23e432188932736297c6518cff01e20cbc471830f2a561e0c5c8977502de18ac03c81eaafc353bc711971d1a1d5f7609597db0ea21d6c2c8813908ae54cc089856d00625f7404997df2fc21e34a1688f70c864dbc3d597e3065e0bac52f8cfeafc745d40628ff0afc332cc68780a1065e3fc2befc05501695f763a8875b013a3e9400d8361059e17242eb92e70d4a42146168c3d17a614fcbb349418f9e5f6c3a8875b0b225d6ca658d4b1ab614fca16952b11ee0bac4a054cb82421e44591836b11ca474c41d94caaeb71644bad853f1c465d8c6a5575baeb61e44ba1836b10fa388abedc4572e595ef6074899d0686044c03c80372dcd5e861a197a0971f2eb4bde8b8ea75b10a421381ed0087010c9d657d99c5e5ef470557d781ba54ca1f0c3e307c24b6c01b85fb03d95f5638287ca8acb14642b253ef8eca1e549f757d3852232cabe8c4350cb55f3e01f9764af9b171c2e487a0af97035c16853cd8c624f32be4d52525b65a02ba0ce41189232fc3419740af8f5a0439c87590b8a1de2be2c7410ef15f0e0c3818900c24d3abe0d20d234a087c86a57bf8a8e4caca119416af7b028cb5557bb88524a0c1f257b9a3ca45d437991deaf6f1814a3e57b58122083abd9c21f21ad119e337820c88c7118c2a98466a79b0a449e657b18c662dc2bd7c3bd06fa1f52bd6c3bd07061f52bcac5c90f425e52982c4272609499693285829f2f18247cb57ab86c20ddc9264a5f8a7e297abd4c5f72d6a3932443c343077a221c92357a7892a160abd2c1330b055e8e303822f293e0d82bd0c2ad07795e7e0338b1f8a8a18c425e8b1eaf3b00bc2fa83cd10ae20341ba815ead6b173c34e56678fa6599a6b0c5911ac21d3c6178d4d2d6a38a2bcdc685185d5e663d2923cae8302847e34d618b2216946b097990d0a2fa40909740af333584b3a8a071c515e5e6808bd50d0a59d2bcac5970b4e518a7bbc5c71eed5e4ebbd931a940f1e34503574198865d0461757918ece1d945a657338ece5ccabc7c7910f1a2d6abc6c7652cf1478e11b86a2a3bb45cc8ee86ed23c55e2e1158fa4af13181401e8828af0f5decbab57858e9e1d6c9234d618f221e346b0431f86420c7c29b578385223142a5dc79127ce52eabc0c7910f1a356a8bbd17723d21bb48f04a07940e50b2bbfc2390d45147628e8582aefb1cf4b94577b8b92175c34e57798a8a5502bbbcb250c625c32b31c3c92cc54f9e2d293e6aeeb14fc2a28dc0aadf1d6c3a8953b2ade5dce6a597718a7e54aabacd53b16a55d3e3a885910b4a3314bac8cff02421e4459284ed0a7e2394477888b11025d3c27e83c919c15dbe22384a90d6a57043dc576d87e61102bb5c66f04115da62a4958eaecf0cbca9554518f9e5142bb2c60325cd5bdeb7b8784aec71644ba157618d0a0dd43d4575f8b8a22a2baec60711515d6e6ad8d4b285a4d8452f5759998a5d0c68757578bfe1d5aa28c6cd28a15d568a3912b043e421aba9c3f709455d462cd8582ae7f567485f556f987a5cfc5d052c58b3655bc96254218c6e16341e49420ae9f111422388d119f15d360588022aabb219c230545191a255742be84510c965142ba5c56b2e9315fc09b5747847a0272ba2c5430b121d4ca1d57438ea228945915741ad7623dca16573f82ba0dd485e573d851246aaa97d4fb06da07c4a97573b90760d42a7dc79129f55c6e0ac823caddf1a442f14b7d96fa1caab5ad42d0f1a4d8ca7d565badde455aa97c84106a153ee1b6952ea87b48048aa821d246550c63a786852879500e342846495bf135cb5a48df95be237c6ce943101ba03a4a018d94a863150c2c480f508ae130c2d88899112650c466b87672d8e0cbc73396cd1b2950c61c6965a91bf0e041bd83892e761d9c46f80dd01d250c4b8e8e1ca86303a406e87670b12150ca1884c30a8616c447988970f2a190cb8d5431865e53ea46fd73b0ece0e241bd88df1aaa38d4719832f29c21444a7a48df88ae5cec3b3973d2d9a237c2a185891baa389ca1d943105e62caa46fc767065e237ab9ec5430b120e241bd855126be0ca446f8d5f2e6e390246fc5430ea2237ab9dc38906f60e046848cc71a2a1624b9cc5430eca5cde3ca9735898623cab2dcd250a860e6cb2d8da8ae671d9468a5731934e26a40114adf95be36740a28ad0ae3f1e3447948df91be1e1256fd71f0b225ccc58385432e6252e4557833f01f22c7457f874f28762b7c2a8811701ba500e2619402ae63150c46fd73111bd52e63b385430ea252e2b99c1452e660cfc58e87510eb6115cb9a87d523d60ce45cd94d709d6372c25f9236ae6b0e0cb99c4572e6605146848e3529de0cbca7a853f1c3a5cb6074972cae670514684953b06fa3552b98c89d09865632b97c76729715cb64ce859b0a965a5cb3d93bd007a1814b7387592d36177c93c572b838a5c8e02b807aad774dbc32185910a7e1d3c27e97232d7550ee25d83c9287616c2b94c6070eb15c9e24f84a307de13aa512ca2511c95c962c88b24ae4711643d35721a6de219c2c8868528dd) (ReplayFast.packedGroup 6 0x1f4c2d38457022e044cb6f80f301ee1cfc03a93830b02518c49b96f524f217340aa8b998bb61a741dd823c8e7f0d242a7811701ee5b240894349863e165c2a785b7094a2ecc3e987d10b4e115c1a48b99020a01e403684e51dbe1cfc04982ad110e4dca39fc3bb08ae5ef406e807916e21a8c0828edf00da4cbc073875b110e114c93c873f1ac2354c2c1473f82720ea45b88e410e7d3b7e2e985dd0ef25ba2720cb7108ae1a8c3ad8d539aa61a0c33f8bd917da55346244d539dda3c3c1768ede8e7f115c04e801f0d461d6ca3197cd25ce07949a782790e7e0faca0590a10d0619fc3728c3327f6303a5ccc31f06924cbc07380dd08ae5ef42cb854f17661f4c3e885a70272046c07780f717325a3c720864f1aa6024c15680b7075246bc49b9410a35f055ca8951338bba17641e296769aa71d6c6a992e722660a9c752c6dd1d4944ce3ad813903c60ea413c8ea588ae1a8ca0590a10d0619fcb274e4181ee14a407388772ce2554c9b9951f01265f34a314b998a9e046c07b80e717661f4c3e885970b6e169c5cc8d2f0ca64dcc27280931c81194e2e685d50ca53906299852928c60274be68083254a49ba697c5cb0ba6194a5ccc54f023603dc29980e717661f4c3e885970b6e21dc5cc8093055a50440f583c50752139413b827909452e662a7811b0a52039c5d987d1173207b497392512f292e6643b854f023603dc29980e717661f4c3e885970b6e169c15384e51732114c697809d2cb2020c0f493950945114e1e2845326e535862bc93b89aa735846898d5f29c23902697c0f70a52172cbe6937308a6160a5b8cd611a26389c19796a48693115c5d987d30b2e153c2d381132dbe52c4039807927061604a3182ad110e24dc93c431f86ee2ecc1dd8b7117661f443e99687067e0dfc07180dd163a1d6c07c854f0236165c2db84a50b4e04cc18f968f084210d41a48b8f9a5e14fc3a995190c86235ca578b8f0cfe5e3ca3d4d2f96a25f6431983390ea2477a5bcc1390176115c3518fa52576502c33f868318525d0475296aa869303741a448e181264dca1a4c75b16f2417c3a987630eca14dc5d38cb905123b3a18fc0dd0eb6129422b865b2c2e5b2c272801300b2015cb6a927d11c20c7c3b18777041e1b64251844520be16943d983490a7e1d4c8cf923f0dd250da1a4cd2f16a2151419c8d53239a44cc1a491aea0bf2de4a808339174e2d54bb18ba496f338a471397631a992dc62a78bb30b2e16dc3e887d32d0e039c07180dd01f20cfc08d8b1d0b4e04e422b94d700da13941dd888706fe2dc45bc84570d4602747d29397037e0734033875b20be56d4a0593f78cfe303cb5b8c32a72f5b549cb925327735454be68652a0bf1d6c31586311a5e417c3a997b905d20b549cb831d037e428a9cbd6d503ca494cbe692e6973304a493c80b516ed2dc65d987d329ae115c2cb854f0b6e139419f8b1d0fa25a1ca5580f9023601b407380dd02720dfc4438b7116f3024c05a937316ef174c1e185d9078a56ba5b8c457013a3e946b08c410106389c6af8dd5196e0da4b314b51972e2e64bb18b5086171d4c69785451aa62dc419c93ef06161d447174b71972e5be45cc47b38c6218cc5b88b770f662de26a9cd512df2354a82fcd2f0a7e1d4ca8c887926d24dec47596fb191a34d49c48ddc9a5f371c69797631b913c662e685d50ca922f61179524910f17342ea815702aa194c0f2430f861e5f6c78c88bd110e5f8a45ec3ab1e32237cbed875b061e221c7108e3b0ea61d9482f80dd01ce54041948339077a5f945cf48878756237c3ad84570ea219fc44392472ef64e5c19f93b901ce493445e939ea7734854835888305ea436a9cbd247242a0ef48f591e32add3c66bed875b061e3c649cb8e210a7e1d4c9dc8343067e2e7c686952127ed4ee68f58383065e34329cbcf192fb61d6c18785910ea24e5c06e93b906520cfc1be974f2fba5fb63b3975b8a7e52029dcc75123d60df41c1832f2e9d4e5e18797db0eb61d4490a8f1920d60e0c9cb83292771540e004809ca7731d441be974f0ece03c4bee853f27721e129cbc7512fd93c6618797db1e32388471d876520be0374a80832906720ef41598b9ea0bf0c3cbed875b1c421d4c90a876520d6417c17582df067e399c68688d501e24e5a78cd7db0eb60c3c3a88f191e2e540c06e80e72fde0ca41a1833f021e042ca778fb729be0edc5c8975b235606741bc97c3222d5fbe90a83bd23d60acc15892bb2adf0ba486d5503afb61d6c1878751027241acbf683b7235655bc1bc95030196020cbef8fb6aadf0c3cbed87510eb641acbf6833f076e46ac1a1832902725d3c1d4956f2a060344065809304e209f491b8fb72c5a5f82bf6d21505d647aabf5c333051245d2bf4c4a30e1e1272bf3c0832fbd53fe2af8460861f0c3ca7f97e30fa95f9622b82ad054e1a8c61d8cb10d060284a3a9012afc75f6c71083831a1a1d9c1978e672a432354418952106fa3562a7fd7db061e38843a9858d0a7e1f3c71d87650772417c06e94812a320cbc43c8d0d26f60ddca278d58a0bf1d94bed875b1c42417c2a887650ea614fc0898079022e2e7c07780f90672343473394ff2772474a82fce210ea61d6c22b94ab1b9e0f2459591f505d6417a187c3b9061d5f86b6584d7016d55be975956ead77154403d54cb8b4a))) (q (ReplayFast.packedGroup 6 0x14fc342936f2736364c2859355061a03a4b4b82bf05be0b74bd19022882f03e41f085510616105c691838f061611146c9853f07c236846d194d716ca145e19c952a888b0c2c1f0855101f2105c6918da109de267407496970c0a49ec3ac8b650e720ce4a028d89088a0e3c6d14445895a111c3b2878d2a561434a3c86b5071631da20bcda10ea21644ba18b231b4623942d58775279e105c6c9875b09da4f9c22284471b12501446887df1e2d105e27792fd280a0facad78d8887c30c2c6b785451b42115c3a8841716ca0f8466a8767065e59e4b668d92882f12fc2a2833900d218dca1087891b2623744ce8861082d0f861858da10ea235bc25f85450b22115c1a085171a46593c6c9875b079213f495f93690c6223ac6ce97610a160abc1f09229071e1f62b27c59b0a9603a4b7392832d49145e1a08751097e15142c8830b02425d0c5918da311ca23bc47583990ff2218c440889318ee028409d85150a2e2c743c2964f1b255aae2c1808929214afe2a292bead4b03e41a08118acef0ce45b256718ece550293dc0f900f20d0493d56638b224e2ab2cc7510ea63882b27c5450b1a0f2427e877f082157664498e66ab5f111c05194c0aabb1634256844707925234aae8870a7df1d94090879527de513447b88f9107a224c3c082ed05b60d3aab7c6d1093d553611e867d08c94fde96d93f707c921be2a2948d10de1e1295fc4fd10fe190c43088d7257d54be44995218c661e0aa89c67908a953ee2569270a9d3224ca3454c1895a122aa5fd48d10ea23eca16548d897e111ca46548791de21b4232546f8a9a0fbc26a843aa61f0f0c98753fba6de1ea29fbc60104794ee6433936f28dd4e5663a939518f94eb626282912e0d4e5eb67803d08754e562c6867f0e9e1e14b7b88d710ce52529b8c59726b7151cab297bea53315342cb96bca3bb13541f7854d297e4dc28d7c29118dd4286449885f0f12521c2085085812603f282fc7cd29d140fe3ba87ca9a573484695978d1a35404e328872c9db73484692970b1a353a9610990be9c833484bb18d9a9aa74a6408e4ce78ece0cc43c24cdf8b2253ea5c7c74f0f552de63c885912a5d2d4616f935a968f04a42c1495190ea21fa49fc5c526851ece8e982f5215d1e2e81f90a7235a0b8c824449392a22c8a187d5c32aca49e2185c30f17660ee418543498bb60c7e34e823c86172ecc1dd83490b2e0c2ca9980e701c6037409584572e5a0c7c5d987d30fa2153c2db85a70b4a0de43c581051dbe24fc0498b47092601bc210937316a20554b8d44938eb6115c32d84e500f61ecc1fb8b511db614dc24988a90b8a17243bc44939db608f4a0595d906a60d6c3748583092642825a3c0e701c60374b998b4700de5ab4b8e9730968f1d6c32d8815168e0ce4a8091df0c6e370a5a3cba5168e2e4c19794de96a35decb249395059e14dc2bc8360927f1d6c06e84a508ae4aec04e80130106585c5a8968f16f11e2e2d2830b08ae5cb41a483790b2e54cc07380dd063e153c2db8bb30fa61f442d38139023614a407b97c30f16024c8d780b5171e196c272893f11662ddc3d993732bb20a444994b8f81ce5b6ca488b712ce124fe32d84e511662ddc49f93728f170de43ad85a70b4a115c95d8fa5013a518c041835716a21e2cb478ea48f17196c3d98d528693115c185972d0eb6165ca9980e701ba0c7c2a785b7094a2ecc3e987d10b4e0eec1a4837900ce041403c806d1dbe221c272937308a6024c04180870d46193c3c581d916a2339ca054b5188ae1a8c3ad973316a2502c689868517a91e2e22b86a301ba04ac0f292e724a217142e486d929820d843c58b8f19be339e34193f699bf47741978cdf2d6e59d46734cdf99be313c9e68d06971f5ccc5c78b5188ae1a8c3ad8815065e1cfca808b50971f5e5c6894b51af36389a40ac7510ea6389a39fd1a5018a404a327c18f07ea188c25143498a9e046c07b972d0b2e54cc07385b717661f4c3e885a702720de41a493ad2aa6193c324818f03c605549738093126e52421a4c379023603dc29985292a6604ac44384e508a6160c3cf834925e6128a1a4c6d9102a188c0f5430b863e165c2a785b7094a2ecc3e987d106921cfc06e80e906165a3c5a884350eb62e3c7204d61a69e06325b8c5cb0ba619525a8cbb30776153c08d80f70e7e039c1a48b512576024c8d74b5197661f443e9831f06921cfc06e80e90b4e165c2a780e706165a3c08d8e4108ae5b6c3ad8b512f52153c08d80f70b2e16dc2528bb30fa61f44a0589370d0619fca08952d2fb2024ca80832f17b12d4607b80e701d2115cb389553282249e4a8f80930c0214a43ad84572aa6547c2e297cd031a160c45992b5106a2d443a9908486172ecc1dd85a517661f4439f80e901ba0d243e9831f1ac2039c2a7932f16e2024c82f87b30b4e041432d80e306154e56bbd8779254b1714b5a430b9dbe1d6c18581551152008c2e285c900b21de429b8edb9dd23c241768eda96e3196c95d92a516e135865d987d10fa60d2439f80e901ce196c18f932f01ba153c08d80ef01ee3584049905f235e4a961dd85a50f661d6c18551af82aa22a42e5941086170c2c8e0920705ba433a82fc0e901ba3906b99905e9ac31d6c22b86a325762dc4a0586830cfe2f645f694e11891354e45995b510691cfe2cb854f1766) (q (ReplayFast.packedGroup 6 0x4e82283c6010bfe141ab8dc7512e5d233e35988ce8f0f1d9c3c3570b8f961b3c1cf57078b9e1a7ab7cc8930f012d8e5b1886f1b29525619c9494adef3474a9d8cceade32c9466056eda85a4d8452f56db8b1e21f2420c8410f595af62ed869ea9e30dd4a7856b586da1eb2b56c7230fbd5aae02a8022a9a314fca6856a38e9e1e12a36c59128d959e62a29678ad2f1d3c673569184a207e2b27c28d053a32daad7c0a31941563e3a7938aaabb1544b4d8022aa83172c01153fba7f6225a90fc86726de487aa7fc59509be16daa7ac0dd29bd53c634087a8a9d3017405a505fa0be1b3426c856b0ada126c29887caa94f129ca5354cb82564ef2a5fc0dd14bf163c52f54958c6e1e0aa46c3d1133952062928582a8d3151431883ed09da1e1aa18ca690f0550862c7938aa837163cbbb5409a81236dc31b8b80a81318cc3188b6ea72b13442db43dd8eb615f42b6949f07ba17fc24053678abe154c9df535b9086203a995c58b2143150ca7848cf8dfa233c2474fef83ba196a78bc51128d1218e28894e8909718c42a288932142144c9d547eb8fd6212a3c2c4bd24f50c3643880dd28e50c2e254941a857f0afc18580e908ae165c9ad854f01d2115c4ce85970b6e4cac30297bb078213bca6a854f022a03dc2cb85a71e2d0c2e0a1830d057e2ecc185878510c5390631893ee90c734842a78d991fb61644720953b16461f3466988ef11d6365407c8863112621bc5b194d7068235b4bcf811a90df0ce4a9047858616050c3ad8fdb02860c2c1868d99057e153c2cb85b7094a2ecc09c8fef19a61d9c19793671ada151443787851b0e237426c88cb0fae3654318867f07261bfc1489394a6cf36642cb940d2d1e5af46ca8d870cfe5bb49d6839318e93fbe0a1830d0616366415f854f0b2e16dc5d98fef1ada4d9c1c787d6a6cf1f3426c8d9b297e361a7f7c0f90a9e165c2db85a7281a535cb5e8d9516c633743ba829b0c663b3ca8b919e9e2f527c3ac85df24f25aaa695c99d2dce03a401b811299bb0e4c15d48e98c625ec2186c30d057e2ecc18587d70616050c18688e919ba13dc15f854f0b2e16dc27084d91a563f6c4708fef1e2e23dc4978cd12aba333278bc30b057e153c2cb85b7061a050c27b8fdb1fde23a466e8d2b11c2163429f864326de5464175935491d30afc1868bb306161f5c15f80f90a9e3c5c194811b00ce045c06e8143061a163429f84f70b2e16dc252830b09c213647ed850110f221fc9b493cf10c223ac7f788e900da50241e4841307da363c4e989d526cd50262c6853f01ba14049b488eb1aea272c4e69367a8624dcc049850a91d34d9ca4688e916c14d9e19c8b5c9e2f50243b28143061a0afc2a785970b6e2ecc18587d71a57163429f84f70b2e13847ed878511ae190c78b83c91aea536c9b38d2aa8131d4c186830b02860afc2a785970b6e2ecc7f787d6a7cf49e49c14fef89c213646bb8d91079252344a88f1687c30f2478b430d89ee0c2c0a18fdb07c20c340a182bf17661f342a785970b6e129418588e11db619fc93d8fef065e16342768cc1199a52ecb47844719a13fbe15f854f0b2e16dc252830b17661f340a1830d07c23b6c93d88e10cfe0cbc7f78ccca4f716341e48631257d3fbeb478cd101464eb41c98c4c9db70cbc66b48e1865e336a1f0c30d02860afc5d987cd0b1a14fc27b84ed0a9e165c2db830b0eb60f8447096a30cfe3b6c3c894bb2dee111c3b38cd109aa333276dc8e12d4619fc93d858d0a7e13dc15f85970a9e0c2c09c8cc11db61d9cb4794812d22550468f80dd0252049c16f80a32d3602dc1658feea4f70afc2cb830b02564d9cb4888710a261d9c666968f2b5e334258fc4472981238629f82bf0b2e0c2c66b87672a761e14692936711ad0f861868143057e2ecc3e6853f0a9e165c2db84a5061604e46d38cdb2d461d9c6ba87852d1e23546c796f1279e028cb81839318f90c360a182bf17661f342c6853f09ee153c2cb85b7094a0c2c07c87752cca3f6c1868329022e046cb6b80dd00ce140443f864326d2218443588d711d60f84470867f292a59d2470c3392ec22d9c285806d11c10f866d38339163e2daca6b8d74861b0c2c27b82bf1766050c7ed80f90f9a1634276854f0b2e16dc25283e124f65a8c33f838f061a532c3c894bb11ae59d4223878301ba18cc08b834128110c3633f853f09ee3b6ca6b830d169d49ee18582bf0b2e2ecc3e6814307c213dc7ed80f90b1a14fc276854f0b6e0e3c6928791164a0dac472887d27ce03742238117068249ea9b3c12b0a7e190c9b3951887c313dc7ed853f0a9e16dc2528da72d4635d4a6b968f16d6363c1f086b3073231f2a04cb5d2d1e2d8293dcb671b16508426a8d70a1db0dc4b7d42bf82860afa78bc53f0b1a13f25a8c87910fe4dec43594ff0f69232603c958e8f131ddca04444585322e6a20bc22f1f490f86319829b21d90c3614d94af0c66232215fc30b082e3354078876707c236842c889dd13b61d44197953b1a460afc2228d931cce540446a88d70ff220c49b7839318ee028409d8b51061911163cd85ab02561544277899d0b3603a4b4b94d50c0a3ddc3ac93910e7a5b842228093261e008c07b92fc888b115ca3142bf8616105c66a8da12a76348c095832f0ea203c43b383e10aa216446d187d9125e53d450388f711f2) (ReplayFast.packedGroup 6 0x621633f80a3088e1abcc1d985590ca119259dc12501ea4ecc59d83b916d262145c68141013e2ea42a79883172a163cc2a87d707360d12c43c0552abd61562db84a529fe50345c18b75088e0fb4a60887110ce615259dc0f50282027c9d9854f0b6e2ea408d811700aa585c947968f09c22e0c5c68ba30cfe4eb459d8385073a1f5ac42d2c9128a250c05780a902922e742cb854f2d1e03d49b996c90229525e08b94970225620e4ce988301d2166ca518a75028a2e7423a86a6b1075c5c4ce860501d2166c2a59883173a2eccc3f86a72f760ee49ea588381d2166ca519881828a29d2c3fd717133a1814074859b0a96044cbdd86a6a4fb16ac3ba927cb0fb03e4074854b0b3604949af814106220e5c08a80eb00aa610a98ac21b262961ee0cb81a921e1411ec3d904720460b7c852504785ea0b74823587ba17e417417191beb0f33e5420591f6b0ef007c008809cb0eb0074007809cb0e700bc404885302be1a0c1e5587188a2128ac37c015003602e2c36c6ed0de6491206cc2cb265e036408a586ba3060b7c8b45869a54a4d2ac33c6550d3a10fc336866b0a56160ac32c9bf134a2904522953b1241618e3a88767265561863f188a90bfa10fab7dc7512df5617e045820eb0bb1d449954a958ece2a6454f8a95065e3d3a9d4c5430c624ea49ac8780b0b723bc44e9640aa830554aa088a8a1f300d40b550dfa1ea437c10e821921f161660458206ae1f5c3c8d086eb23315c3e37786ed245d03ae2a580eb2e1d615e39e82ccb0ab0f242305853a76e123ac28c12101e204eabeec59d2fb9613e2f28611081a1bc431e584d8bd2227cc25c3cb3093214c4094c53853a314ac23c5972945611637187b12b2615643eb58438106008c9f897deb08319dc10650afa15e428c8de82e9236942be85790bd05ae474a857c2d505ba42bac1fc14515696036089811b01ce14a429780f7301960f62d6812529792b160a28ac4b0774f3c9bd848cb0730cfc58e58378b02049c9d15835824a51d40a0425582e20952c19c49b093e0fdc05a5831809e091c0bb582fa11642a40cf906ea03b407417390ae97e34d3c5f845638162138a104c6770411157627784f30ebd1236247848d0a2651922adc5f70cb102f605e87b511f223f428c88010aba04ea05ec5630ab602f409d582d8f361f2a49fc5f9127e1962812c2f505ee0b7481290ef29da4392c14c315305160ae20583ca8dbf0d4c36f582984ee06f40c3504d85960b3400a85d1031d4126824904d05ee4072bfccbc52df35acc5e055318286142aa90c75510fa143c9b254798cf2082a7a7c5432a612f262c585430eca50b44798a0711f21bc4b7c4949828629ec3a7853f12922ec41c68395175e2f1467393b5125d252629f874f0b1e050c53d938b11ca23ac9bd8893289e339c5e2839b175d251e285814314f62edc2c8867f12922eec3a7894711ae4dbc9c587a717621e341ca8bc492932edc4a48baf2e321d9c28583310cfe050c53d86e31e9e2ef4ac987d7072a2ec41b3829d2e1125265db867f0b221b8c351850b028629ec1c68bb1066e0dc45928751239e23ac1a088932a4220d24a3c74f0a7e339c3c29521175e2ed4a6b88348ab32f045e1878d0b46153c3b297f917761a9c2528947251e13445da8bb90c621abca3383ed11f251e42ac8bc8928f16bc4a48947176e0afc9c38a7aaff32f0c2c7874f2d1214fc06e9687175e1d944978a0711f219fc4498bb70f024a3c3188bb4af6b162cb5a570389565c0aa88c53b2a215dd629d97f8ad37150cbba44ff8a7a13fa096c5512d3503ee09680faa61319e4bda5307863a09ac1a993072612083a5e4c54517913ae60ab8eb8a91f12e4a4754458a7a5112a83c53f2a0d52162d19484b04f1d546a758258146028464f58238b1614ec43e58218f4e0bb43d6581f89ea13cc16756858f72144cb42581d8b16161c71554818b52112c2699481283d5c562a19714823301e408c578d8c625e32aa9c03b082d04662a895530231606e5928d1cb0332c9462d58178e8e5c5c7ed58158b162c92c09c29d051a319aa5ec4f12979604636694c4aa430ceca90580f8ea6382ac06d2790b05602e25b8d6ab01348348a2821723055f5638d97d4b00f0da469458058b164d52c01cb231a41600693e807aafff1d4cb9757158b0e5c52bfed2730f595fee3a887531a095fe62c384fcad6b1e4434096b4a75f0cdc9d757f78136142abfac5490871531622594c4965316a459457f3a3aa479c10e913895bf112c56f54c78896531aba6d2010f4a48ca055c0ab2e995fc631e83cb2fdf214c45657e58e9e1e02bf1c44b099e52d2beec4d3089657342d483ef28be4e9c34a83d324cd4e9e2f18443274d5f6e22584d328fd5f66ba28ddcaf7f2d2c3198d12898f18c426353cba7961402bdcc7530f094e8e29480f727455ec61fa8536aedf1624bb757a98ea63d3aa44c52129114f9631993e4af471acc63a579f82f6078a43bc65310ed5e6e3008828af2f04acb2357959aa6023c10543df8a9652c428483df00455e360338414869b01041a6417f82fe0192bbbc1eb03c61934973576390862062bb0c2bf16fd5d3e01f92baae87228c46054738ea651ca9ddc53f0ea64eeaba0c19d2c154b1eb7e92c6ae6300fcbae572d91aa1e02b7dc86f11ae4dbcb7d571d87da129c20953a181e2))))) (q (q (q (ReplayFast.packedGroup 6 0x3d45d987d128621d1cb8b8bb30fa21d546cb83711fc52f0e51a875514b12f060ab815904fd2ef65d987d1250e1d1cb8b93d081d7398c2a78597283a16ac075812b0f360e3c2c18fe3277a04dcb2394bd011211ac3ad80e701c64e8c7f582e11fbe4934b4a85d70a6e124422a40eb9cc62ecc3e887cd0a9e165ca0e85ab177a03e43ba9665250e14dc3e387c11fd203ac3ad8bc11fd62f0c5e286b327a21d4407c8e63301e0fdc248858302524dcc7dd811706220b9c7ef53d1a7a250c658a81431b554f463aa8d9702862c025e2c8151c7a1d547124bc382ae05647e5824f1fa52f063ad8feb177e329c3aa8cba977f1d443a98ca881d703e4b618b1d01d203ac1a0980102292ef65d987d117772ee4943839e977303e407a839e976f03cc9d14bb581c6039c085807900da221c0118453089e13925d8c72705712ebe35886b51849252609e97a6928f0cdc3a894308ab315645de484b82560d6c6a945599782165c5db8bb9175e2efc2a793df0ab2142c19885b7094a2f0c3eb89471292050c9478bbb14f62ed44258395053a21245d8836707692ede2a794ff17862edc2cb93df0fa61f34bfc850a9773165c5df8bc10a9e4f7c2ac850b178a4a3c5dc8bb527a201a441a4bc5977e153c9ef85591782251c5e145598ab21f445e24bb98a9e4f7c2db84a517824a3c2688bb51772151431883ed082a216c9bd8bc31782519c5e287d10736549c28553d1a7a22f141cd9527828629ea9e8d4d7176a151407c854f0682045c06e811b00ce549c5df829d308a132c3188bbb2d6e2edc2ca85b709a22ee419b93d0aa4f153ca7f8bc32df22eda942c61b250a196a92bd52724ae47e437291faaa4f47f490286f1241553cea7995292a4e4472a79d08d2172085c83d48d391a632ba97dd1d5217e065488548d391a60edc4c4898529e64bec65682b3167218dc643989d2f321d6a97dc62b0c6618c459c8c8700f2044c97d966ca9e753cc46983b7131226143ad95758a9603a4aba899d277a166c08981172a1200dcc1b5799a9aa49e49de54f3870632cc469874729e60ddc63296b10f0553cebcc98a7195a0acca7958a78c6618c459c8c8729ae62fabccd4f3065e31441c0838306ee535c54c8cb318ca321c2a293ee825f04bc0a054f386722ce2824d7992485390690a877f2411234e1db94f31c82629cc5e87b3a092234c3d958bdb14e53cc7208caf07760edc19795e70672314459c94d702260acc64381df195a18c483258a7a9e6390465783b7314e0ce459c81d10225629e1db8caf077662f2a79ccaf07760edcc5398bd065e0ce46288b3903760744a7958bdb17a32c2c53c3b7215e629c17082ed213b0bdc84e58c185c242bac53c3b7314e46b68d682db05e2427a8d6d0a705ca46b2c53c3b7314e416c8578e419c8262eac53d5e711a6474a720d8c1177a629c72058c1995e17442e483bb076e0ab41588b39195a1954319833923c1629e1ba8cb09c8332bcc538e4118ca0ddcc5fc32f18a13906c538caf065e0ce46288b390702535c1c182b31532321c6598cad0a8a3902c53c3bb0502629ac5ec75123d562ee06b924d06ee0b42c5cc6c5296962de01396072646492ac5ac2490d75574e07a95d2a8af1ad405294570f75614e357985328cd62ce35784b90f1a509c46398b1a79e4dec94e85130f754ea63b293a8b15f16549ca49f98b2227e274cc1c71d3162b63e994dcb15749ccac656bf85825afc9f558a98f220db4b8958a7a3aa0edc8c2417b82f609faa1fd43f0bc54e3e1f68447271d62960e6807ab1471d9c7a758a189e614da249c791092550762a7941cb07760ec44a589f86560ed2c4ec0f700de49dac4dd20f217e086c8a358998d2a178a3e1c20b06f208322d9c2692a7e12642d9955f0dba13943e1938ca5a34b4445b58978f8e09f436e589584da187c16258938bf60f9ac48c45b080e0f2ac47c54f0b796236291831925f107de33181f6b117187c97c5889886e4fe297cd2f9031a018429b534b8e324d2a9a0c26504ce4d025c1c42f170550a6a1483a6b10b0edc15d578f9ade12cc6c455918026002c03d5341862e07841a294852682078430d934b0e32539c13f5045b10a5644bc782f705ba4112c42d885311242f4173909eb1130b7c17c90a2b10b406c80f82e120415e3eac8904105ca416aac8c2fb05ea0b8c8de5341862e0784bc7934106894186017802b20c14d0618b861b03c20e1c9a09591086a172432c5341862e186c1dc83870e5e4d04ac858838dd2586abc7c31703c20edc1a256858dce586a828d685005600bc8285685a03e00b485954858636589a9f1c4310cb5496640c8821174705dc00181f4971b1b349c89258970717ec32c4b758a9a16d24a2c551261e008c037843a92874edcaeb446388c62e74c408463173a2ea42c58945128603d40a48b6906f60e04c41928707122d245ca8bab2f1e14ec3b688f3096e130c5c68b83015e2cee054859d10d34dcca514865a6f64f3c357968488c7153c5d48597276616dc59d84a514ea050c5b498830fa21f4c5ca8bab174613b42c7846317064a3c2688b75171a0fb429e80a30d5e60eca42887916924f8cb4344639752165c9d98b3b14ea050c5b487d11756620c5ca858f0fa62e8c2a785b7094a19fcc428b8d2d1e2dd41e4846310ca21a49bd9369125e13fc5a480dd2d0d) (q (ReplayFast.packedGroup 6 0x154c5924837818a20da420cad31b4a36ac6c68291014631ec1c983991a4e33643c8836b024261441609548869f035400e8bb30fa21f342a78597283a139441f88631b022b4c6d28dab052219fc2c88c7b07260e646938cd90f220dac09082c110820d3a431d41d17661f3427280d5003a1f442a785970b5e1fdc43189cf9b062b241488c7107320e4cb7b48638b5e153c5d9941d0b2e1f343e880d509ca1fdc00e82bf15aa2b1c14897b90b22151454b8acd07260e64c3f8ab715460ca4aa5483f8b56049407a814101521f143e08949015e5ba427a9373004600c408a47f7b02e16ac6bf82bf15a20e5409280f502820e6c69296990f82252466b82c10eb6607c76b460b801e272c4f189cf13be5b9cbdc89d681ab007414e801d17661f3406a839507360e74b27860b30260c7c1468cb48c170a34629431f8f221d441b8833705821d9c3fb40d5803a2ecc3e6828d01aa0e4c1cc860b02862afc5578b11063e0cdc1b187910ece1d443fbc7bd0aae4efca6d88e50a2250d23dec767069e2c84431883e8c17050c58744918286249218fcabf05822aba06ac143153501ce5338b69057e2d7a00ec0d5003a3c74039813301ce16ac070901917661f4407587cd0b2e50743e0860b17690076039813301c6039c2a785ab01c240645e18bb30fa200742cb941d01ee01b408d8341063e12449438e631779124602f87bd303e3aec1708eb4863f01b407b811b068215dc24840d580e604cc07180e70a9e16ac070901917862ecc3e8801d0b2e507418f80f700da046c1a08491003a0c7c03685ab01c240645d987d101d6392c0a180bf177a02bc06a431f8b56153c0709019283a13540398bc317661f4407587cd003a165c18f957f26e6114c04187f7020e2ed69438e708fef1f04c06431f8b56042c5da888726e61f1c3e080830946149492940738a9e16ac070901917862ecc00e8597283a52c418f811500e601e43fb901d09a202740948136a03b165c2d587c52db204da3fbc54f063e007408a80790b562ecc3e68597283a026c2729533203a125c09b857b0fed407618f9287003a153c08a8bb30b56038480c8117068201cca588bc30fa21f1c1cf8bc127cd0c7e5d987c101e603e400e85ab01c240645e18bb30f9a1d6c2cb831f026e00ec09582cb20890c7e079854f2962165cb7a8bb70b9a05542ed831f110e0424abf431f8a52165c929928f063e0272070c597283a153c4ce95c301d25c5cab292c508ea5edc2ef873b01c25b0a80cc54f0eb642b480c813326ba407280cc54f0eb642b45d9859720323b3c00e87cd283a16ac9c180e70f82160c3058bb5023542b62a78bb30fa200743ad859720320d0480e8ecf283a4e0c07380e3020e1242844cd7b057e2b32248c5ab0f8e1f143e0853724a6160c235849108aa544c2e385cf0bb6175c01182cf00c6017c3ce827f17754076095812702660b2c80e501980421774b3282cf203204cc80ed86b207540662d587c129793f863aa8dea8fd71fac1da4bc3a7ea2f0a046c583011a02e2738c143177b2ef458a875516012ef63a88753160523a60a1892681b3595c4e6401d81b22ecc3e887cd0a9e165ca0e85ab27aa039c00e8345023604cc3e0860b8a5252f45db85830b9a05540ac85db08d61a7411e9462803b153c5d987d101b24f5407180e7003a055495d860b30c2024c987460b97661f442a780d927aa039c00e92bb02d603a43ad80e30f9a5074049954101360e6c27283f71ce23f7a00ecbb3003a153c06c87d127aa03a4071941d0f9a1d6c305865b0b2e16bc2d58133073623a48cf918321323dc432e81b108c60afc16e8db922d211ac93248e987361f3432d87d1178a03ac474909302861972474c2f722fa3d9c0d884630ea623a200ec54f17661f4406c93d501d21d6c07387cd0b2e50749478133003a182e7678ebb05ee39e200ed6650eea03e42d58fdf0f12545c20c83f3177a007404992530d46182c3cc4bbda82202742e6815930ce08f206ccbbd01ba4e0c2a78bbd01ba507406c842926a61d6c03a806f08422ecc3e8857b025204ac09395411fbe0d1416580dd2b2e4224171901c9fbf16ac8564fcb81ee497a6dcd40908c637e431a8db881b35b2c018941d00f603dc9438bbd01ba153ca4b8bb30f9a5f443e880d9068a1d6c93e8e719d8a39c47674bbd97661f442a78fcb01b21d6c7f0803101d601ec07b8059177a042c7ef4fe19f962ecc2a785ab1d9e40ec07381050f8a14dc02c807a9f9750740378075085226747e58129024e55043ad81332076406417b90349f97153ca0e8429133a10845d987d127061d6c082810b1f9603ac7efc5ab0f8a14dc75b83af1d753f2e2d58ecf0fed3c76041955f073a02da738c65d1cc7050c0754bbd9ce216aca4b807b021201643fbc7c50a6d06f62e2970681ab2ecc06a87c71fd103ae7ed8dab0eaa365a070c597176d03662cb941d0a9e2674941842908ea5b9a06ac0eb047e2ecc3e8854f0b2e507406c8feb0eb613dc4ce80e9258a181439e8fdf01aa11d4bdd40d59f76035478e93d5022600940c880e10fee2044b058fcb037a0b8c7e040d981d61aa42a78bbd1cc60e643a397172ff60e4c06c87530ea23f7c1608d509cc7153c07587472e2e2ef45d987d1302e398c7f093f51782042c1cc8345296201cc9f34e6386620e64bfd4bbd977a) (ReplayFast.packedGroup 6 0xcc4140808c87ff1d9c19882ff08ae13942868395102a5b1c06e83ff1c4e0c7c6a643ff8b1a5d6a186cbb30b5e0afc3e6830d07fe344c1cd8b1087ff0c345d987cd0fa2005c3058457283a13942c883ff072a0e6c6808cc70a7e0d9c3c896c70f0f037443e43ff8b220c3422b941d17661f3427285af057e005c00e87d10b2e2abc57b8aff29ae168422384ed0a7e33741b88abf0f22510c43e88e501ba222c08f8136861b2ecc3e6801d002e182c22b941d09ca16bc15f8281061a0ffc3c38aab29ae29bc1b896fa8f0f0e74943839b189e027cb828cf687ff2c0c1cd8d04861b2ecc3e687d1003a005c3058457283a13942d782bf0a7e16343c3875307fe0e74943839b18ae027c67e96c7061a5c0a1ffc3ff15651e1e3a7867f17661f3400e801708ae1d6c1b8977f2419182ea0e85af057e129407a80f90c162aa45558ab3155e111c2c6867f0f0d182e07a941d0b5e0afc25285970a1a182c5818af30cfe1644223878788ca21ac47690ec8c171d9c19880f501de155ca808e6701ba2354418925d2a662b0a2abc58d0cfe53443a793b911ad14363b3833115fe2c4429f858d29be536c1a7c0dd2a662afa046c3712e1101ce5558aa515662abc3a7927a802f0074a0e8bb30fa21f342a785970b5e16ac2ab8017251e135404680e100e636046d28dab1b1a365ca7b867f088e13b4a998d2729762b4c07a839b2d8d01ce2d7854f176650742cb87cd0fa2007400b928f09aa02342ab875b069e0afc03996c701ea2a8c844853f15aa16443b3832f29b654cc55b40738b5603e43ba94d7022a4a34be88421073a14dc5b380730c663c221a7c54f002e16bc5d9941d0b2e1f343e8801d251e13540468d831af614fc2c7834f199e0ffea6b839925190d3e3b3832f29b654cc68e408d8aae0a0425280dd01d202341a783ff1b0635fc6bd86330a7e297c5af864329ae235cb978cce87ff0afc1ff8ad51b320e6c66d88e129f90ffe15f850d088e0ffa286cd8b1596361c33f83952cea1e4468f43ff8b220a041ff88ef11d623b443688811126232ca018a5f0a1636545b1942705425e8a1ffc59107fe0e5407a839d250e600c1cd9819013e14fc52f96f12e0a190c3b38edb27090ffe5b390890cfe14fca1b434f81d203742ab8d811b4a36ac6c68d9729ee0d3c5918d27072a0e4c56998252e0a31ea1a7c44711ca23bc47693cf1102232c28094270a1a1accabc8c7b073a2b4a046c0e90eb6155c14084a5011a0d3c6c08da51b5636345698d9729ee19fc22380a309da4eb4a5d8c7b0726349a046c5ab024a03d41ce92870f8a1f0494680790236077478488cd01190d3e07480dd16ce422429f834f057e546456a887f0cfe5a0a1a7c53f1b06163c52f93cb0c861d9c46b8ccf295e535c5af40178a9e2ecc3e88557283a12943e685970b5e005c272860b107e0d3c3fb88630c620ffc2a280dd01d2422493d8d830b1e297c9e593690ece23ac667838f30350ffe2a7859717661f343e8941d094a0d3c2d788630c62155c00e87bd0eb64224276853f24f6360c564858f0b4a4afc43883ff00ce5114475953330350ffe7d58113022a4f54b5283ff065203bc3c38cce90e3196c0ee81df0225218e6b482bf158d1ef62d580e0869f155c6c08da51b5635cc33f94b72d32365a00bc54f17661f442ab801d0f9a165ca0e85ab09a2005c6d28dab1ae603846cb858f0a7a0d3c06e850126d223ac3de434f869e217608a811703b620da1a7c0f92a660d3a2abc7472e2e03aa1a7ccd91b1a36ac693879106d60b0406a8ad301466144090954881ab0e7442040178a9e2ecc3e687d1283a134400e84a50b2e16acc0b80d5002e362c6b883ed10ba335c5da8ad1072a155a00bc017094a0d3c42ec3991083026c5d8483781360af2329c0572c2d0fe694893b0869f605c140834f19b635d46c7863107da2ed41fc8ad5073a31f21a7c28110c63334668863107da0fe4626865307da266c3e0839319820d3c42e878327ba0ca4033811b301a044c07b844f26e5194e04f80a325922a8a208c0f502810fe605288ce869f235c46e936f10c25bc4208858f078e267466940d58a7e15140708d6c802f005c0ad85cd0baa05542ef89cb13c6277c4f386530eb20fe42a28631302e3c24b8b91c1219e3f7c4eb82e31332163c3b393ca803b50742528bb30fa21f342a7801d01aa21041a788370c15210606a801d283a12945d987d10f9a16bc94784d510e221045b389cf057e2b2c56a8447052219fc2c88a9707262adca438b2496cf35fc15f8ad090e303d41cd839d2d8e5b0c06e80eb1c9621c46bf8da719ae3b6c6ca85912fd921c64388b670ece0cbca6f829118e90d3e06a801d283a12945d987d10f9a153c1a7883789a220dc1ca839b073a314c725cda5052231ea629d8170aae21c45b388630a8a46ba5b3c29118f921c61488c4c90c75cbc46b936f0f7b53c4bfb45579ae2369c6928cd71db615143c8836b0ece0b04a6d85570f7920de420981710c6362c6b88da715a20fb42a28bb519ae03e441b887110e6190c449949516ce0d0458e8117297e365241bc3ed0a8a2ed466b80a31b4e55e424785610abe154c1c78d2506d620dc5918c7911ca0914b9d4bb58b421d9c078972f11aa4f3cabd8884906f20dc1cc8cd695370374b6d486381360a5c285485d90b621749e7936f0916))) (q (ReplayFast.packedGroup 6 0x2a9607494a2946f4a1c2d68019003e3b7c1cb80b892a3111c4a894c0945f1d3c3b293ec94073adc75a83011d2527de02a803130851226ae486b5112a4f3c9bd94650911273e43c93cf294d26a62599448934f15143a794ea933f00d4089499b8b4a335c4cd81491a11266e2d2894890fb163c29e887c92932ecc48ac01d0fad16964d389a90b4a33bc4a48d09122a4e1c55749498b5e169467783ab11be34422d2c59d0b4a03a4a518aaf13362056b8b85a7102916966898d0112922abc2ce83ab1a221d3c29f899f1a125074947801709a2338c68a973319f60fb405185a501ba297c43c937b285516961d580172e6634542d29533198e513c47c80bd112603bc78b83292ba1267e6808949028a2aba4cdc1451a11252604d8d1306f6331c1c48d150f2a269c4d493871a122f541b6982301ba52624a3d4910235245615f8d1091e3126436e48e18bd260aa46ec6130cca093c5d148cf90224b5495385c1116d21de295851f0a661494a8a81df0846195a438c1772bd618ea431c863200921be7da92410816489a431cf250816400a42ed14908163d72420c40b218120fe9099147049e442a41bc3370eca1d4cbad47f78b1e1ef63a793c28f5301e493b46b385120952070c0f728ed035695a866f266e083200ec0d5011a005c00e828117661f443e68597283a153c3de837107fe21043d480e1073a0e6c946850d01d253dc35983b52e12211c9b7938b106e3502359c0f506520cac08d89ab00f220fc27240e18b56153c5d987cd003a035400b87bd06e221042cb808d07fe1ea45878aed05022b04a9b88ed1196509c354867f283a129437f862b01c223bc43685910fee2a743598af909aa5a6457094b716011fde576941d094a0a8432e84d515f2111c23240e18d4603843ad87f68f530dc4140839515da2c3c33f87a911e221341c7989f156121061ff87bd01aa02345d987cd0b2e50742d584db102a5c5c420812b072a026c09b8ae116022c3c54780dd0a7a163c9f994f0908316ac2a788152e2e507426d83ff002e1ef406a808d003a2ecc3e887cd0b2e210442e858f16020e74653485d86e2218c1ce8ae116022b0429e879110fa037442e813701f2047caa2849290c74a3454e8c691916329c28687910a7a1e1a420d41d003a2ecc3e8823f108120de33f8d5c8f7b023400b87bd02862c523dec08d283a1ef42688e190b5620545d987cd1c7a03542cb8395024a0e741cd8d63026e1f1c65d8d17265e1acc16091c48f7b153c0468bb30f9a38f400b801d0502165ca0e8143162a0e541cd8d6306c61ef206ac0170e8e5c5c06a83951ce1035606a854f0e8e5c5c5d987cd178a023400b801d0502165ca0e810506c60ffc5de839b01ea4a1c04f839d0e8e5c5c3de8755146637ac653883f2e0a38223dec0f5250e027c1ce8dff14ae32ec68b883f06561ef470c40d58e8e5c5c00b80d51ce10416c138d6281ab50745d9801d0fa20352046c5ab07fe041409288152e2e2ef4046481581c21d6a186c36306e22b0a046c105024e0494a0e807309b60ffc00b801d17661f443e6854f0136026409982bd296221c4046830d0c622054903410597661f04082481586de0dc454847f7a41a48443729206820b153c5d9941d0b2e1f343e8801d00e604dc00b83ff09b61fdc08288408c17198c9684105906e0e742d594bd01d21d6c1508399265e2ef419b8479012a11ac08285830c163b5c77a81cf05ba3a2a3fbc09b07260ae2305c0e301ce479408d806d26e65a744918681120904160738107020a21dca48407387fe01cc2cb85ab0fee182c070839515de2b9c1c78aa70ece5f5ca6f460b8fee16ac070860a8fef0cdc00b460b8c161fdc30583ff00e600745d987d1283a153c55c8d3b073a0e6c9468cc30a1a1d9ca7a47f787fe01cc00b8bb30f9a165ca0e854f0fee139440a839b107e0c7c4cf48158ea22bac573941b15b11fde3a883ff00e62ecc3e687f715d62b9c29f858f2886536c475876711262a9c43794d714d51fde00b837100e600741408bb30fa203d41cd96c7076a0c7c06e884719d61fae3218a5e8c170ffc0398017003a0a045d987cd0a9e165ca0e8aef1432350c07a839b066e20fc1b18cf309ca0ed43b396c3109257646f643ff8286005a186c4911246512a046c917122a512a039c5ab01c22ecc2d782bf002e0074a0e87d10f9a153c2cb808d09aa0c343ad8073251a196c1ce865d0ea20dc4903407387fe2ec40399533177204540ed81168a1b03d49af81db022901ce3ad8457050212942d580dd01ce0f8c305807301ea20fc94387c1129217342ed869d0a1a1d3c7878eff0cfe0f244fe450d93ee28bc3188371128d01ce03983310a19182e07180e701f21dd4b3283412dae046c036962a8a1b1d9c5de94df06e22bfc33f970887ff1d6c2c88457094a0e74150839900e65a34198876707fe0374a6f8bbd15b60dc4bbc43ff85421a8c36a83ff03b609949e9974909450ffe3a891e4861b507404684d5176616bc15f87cd0a9e165c186883f15c62c0cbdc8b10861b293c50197b9146d02365d985af057e115c00b801d05021f443e68597283a1394305830d05fe0cc43b383ff011a5b1c2868b031c160e541ce92871aa232a404f83630f7b1facb81450d81ba5402046cbb3283a165c3e687d1003a005c2d782bf0c160c341ff87510cfe) (q (ReplayFast.packedGroup 6 0x3224a2788f726de16bc3d78c850b1e5ad44f947af88be25fc1c48385251e323c4c98bbf1912513c47d88cb0b5e1a9c25284d119061abc3d789f3813615624c9c97f070a264c9478c8a93270e144c98aa9194d264e1c28cbb070a2efc2c78cb507120e1465e8c9508be1e544bf8381070a19fc2cb8c8b18aa5a3c3b689f3193d222e2d08447111661524bfc385071225fc4ca8993270d25fe4bf8bbf07020e14614899b18ae3154a168765276a3122614cbbf070a30a462e8cb69853117c9f588f910be224c47b86430eda25fc29e8aa9070a0e2462e8cbb0c624eac19480f50a9e5744a4d80dd00ce132c27f8c2927ba16549ca8ca098bb117c9f5845f12fe30762c78c1c989314f431897e4988b523c9ee497f95520e144c0897f270d117e5df837b07020e141c48c4b18da319c3b68c6b18d250ac47c889308be317419793aa88bf4a3c62f867f0b22281c3a78c630d4e117c26a8c609883148c4524c3b9ece30ce0628f20977f21945df4c299932325464896ed192d306604195032abd302e1f683c9088e5c749f0848a977f0dec1c28bbf18ca2aa41c2837b071231b41c08c630b0e31a42a18c4b0eda31ac3c696ed145e23cc06e832909924d7c2a88c5c977f30645548381070a0e246128bbf1852513c62c832f181530a62a188f711f24dbc44998152e5e315a612ccbd18aa60746538cbb27d630769b1944298332aa41c08385071231446598caf194614fc197952b196130569f5858b2ce623da608c7552a21302e65e98a3197d30161dc8bb297db556c4544bd99e7606748384bcb8a7623ca5d7c8fb10ea529a595c76d0ece311a548c3ed09621abcab8945292df06548b8495b8b0611aca3149598f9a417a039c0731876256429d895b152225bc5ec8b2b0a160dec5f6838918924fac47c88932ffe3112595c073029230ea4b7c073187625bc4b8c1490a1525be4ad83811521256e0398145187525660398c3b1e1e2aa461949578ea61d9c1979506902b0cfca59407392ae307440a850b188a153c2d780730b2e254c15f8c4902762a443b28337165603d4b888c3292af2054a0e84df129121962a78864902b153c40a88658fa6229240ac54f1882205409d84cb188a18c42a285af075625c44b78017270e3124548876527de0afc5f68c1d299613446198c290ea62194b964815988a04ec2db86a70b2a30ccbdc8c1c8a2b1674beb448d84d20ae209dc815251e16bc09d848d0a16050c00e8597281a5a3c28a829d12ae307c6158a932ba60e4404f85592e0a31224abd28f091a142c0a1940d0b2e5a3c28a8957071a25624abc50b028614544ac839112ad25660a18c0b1509255e0958597003a0e9cae98c05026d1456a0e84a5003a16bc5468c43183230941c695d30722266c04f85590eda2ebcb54448d891a4a3c00e85972a66532cb4780dd12b6307460f8c1b2d123052246d28f091904ee40a928f179604ec246c5af281a30fc60c896712d20afc9c38a8c82774a3c2cb968f283a129400e895b12b2255c5f08c1d183e304c60d9387150a028c090848d30a6145409d495b8b5e256c6088c0f12de25c46229387057e2a42608c01d0b5e25d44b98c47270e0afc5494c0f8f1a303a4adc5af12ba256c6139387057e2a1a607c5910cfe131422386af31626152605c29d02862a44c598a86980b039ca3a4c03b13a557a5e5c9531029255627086a692a750344a44815981a254c4aa85af176600742cb941d18221294867850b270e1f4c6078a8318160afc60184d1102a3014603848d01465a2406e96872a662f2cc288bdea19f303400e8c110eca507425285970a9e16bc8678c0b29fe13646018c0f180a0afc3c684471506515c07a85592e220e44603969317bd433e1d586e3129142b629f874f2ce1422699195de93f31d943c689f897e30e0c4cd481b90362fc280ec53d0792129c1f6936aa03310d42754b2181e22c827dac0f702353d76418925c9e4b0fdcb6e4f1da56e057a787c14515213c2627b875a91c300a44704effa1ee06ac8734edb84f23a52590c2c102420dac5904b1b96360c2276bc4d729693ade2fc87571d6b174432c4e93824a60d401c81369ccf0e0c54949cf8d6a273a731c5f70e021a7a725d8330175389e23a93049b7b17eca3e4d4d84c65822693c02500d5347e29b831b1ac13456306863d11562044127889e9a2700f498b94629a23223c35d4d098e4e1f7a680c1a50c22102c01485ef309a227c34195ec99fb00b49864cfb8332184402795ee99ef10a43ff4cef838e4e92671c85919bb1fc40354cd79162331e3f7806a998318444384c53806a56925fac0370ec1287e7bb86a4943b380c50e8def02862bc40a48df717ea037419b8a1e97eb165c2a7935f2a662fd250fca1d1bde050c578858f0e9e5d6c52f876726d233d4475838d2842351250ec3ab143e28740a18af101d203d4b66987d2d8d2fd65fa81491bed2fd67018d450b1e1d54a2188eb11262fd467a831f1c012fd61a08e01170e14fca5794951bfa50346de480386ca5c4a3ffd6e707c5123640188ff0ffe21d405186af09192f562fa83cd17732fd40af49cf939e13fa5d1d42f0a6d2d9e1f684b3091d2d8e35a943295ef111ca014af38eda55522a9c543095e154caea93cf10ea225447d85b10aaa51322a9c5430eca157c2a988f2955f175c1664aa98b36) (ReplayFast.packedGroup 6 0x34bc4be8a050c622f0c921497d867a27d4209848f0f0e24f425a969b0b1616c444b936f17864e2a49ec9ff149a28f45288a31095e59043a7897d112d12c607a8ede891f169c1a384f10b2e00742478491824a44ca247c41313ea124400e833d127a280452d892707da12c44ea86af11f621d4051848e927b007419e893d122e24b4a2786af11f223ec42f88751196311249ec14313e923a61ce80b8882727d4209801d0b2e0d1c2ec85dd2cfe1e84c1e8c5711d2165c2ee83470bb21e84c1e85af0022008400f8019127a286c15f969c927b165c2ee83470bb21e84c1e8143123224b4b49891c811b153c04689a0882727d4209814913f5200e0a489f4882727d40a484128917451c8c28217241d104e2098a1114820cf41f689f50966316462a8845109220ec9e7937b1126217c2458b67289e4ec42b0855f149224f44018399134a1d9c1988a45144e534451648038d520d1c2ec801f0ba60064107898901720a340a18803124225941cd82af031e3f4c12790dc98ab290400f801918ba02e462a8331134a03e40a19287124131765108a41072e26941988c55ad16315262cc09f01464b244904c5581362592513c5992cf5104e520833d07da0f0422b84a709c6315462c84130816289c05280c113120aa48c34a27867a111c52083c1003e0064a60900310ea02dc05c88fb289e0e745244413867a2904253844707da104cabc8c5d1241104e2a283c110e6217c20983c9144d317607a84a7271d31661e0899d145a16343a9901c98ab290400885d30b96006432c893d00f618dc0348f9e9443050c49049f593ca0cf451089dd096e27d44f88c552d5e22524facc59003e006407a839d13e928864f2808d144231664f28913028a27741ff8c5918b931863a789d898ab0f0462a4c5fa82e5494b404c5d867a278425c89e5078227c43ca86af28a623f444e8c5d13ba3156b208c5498bb278419e89e513e21abc3ca945311f2217c47d88751196311494c89cc988b12e42a2863107da311262cc5af057e274462bc4df283931564ce89d88e971d2c7974c4b84f602e22d2c3810b4928de29d943a945303d45144a2ba15e28ac84e91ac945742bc17691ac9453007c00c8c4a944f26745164a238eaa4dd2510c3470bb217743d0859730792826080801f00320e5c4fac0b9250d27563ca86af0f6d26e61e083c512731674240491b8b4e165c09594bc91eb04ac1d1433d867a275447a8143123523d649c88f51446153c4d0c0f5146d25f69b79420927323d400e8a2291eb28a451383c1133a288429d833d13aa1d3c47a8a2b145e0ebc3fb48f5867a27540a1891b072a0e6c4dc89a106ce1e443b3833111e914262a58508867b0cf451447878782267219ec3c1133a1e1c5118a27067a04ac2c585431272037409b859d14120df4515895d8f1a1d94b9a4939944e288419e837d2dda28aa3c3c33d144e0f042ee85cb0b2e0df4a998a2b01ba1d64b4096ed14410cf64dc8787144217742e5895d13421d6451383c12d02288c2a18a2906d61d44c0a858b11de23ac44e88930b62129419e91d3067224e4b3d80f90f521664b30433d944e0f041e18329067a1e0c49c862b0c6e5fd44fa495dab12289c197876707825a045118f4f14511e1e01085dd05a226e451380110ba6172c00c84f70ea640343c389a1065e0b048da83431272063445490f3214605c40c9815d12fa45a4151895c8f0f289c29f80210bba0b444dc8a290b1e1e441b5833f0f0e13dc8068a270ea6474c82d82d92379313e0ec90f898974a1c1c280b8985319842f88687256e577a612c66f2bc11afe58980a31c2d1af635e85c10d7d1a5e34b96ee982b09841624bbf9086208259ed301272527e6303929e93e708a4629498b88ea1ffa22fc5d72ef659aa08cc45f0232162c5df837b07020e141c4898b1336319c65c892f11ee2aa49b794431949262e22f811906f60e041c2898b189613344c98aa9189d264e2c5985b2885262e08c845f0b160dec1c283891552262c6368c63099a1e34805498b87120e1408c8aa913160e04612411988be04641c289930b1e2aa4651499388be0e241c2811919662efc656838118a21db4a1588f726de0dec63296b50ab2026c4f98c92931704641c4845f06f60e041c2898b18a23194659892f155223dc651965926de163c591498b93160e2422f837b07020e142a1858b1326312c63684cd0eda5c7a4c9c45f0b16150c4c584cd12ff16c44bf8896931704641c48bbf08be0dec1c08385195a266c6338c15197125fe9b7981488bf2aa45df8385196e0e141c48cbf06f60e041c2845f18d6315c65487950eda14eca8647af846e46ea22fc119070a32c208cc381070a0e2422f8993023232fc62b944f11f2224c3d78ca9110314fcbff47af92fe0e241c0959307721eba08ccaa902311ebe353854d0b5a03d4a4d842108525f1c97e4119977e0e1408c898b131a4e1a08cc45f0f2225fc3d7899307020e141c489f918b232ac64c87670a7e163c3a7867f28f61e9c06e88ef11d6220444984fd29a24f943c083c706522cf4315811893f3264c4bf87af070a50b447b864313f2297c06e984693f332442cb89f92d1e326a4bfc7af132625fc22f8bbf070a0e246448c8f1902513c47b936f191a27ce1b595368f5f25fc1c2928f191a117c4bf8389070a4a3c6478993177e)))) (q (q (ReplayFast.packedGroup 6 0x6947db4cb58032007c05a49318a7a24c2652c4c5099a36d2650d1db24020bb491b4a2b943a38021cfc39f207e0e924cad0451e9a1ece3d989952bce407c178905a940328048d690ae9403630451549958f66579c17482ed20412646332824f03e50d661ad8358931f0714500498d8ee24c4a4c0c31d04ee41324bdc28d053a32b2484c0a12b5d200e401890892f3162c2a1951b28a90f863a783e09007005c1e183c512f2136424d86a912b226542e586a7131e26444c087650f1a515429f874f0b1e23dc47c864326de224c27e87a70f0219f43158bf323ba200a4bcc017121225e44bd898989a216542a785b692f324244c680171322263c2cb967f2d1e2604b51897892ef102c7d04909931225dc0a28119121125de4c4814912ed327e64f89e1052225da64fc29d051a263264dc40b0799326638c977e9897020c24c805d1895323e2f2860d118a516431e4c8d8e2654fa644c53531193216014984c990717d4c394bc98f1a2f22504c02f1411246e2c8891a97ab00bc5ea4c818bde6242636c32f314531ae2f89314946f162451b4a2f89ea28ba511c5f5144526d610b89b498cf08c49674c638cd2398a62ec451317117ce2f98cfc98b3072cb1d46df84e61b7a5bbcb77002d315611a91ba988b08ecaca40918122544a607c09128f12feeb2e801697e73f2400b4599851a0a1428543df8b320f7a57bc53f2795292625596b8945f14a4b6a4a298b1a50e2513c58f2885288e01783ce8f771eec9db8b66944316742cd8828941317d4aa1815e9403015c6a649c9874204641d449c7807a0fa423e95670ec109ee13d95e4937f17c492549b5848601f4b1149a5a152069483749a197e646aa4b7c9a112de60bc0cd81a3212526864d08eff034e06bc87549a1a0de41b40da907292df064c0cc896e932f1d447f0492d901624762f895de923712b457b49138aa201d408a490f84ea57c2485c29f25ee05d2474cafd16161d3c58444b595aa2b343a78ad287ff2684522408da45e48cc3729234802f12d400b88e9011a0ffc0a2833d857e284200bc5dd07fe172c00b94cb0eae23a40468139067a007c00c809b016e4fd40518fff028a29141ba896491d3005c046891b0f362ecc432892c896b005c046813907fe0cf42ee801f0b960064474891313d2277448d967f0f361d5c4ec874f057e02dc4e880a3202e315c3eb4017811a005c487891d096a24b43e9890a925b24dc3ea44b5923a243c1ff8017067a1f443e789bf138212d42a189c70b1616c444c8893138e0e0cb8d8996923b005c4da891382860232487c08d002e2ecc485c145137d23a60a2808c891313c4899408d921616b407a808d11d212242a78912891323a4485808d06f603d424485ad07fe2774524838d134a3b7c19885390a9628b45178a4491d3242c1ca808d921612241ff8017011a26fa439c87311f22a42244c90b145212222a9c32926ad122600b890b091226d41ff8543067a0f0407a899d250e26ec04f858711d226dcae4855311322724449839b138e5a5c4cb48e991d2242a244c3ff067a0e54487814913e21d944f4858b2b8615244e684891239244e1c68ede921f05241ff89130bba172c3ab85af072a1f644ec89e90e9e243c48ec39112ed244e1ca814913e1243e19e85d90ba608fc35a86e12491242e19e8a0112420ffc01080110032007c487890b0a860f044ce84b7123a590444c88932ffd243e500892107fe0cf45048913125a005c1c7890e925b24b43b283c1133a12dc19b891d0b0e1d4c8504a09802e0ddc4874a01925659fc1ff8a011226005c487891d0e9e163c48d879b125a1d9419b94d111ae4dbc9c04a01802e243c1ff967f0b2e2474a99837d12560374b76892c93eb163c1b88a22895312a42c4850f0a2616c49eb929c93ab06d40d78f36900725ec1e4897888271e6c2d583c509e204ac5fd43ff8826249c1ff8413124e050c4f28865126d104e00b89c3003e0064a4995d287ff0514520401787fe005c52081451006249a00bc3ff08260eac1a385d90bba165c43280170f4260f449b892693431d3c516497d8eca24962a1955489630e241c084b0892328c43a78a5087ff24941e0899d0922104c19e85d90bba174c2e583ff0dae24dc0a28a3d149228b452287570faa1abc3a7924887ff0ffc1c18139068e0514c3249258826124409c833d003e006405b8145014621941e0899d0bba172c51682bf1422026c4b28757148a1d3c1b68ffe8923104c19e84911006219449084b70782267448e88651242264c49549198fa64eca48bd143224e087c84145b9a27a448410f907c8923104c1a384f112fa169c2cb85b9071212422dcc41312fa59fc19e85d90bba174c2e58925123a24ac3ab874f0b72245c697863124861f4436b892d0d5e48fa2dcc9251256165c2dc928f0fa22464607892c92fb0cf44018921124a12d42a1892b0b1625fa49ec09b0d3d200e514841393ea104c4018143127a2484474ca090aa223a249ec4130b2e16e448a89f5029224f420989f5281a050c5048920927b104c4fa88030aa2503451088e9803e00642d680f5250e23a476f448fab1e239ca684413891e104c4fa833d0f0e24f44be8a4114b228d425a899292fb17742e5848f08261f7c3c387571a5e25f47a38a452cfa28b24bec5dd0b96123c19e89f508261f7c3c3893d0eae) (q (ReplayFast.packedGroup 6 0x1ca6f6c76d2edd37aeb9384e69bd3473c11090a69bcf1bac8be47bb8d5e1eea6efc4cb279935ee2c5879106d6413269dc68f313133aeb248ea499430bac17c922495cf128c00b4a0d89ba404a505ca0d1af6282c0a48de6941b28345738ca11a76282c6f3838119d637b46368dea9b6704843ca926e9943282c6f38ca1141a0dec5734ca1829235ea648cca12402476c17482eb21965cc48314a0d941605146f34a0b803a32445738a0d141636cc9c38d7a9b6737ac6f68def1bbe33ac49788f911260eac5d987d7281a36cc2a2971a9923050c6bd8865176637a40a18d7b1bd61f446f78ded0eb61d4464883bb23060dac69d837719d60cbc1dc917499231e341488c9106f20dfc69d8ceb024249be1b596be9bbf49bc6ef8c90a4df050c1cb8ae69bbf377c0a18ae69bbf1e343d883ab0292379ca0e8bb325921f5c04f8deb12a613643b28db31bbe1ad43dd51c783323d228dbc09106b1206e18d8319103546b63c6876d01e24ddc47b88f926de4e6c3d387ad3042551a5dccbb9144545c601d816aa24b056c0aa9044a14b3e5485f81b1241140ce819917505ce459284ac56f06c116e62dc90a504324252852d125216914b6193852d24a50b9617291b7214a0bc48e34eb58b923ad2172d1ad21620b948f551378432447a897cf6704323d525fbcbf72162426c0d98f4497ef2fdc7c381a71ee52fde0d68bf6a24b16e410a9090a12b44f4109917a9d4b5d5484a8ea523094256a728215213542061e183c50936005a83bd4f3224a41dc10a8223210141de84a821d20ed4496a799529044a4492896c087041941ce24d8e7b0da2303c24e47c3810e1f0a498c58d126140b636880172ca140ae1039859011e0502814c5430b612f2622595cc974f00d40df92ba97432e84815913705ce44b25d0cba1205a0b648974ba185e60b6c8144b9baa2a19625aac1c125ad29ce01a92ba94df240441a4a6b899a1bfa492d34f2c29240615182b1055a0a04492890106ee0df4481809b14de29ac5cd814514e529be5308145167129aea658b5514e2298c53c8a6f14d6133429d958d26fa4a2a5aac14524ba2e845bf86b1028a4a2c47d88cb284e2e7a481c3bb1765240615683bb176624040a2917108c52406156892505620a8c1db83bb176629cc481890114e213345aa8a6f17272c74aba4b55855a24945388a65132629da5a6c0a924dd24961dd8bb31552026c1c4837b05620ab44928b55173616945c08b93174e497c2c4853b15e524965a6809b07120e041bd82ad16b22e145a58bad173e13142c484630eda24925a6caa907120e041dd83b7055a118c8398751169a2f245a252658a865cba92fc4cd09862e0292ec1451689492601f97cb0b9222a291dc4cd247541ce3ad907323d60cbc231523fa782509a8b8c2bf01362dfa854d0a9035a06cc84950a9a2e206a48545233814a2d8a913c7d70b7547163a78a36a3830d0cad081128f03226444988970c861504bba840b0f0146f607a8114a35f13442ca85baa35b0b5c16d90daa26712cc5c44287866a0a1c1da512784ea015424c90f6a22f1b94b0d50f98dca517287bc08b017143ce24c84e4a1d717ac0d8924aa1cf372c1e48e1ca1bb16ac2d486dca19f4dcc089413f80b604fa857c6692649428e7399000a13b184496850838f665f2c5004b1b865a0b0458d50738ea21d545ca4b1b82e22c6a837c4c1315654da82fce31133654ec5834eaf9d5e3d2a283c5070d392f76bc98bdca0b70f0c00b8cb50d9a128a826d7fd0b6140fe2668992a04349cc3d3501d802a003408b96bb02253e862a1853b1c553e5e266899a90e3013c308824710e13abe75791029e8f1d443aa8d02909f213c8854ee9a1d2094c8c04eaf836241c2755d2df125d3aa613898589d4f13cc27a835306220b4a0bac24902e93a8e21494469cc309247304ea19cfe06ac7744e9f833e403274dc4990e1e625a748c7052b9d179e30685e7036a1dfc9594e758c4609e40c74e6f837e5852730c19b060205d630981749c9306d4b0847ed848a580a0b1d7ef0c790096751857b0af213cc27a816306c20b3c17f831d06223a440128e9b1d420eb40cd8fa11cea05544418eab044605e462784f11d5239843798611048e242a0b1c4f309ea0b440b18e9e8c7f075c0b54163804a3a6c7a38ea31f4239d416a816303aa3a820bcc5290a36046a012cfa11cea08d401241639f4239d416f82e11cde5cc475740259f4239d431f8163203a39247d08e750c7e54947378025032206ec0e781d31d223a84754804b0c223e5c753840b00d61fb4408817905fe0c0497a8e9e9f2f3e843398e748c7f40747d08e751d5e408481f81910376073c0e98e911d423aa42f3877f1f2e3aa43088e4900963a9c014840b19ae18fa81fcfa12e9e39d2810d6e5203b3e8473a959d1f4208d473a50178e361a72806c6113061402e2f581990c2218f27f0c57b29413f4e385953e9f930924ba04fa19f420bdc7514c85881632127d0ceaf09de1d6a7cfc7550ea230c27a7c03100ae0734b184f4d886a5b222aec5f90ab93d1e0658e4889e300c427884f501065aaa797cf2f1d0e087473a4f2f844a0864755451d8a361472787c1971dff184cafd8edfaec61aea731d559249534be5158d8499fb1c9c27546d98b8a171c36c4cbf899213346db4cb989de5d4265bd1172486) (ReplayFast.packedGroup 6 0x38409293bd25920e743fc8ef9094a13aca9f8551280a1d8c3b9818f288a155c6495445a216484c964883f04920564c2f91850bb20aec9b9850c8aaf31dc6578c511962328c1988556a823139c90094111be212b4706541189ce480426294108ff30eac3fc84e724025114a088df0a88b131446f8e308ff30e1407a80e1129e1fe45078a111be237bc9b98db5230a15441db81168ff351143fc8e30a88b0eac46f87f98ff22de626292008ff303d44a780e1070a0e24964811909d654fc2a8921309621ac452397d326e6461408b850d31090cee3fc8b790675510ea2180a12c39510e56580a5152d2bd657a9146a87737dc15f8e38a75733b415f8d0a86772ecc19d4af598ee07c4285433ba86a2bd41d28acf161a2c2455e83a3289e23fc426833b230a5b445678299068229c219dc28105520ed419d8a7095eb50d45848acf15ea0e649d58aaca5670aa41a24af595d22bd4366839f0afa160446893bd29564acc56e53ddad963e525bccbb316f21fe49ee82ab286746141de834301a20314065920120023e5402a80832fc14f769ee83a903170cfcc1c83bd05620acc0c593e1aec2118a0c5d1d5031652ac8fb8339287d062e07c8ef91dfa1544c4e878924ee062c53992faa7bb2af45748b0d1612513c47b936f2e4a2c2a959d2b315f92de65d98b790ff12bd654c8af501764f72986ca71155a2a64b0993fc96f350cc9868b7927c20e1ca1c90012e025b9c3ff943f23ed4f861c193e096f350cc9868121288637cc71b8a3f14820e1ca1d8caf28a22de41588c38a8870e0ca19930d27c30afc9f08df4a87f37cc70f83c91b9950ee05d90012873031405088d3230950ce490891f286226742a5859b2e2e03a49de812702525edcab2955ca86323a49d853dd814a4002939caed24e62c02986cd3d057e355a6f7cdf10522324a5eecb0705222a62427c2410486091442748ed857e50ca400cd57261a32ba3fccbdd0ff220045d98b0b157a2c1c57493dd186e37bc4768b0911961314a1848018ff22ecc5868b0b157a2c1c9ee88e526f650b458447f997ba20045d9838328720afc7188d571c6e342ca9b88e50ff20e1cc2880a1195d50e61c18df51a7a37cc9f0d53b19d920065ee8bb3186e200415f8e391c62355c71b95370cfe2394907937b2efe24bc1de833f1a1520066fb8d3d1be236d46f9944f11fa20049f083a9067e535c8ea833916fd4f861bf82a319da4f848c24bdda8722ecc5858def241e2f745845439976650d2a1bc755242950d6a1982bf24a950ce0a18d7ca8630e1c54c8291230a1bfca0dc633120130de3518c37241d505e2759200a823139c6f084b9240136d62758db509964802a01cae307922c0a9fac74f2e194fce6be82bf1b3d4ee69dc8b04a7df2b2433f8ad4a7db031480053e7a30a4f960658f94a7c30314c2853dd961654dc57452a9a6124aa29e8d1d5217e4bec0d6898f1f2937be583867f15d130de61b8e331bde37d261bd3d1186e19fc60b53b9a7722c5a9ebcac327d62aca99ec5c926791e8633b87a0a7ab58a456453d18d021a146f8419d833a41d29e6ca73257600fc08953cba1720b5c8dc4c798cfe282a639cc790d621abc6394c799b161ad463c487391f24e6c471485f8f1a1e446b24255851609521fcc3f929291eee35a84ad014a5aa237ec6310a8a132c3b287bb10e60fb437e885f018210529e1c7550ea6390a9dccb1916262bc4b518ae4a76f0ee41dd916ca7631d6c90a494392865c0a147cdf1051e324a9d6c193217d213e909884f20014eae585831f15794e96332804b0c26093c9d1c1772ec61ae29cac1f1198a05c45a9538f9d2a06247398773028216043e5538b8efe45f2416c82d11a91bf631886fca70b14fc3a7927a94d30cc45348ce6952334ec24046fd8d5e1bf446393cf26f62a42647c6e5191d12c62d684b0931700f44c5448f8b1e123a9c0c61331694df60cb98b6a6d71e54b5f535da10255a288bc5e5222d326e2f48c9a934f1bac4d34c898a5232229abc1a5309d4a761e1929ca1d7009c8754c81805232029a9c05d3051389e01e8e2698bb135c62e487b84d221ea98bc0930d4516ce38985b2817b168c05e50ad8b1e42b266bc02b19ad34560d28d1496431e445904bb78a5e2eda67dc5eb19f5287e2ff8a1e934f0944b0c44a7894e269a87cc60d21f11dde3bb9316a61f4c3c22053178a621dc4a305315890a094c77f46c58ede5c2a228d825153a029457c42038d8a080c22853138b521ddcbd852f7888e4bda94ec5cb0bba4a72573c3c3078a2b9a986c1f118714c1620e807aa5ef129ca244b1fa79e2c7a222c29d08894bd63899200a59f110ca1f4baf8d6a2ebcaeb52c5992633b40b88b7ea57f127400b46fb8cfe1bea95bd3010d3d302e29e84a718154ace1e491f68f6f0f24645435186a209143db48c98aa2232294ed02d078a533400b529985320a3459c529199ea0f24674528389a2507a93ec4c91ba9195e2fd8656a4f753e4280482d906220ec4164b318eaa38da34dc6cd16611a4e34d8692a4e70f24570505b946e34ca774cee91fc53d7623584770b052cb68b8823c91b30f1482d482d861209041a542fd8582236417e882d0a22143c7ae4287965a0a1a37dc4c10df549be4a780af004546b69da9224a09b1ad425696a728a91146228867aa02719fc8d64def8d06))) (q (ReplayFast.packedGroup 6 0x1a9257ac603046e314a4c8c2112b39261e382953e930b32344c790012216243e0cc88ed919e234e403815e919b0844bb248bf880a0f2a444c03500aa56040ec807a909f1d5403948058cc6451a3fbc2110d451d26900920f0e66116c3a447bd8c0251f23c4c40d080e48243a4cdbd23ed1a86350866f1d49185e7ca90bf214a065c2fb8cef221515f60cc920881ff2ecc07f44459df23bf4222848a8aaf02fc800452189b202da229c08320011116043811c8317442c3308efe824707440e987f881ff048c07f838d03150cee47393be83f30fec271418b824603fc1bd812301fe062c6be812b1b3e4ef41ca8d931b4616343de8da08317048c07f812b277a0e543ad92152cb238e46858e3713ea387a029c61700a605da0c3ce9f2215048e07f8123030e062c0a193f2830f061c1c98ae9161a2c2c2c881f926ea0e2c55641f98e8e5c5c4744187830e46140c581f927e60a3414c41f995320a34567418ba866061e0c3818b047e1b8c1a3826504ce096412f90012426451c885807d0cca184c0fc88211086028c35d418b82564ef4a184187831604ac9de8187071e49544768b0d15fa1fdc5854187831604ac9de8187055e49544768ae915162b3c5568afd16160cc434290ac830f062ca1a818683170acc19d844503160cec2229439200239cc88592c5057e118c0b893aa888b0ddc5388aad261a05c47ca910b017e428a19dca990533324c15f8cae830f29c454c8ef91dfa0e9c556817122163b6cbe185213059048e07f812305320cec8c28445032203fc61b81fb228e08fca08848304220d1c229900104fa09dc909910b0cca26443099259103e210c3f393811f921bbc0c34453a30a111406480c1030d11162228d9d05362d9219dc37902450a6609194110256099413390012e4e15f4bcb856b28224ef409b80bf01ce114c7ca806f0aad048e0918299230a25ec6ce829118ed0a6609182bb02564ef414c90012e02155ca6b833a8aaf13ac3ff920123ee36d48738df086770a64800812305760e9ca1a812b277a2c1c5748aad159e2bf4262920109d654fc03c982d295a1d8c92a80dd0656540214cc1230576031c05f8187a4023e5403c84ea824730dcbd08123230a2f746f793e1057e0a6c7184123986e5e84480812320020ddc1db8e73046a4bea091c12309d6031c900412386ee234c1db989d056e061c4809439221605c455640ff97660cec07f83970245052e062918482470cec07f828f230a08fc9648277016609f4138910b2426451c09186650c260a6414a80d1019649649008f951122138c1fd8429086a47dc90485e92c01048e19d80ff259209c48a3827d242602cc053809f024a4ef411f81190e920a3c8c281391dee3bec6d18d7d1a4633546c4814b1b2616343ca93eb0196111c4028c0b11ee3e5444492d51ade01d409187ed0a1b084404e428f84ca4b2207fc749051e0cec07f850d230a213c94c83412da1143619d828f0e92155c42782810a1a03fc09293bd0f1252ac8fb943f117e243c1a088cc921f4ef4a5591f7287e243c90080cd27b9243e646883f062a233619b91d48f13040477c8efd29ae15443c48c15121e475418b9405119a261c87b9201191a20fa487c337066a2e72427c0ff0702368c6be8d230f2a0e0409293bd1b26367c2c6944f11ee4dbc5c78da08aaf0cec147874928e203fa286c0ff070231dc2ab8caf11fe21349bc40ff874214348c28119109e451c07f9293121e1cac909933b27f903fe80080ff250d14361d082b105661434c2c8e73228e442c46993952b4e2f4a286cef91dfa4004943852302325f0c885824d0a191d2619d839b06760e7419d8125051e0e2457a8749230a4a644c293bd295647dc1468c86930b461403c93e481ff03fc1258247242639d48854749a59226143a484e32402261e0668983b10e3e523a4c3fb130a0e2457a92c90f62049477c80f5277a15443a48983130e0abc3d49859038620fa4c3ce73107e43dc1a2989c93071f24466955e8e930a043718c93130e260c6288ca3193a12b49008c8d0e3e1c94909920f24121794330860d0d72230c45792b10c721d24659c53f14d1261696486cd015202bc4c2812501ea4ef4a5591f7190e22fc41f8157271e063c0e281c30ba6433a643cc93190e0f246514985a626261440180f519652bd663b8af5230a213c06580c5228e3e54800985f121e01542e79213031e4ff6124910a95eb348c96493fd055e616457a53fd99aa31dc73993fd16c94c4e36680af11a215f498487cb107e1dcc0c74cb3929e02bc46893730ad6528a5bcc21105791fe6c3c9208851f2ecc14742c58cee617a147d41106761fe41478cb31b3a37c45bc839712f6461415d82c5240212fca6b8dca99674c4c1cb82c5240236d498987f9196625ec8c294d7057536d66da84bd19494c4e14787f916f32de41d04cb3898a35f2162c2c516f302cc964455799663194a278cae858b1fe414783a1020213ac77c92c901c21544054953f29ae501498982bb058a0c5ca2296d118ed0a3e3fc839d051e36746f8897b230a0aec15c839b0422266c19591d50aae0fec25f94168aaf06440ee81db039e070c9048f95217e442c2f595df2aae402a286c8bf228d0a3e3fc839d01c203d44a7828f0aae2de2147cd7d141e28441478db526e646142a8850d0575155e07a894f0736) (q (ReplayFast.packedGroup 6 0x119c006803920ba411c17d921507164ca20c3c5eb0352203c44880c12c0240044c39212829742fc2f58f95230a06a4275870524261ef48fb98792c0222ac45688111012057c06082111d4a40046128fc92215013685f91850bee1c5c02682110d41013671391f70bea16bc38b84eb07f612940d4867d2bbe2f5450488070b0e590440892d5112e0304433900108ca261c22492130fda3f248a3910b04da5922023c0ff008e01344a0920f1df23bf485f814b0322061c90481af03324754885810900ae042c0888d610626411a0c3c5af217e061c900819100625e2c8a3821b0be256f48fb802f08b60c6c1fd83cb10ae22ec402431bab7a47dc22d80312f16451c33185412d961b8c38690010d124aac9094187832200c477c8efd030e48240d781990865062e18d85368297483c018978b228e086c2f885af031648040a592090de2107c1fd807924be1ca44c7910b201622b44518804883f4824900920f00625e2c8a386632986150415787292d96263c20f9000831700c4bc59147043617c433181872412062c1fd842923ee26140af9213082f203c4488c9c8317061c90480312f16451c2758713242618340c596cb00f6400402b92d12215062e018978b228e0714157910b013a4b4422941878e4a4062026c047241e03fc2d79185009a061c0c5860e805b0f2c016905c831706440188ef91dfa105c8a3818b2412067c0da8433a216475402b8421821201ec21084331a3d062e33184351e9a13ac27196cb00ae1b8c38584832002442c90989b5177e4e020c3d20f230a16bc0c392010dea00c420b91470916198c0c583fb0b82482439985e50aae497c0df910a8b8348048c2920f2b7a07648fb925f08b61cbc62884b7166e1b445bd418b8b5e061c90085410e661d240ec84c916dd061e8c28031082e122c0c383fb086a1cdc9f641878062105c8a39185241e13ac2718483111240040c589b524121cac40f86c90da21f9c737818683171b8c0ec96351e9a1c2c1178057242620fc0c5404da30a011c77c8efd217e01340c881a70356064c8ea92092216015cb13948506326224b64404da41e461485f804701fe01342e086408ed303248004641a30a183e06892008b830fec11085f1094a10a421a91f72412057c5ea86f3101e59043f48891113218f432088930b82183c3438e9d05de5342026d20f230a42fc110804d2402052c3998541898632fa0a5d5bd23ee116c2648a08809b16bc27584e3241e00c48c290bf090601342a0814b2001013637182212b7a1c2c8fb921302be1984403888f2702442c02b98a4808f011c01d804d046a1da43bdc19125751da67ca920f18aa482411a803b2f1602748a380830cc640043b492ed2216093468086738ce647da3b4c8350376107e84e910a82d7030c900404d808e00ec7ca80ff230a01340c881b702d64822026c03b009a08447d2848a80d70844970404da30a3e542d7841f009246147ca806b07f6013439bd20f241217948c286f30076020c04e822f228e198c2ab910b1896484c39596010c1a091427388ab090634422abc2410c2218f4448925880d746140358f948a83560c275441fa30a3e549078049230a3e5402685af1f2a1504218841f07f6389c8fb802900763f4c909855722160704c30455780963f2466388168a8301342fe803b09d6138c7e986e30906484c33083cd2216070445443cd9f925d8c9c040479f2a03fc023956280d713ac2719581009b03048004049819e4802023d0bf1f2a483c035821b228e011c8528197035a442c8ea825718b1011e90790bf00d6086c8a38087042256ec90985f11f2a16bc02483fb009a4804bc5803920ba0f349048c9d19ae011c800904704b6504a1e6d78b007a47dc1fd80872b76484c392841f09ce120c1e68c0f2c7a0ae4251837b2e010f36330823f04b6095c800910b1e1e57ec6418812809b086c8a38211094a01340619000809b021cadd932704b619e4a5a8c188093483c04395bb242619842f88027029a16bc77b8efb0a824804bc584eb09c600e401e86e30e4a120c82e91f724120efc643840b0c1a22ac4568cd70b86223c4298049009a1adc17d83cd0ed21e4c171853b0e6d150604395bb0a8247dc01e978a8a831e24909920f0dce129422d8c8116de36dc42c87290fe25e2c3f7803920b901ae85f85f11f2a16bc629920119de24740358807101e389c01e888f0fd22244904978b228e15041fd85568a83198c90085af284613ac27192150dc61c4c24192632426162c3d1860d193a18ec35b85410ef623ca677d0bf1f2a3be477e8191214a065c0d687252216475427384eb0c3e4f8c64483ef0a6e0c6c12f97c28aaf32749098c8d0aad327637295fe8fdf071c885804b1a4d01ae8fb92010b5e3e542f8815f101e224464384eb07f6139c1f7966f02be20343f7802700d6442c999855680d7012c0354c878dc61c9438992092426102caff4c53a17e3e5477c8efd094a314c8fb803d190e06448528197035a36f42fd842b0836442c8ea96cf0c3e322497e831b0caa5f0c6b082a51d95321e01e85f11f2a247440787e9100b130c266978b100a1a22629d0bf0be23e54203845b1902282442b8191214a065c0d688bb22164754b42861f24261c34131963906264d249cf4c5184860904800910b037e09ea61bc2110ce52f76301866f0462) (ReplayFast.packedGroup 6 0xc02384571df23bf412b816b241242940bb807f9f2a01fc8fb416b829e0844907821b228e021c00182570416173c2e39333038e400432a872502d505de23d811c829f484c90786610006011c22b814f241218343729117116a22e496a888f258605dc0fa8f95048e09e48a3883f266a1aec800848300aa0994aaf427983a227cc11486070c1248548fb8fa32e9e4172123c03503a23be477e92cb00ae451c99a9001182a098403d961301f215449a741f582ee484c0238457222e22e496188af116a20440018ef91dfa23848fb81f5221606949ab889f2bf6480411f883f200211a4238822906b261620fac003037608d495c4177a426011c22b91171172202c45a92d51022000c85f90eb1f2a05dc8a3933520020734885819911b9073613081c500aa557cbf196ca82ef011c22b91171172202c85f90eb1f2a22d4408815902ee442c0cc89bf2bf6057c015900123ee021c82e805507824dca0bbd0bf21d63e5400181c504ae4d340bac22b2991053e0a78c550005053e90792130006011c0a78f9503be42fc2f8866108ae05d48a3817720024cd441087e92d0a1a2490086e32fa105de2f880552d963d341fd842f240247dcb42802f10aa0f2a0bad0bf0be2198422b8ef91dfa08ac043859d023a08fc12d82572002442c309817524021b9cb4284851a2222d20bac1df0e4a5f420a7d0bf0be2484c0018047029e451c0ba910b107e012c0cb8613211205da0bac0270be2115c99981c720024cd440f882125861fa4b428c6b240211d48fb8a2307961d541fd893f2429053e2f88003008e115c77c8efd0456053c88581972bbe201c40788110fd2582cafd9685047e40049008173981e616423b8358829f000c11581c704ae20d4b1c81ad062a4752001c0030c81014e45588ad1022214c0bb8001079501462028cfa8093084463140038102000a016c1cd3129000e0289201241e05cc90485e5230a1bcc00193e7008e115c01680492216067c30880530422122c73d876880a7032407f9001257a451a024d20f230a06fc13d86232002585413791470916014a016c17300a248048c2920f24121bcc00193e7008e484c330802d0422122c5d3910b033e09240c390010b3a09c4222402da41e484c330805102e648048c292090de64f9c001804708ae012488b88b5111e00b4885819f270212cc87c402d80aa484c01a8457037e01ec1fd802d0fc647da028c17300064f9c023920f2412115c23b847508d601440a7821102ea122a0a7c5e5230a1bcc22b814f2216067c30880ff228e08bc0bac2732b65053e0df862304f25852028d1f7241e48242f291850de600d477b8efb24261cac33081f522160144108848b088a053c0ea92ba829f021c909918522160924904819f1df23bf48ea8271200221c477f83591c82120c10688bd2aa2317c9a840518492067c0a7860d0cc20efc2f286f321f2445c20483fd116a22e4408888f0b8622bc0ba81770d721dac3c9863b00a22fe4a2641f5806a483c8c28057037e01ec1fd802d03c3084495d402d8bca43e488b81b511724754961810b005905ce0018c4f27cd052e02a807a81ff198c12094d324b1000e8c280030c1d014e33192ad136901263b492008007483c8c290bf044217c49f3804708ae11d48fb802f0006482437981ab137e2ee440784f70fd222442df868d0c761d3c9d84003a17e00bc9079185044217c477b8efb0c563d3c8858193137e28245dc8807101e14f440892d50fd2620c90980ff228e08f412088352c46014c0f080030092475207fc4a500ce3bdc77d8087224e4004123804f3062014c0b98615082a216c44283070dbe46fa040c479008d01fec3c88e12fde3272024c6630bde201c406880f10224b5442b87e902e6588c16383cf0d160c14181807f0102163c3c88564808f03fc02381f504720124018809d0106052c90080c72001052e0fa80490062052a0fac88303e9090e24181f883eb01240fa9201230a00c4121809d01061da2121c04903ea480485f9185006208441198093228e090c90486f7035610cc1fd841f23ee0f041f4860114421194229910a88cb06ac120844888a7055c02b92792dfa04da224c5eb0c22402c45588ad102220240bb8001249510ce0d58bf523ee101420f42438466451c10895bd23ee090c909870108660644ad444338a820fecade841f23ed090e77c8efd04860fec2118437083e069c0c991d5221652140848536883f130c50442438062090c0c8819300f6015c8854243aa1e201c40892d511ba4cd48859001039a5b2a0fad0bf230a00c42d781f51f4a451c20f92130e0a1a8a0fac5af063648240d584a50cfa08441199147083e484c382953f09d640041fd8429048601f48fb950f17aa282440385872c824b5444b81f510ce199c232441f863648242f581ab083e0fec214960123ee22b4404950e883f091418d92090dda06ac2718bf5090647dc930935b2a1d0c6e38b90188093220c0244187890a3bfa0a5c2390e3e4c5c04e4049a17e061c90485eb214a052c9008f95009208e477c8efd063610f401e86011442518c33586a4863710342d785410f7a329438391f72426183431e88ad10a6130c4704187993201220a5c0490e3e5dfa026d5b72b0d01264418f95230a01247ca9185217e16bc026920902960fec0c390eb04223a947d280872c92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x107c8468f67036245f2091c12302d63d9a0e0c1c1086a00d4b91424b84963c8244fc2530cc21862444cffb042e3f52238c5e526ae198ca2d407f987611c403f4885923a555c9ab487b87f613aa43bc0cd23f521c608881092a291a2e20a868b2119216e9618fa290b3065c7ca485789f6416242ad131239e086c85348518cce4cc240bc2f123fd20362658ca4900b017487b47f1868e615a3f7d0bb0436450a3f4c05d2abd1ebe3d791ef081a3e223d7c405080e3e323a4c74924051e8e79d8f8f04363d623c9c789213e0b6480f478985ae0bbc82046a38d4647ea3aec99d0eb91dee05f80c71b7d1dae11a803b05524aea36dc6db1d5d1da665c875e8d431a848824749a16e086c89f46db8db606640d28f3a8e6f242454f470b9f86086c7ea47018bd606c4b2190ea8dbf4e34aaf46dba16e3e340cb91028d935b2c26b98868d4744f410d90b48d4341c410d90e08d1b37fc6ec8e2b18163862345c1971ecd0806100942e8ce75bfc2cc82931669199e2d68ba28caf50bc943464196ca051453345f3a58617ca219ccb90eb5048e0918432864f03f419346198c264e8a30bc03b01364aea02dc0b700b6229a30ac5270af21f2a307c29513c1061e0458186827f022c138813e8c0f442487f84fb204d17d6330931480b7016c05b45c1807618fa2dfd2d511b916ee2dd8f8d036647322ddc1b7036a3de2238c0cb186511a67c680c11ff111969b9949c88a708849014445819242d2210c05700621082219cf2101923e2a20fc41f1e7606dc85b441f835606a47c64007800e3cea20acbd90352064c7a543e581a247ea123cf1d048d0f3e0628ffc860f210c41543058c1a184c88142c7818a3fea15ec59d023905ae0b5917a84f30c4c994424d8be2576c48e42478be2620a0e6c3fb07c9061e13694e882e7033c85a416b81863f8a091c0cf01823fda06fc6131dbe582a040c1590886610203fc0bf1fc5011e1fd8658800f03047e14003800601fc003808115ea08dc3018f95237648240238191034a05a488580091a99011e00180070102011c57a8f9508ae11f462a8c4523ee48240dd812300522384885885900963372040c07f0006001c02390bf0102064406f8f95131e442c0cc95a92411037e85f86690e0e019c0cb90a50c2e442c30c933324da2ff2040c00700fe000c02380811f2a037c8a3898f221642fc11c81732002318c904861102d661249534173847219a438382692fce12341c486d90d3d02060408163819a480206fc00700fe000c12e964881030204003c07f0006011c90780072412037c85f823502c656747ca416381be42fc11a845702c6442c0b98187240105ce0a7914708ae11d48fb8c85049a05cc8004187a6ae22b442988e10ce505ce134871310f623c41c482b882c7098c0dd827b2002030c97a82b681bf053c8a3866308ae086c06f8f95131e442c0cc898f221618440a791470436198c2f292d1200209a402a955f093248043788689116a22e4408880b115e26fc31d80010056505482e832f0216475206fc5e508ae43ac406880f10ae1fa4470868923ee1bc423a9200800f01fc001804701be442c30c870d241e115c62a90bf029e451c331821b02c606449e881971f2a061c800804f00fa22dc40f800702e647da003c02f000d061e386931082c7315485f814f228e086c30c870d02c640044678807123a057c7ca91f703be05ce217865682c71c341348163240203347ca81df14de0aea0b1c26918aa42fc30c870d08ae11d424c91f70db628242e3959e829f097433a817481bf01fc001870d008e098c0e3809b056d01fe0018047242601fc06f8af51f2a053c9048173221606943068f9508ae11e423e920123ee61e437585e902c623820b9c00300fe037c0dd8c44829f000c03f87af01bf01fc9098047217e037c904814f221611e423e816b240247dc42b86eb080a22c4805416b8bd6115c23c847d240247dc01788be829f484c06f92090c1a42fc2f5807f0006011c22b814f228e11e423e920123ee1bac01784050796214442b888f1162269c31e9001039a42920a7c17300fd037e85f814f00fe484c001804708ae1c642fb93392216037c41f847908fa11fc90091f703ea3e5443b81df283e05ac15b92fb04ca400424285bb030d07d62fa802f032e012c203984b2bed061e5c584cd171105ce00182572c9105ae1db82bc81bf000c03f8719029e19bc9c94007a58605341df8a23000e037c085905c829f01fc11c800280ff000c023920f029e084403f816b228e086cb9f416b8b3a08440438ef91dfa096408e407f829e0844909920f0006011c22b8f9502d605cc8a3803b18aa48242f286e5030e1dec03f418798aa482495c8475037648048858177881a34520b9cf95241e1984001804708ae4b2c88581732412179437281a500fe3be477e817682e746ec001416b9f2a053c1089213241e1984001804708ae3be477e90bf0be2086c8a3816b2216065c0b992090dca01fc0bbc47502ee480498a900082e7484c3098197241e053c10d91470422198402381732002094cafd881303ea47dc23a92010dce061a0fac853241e17c40a6866108ae0efc511888d09ee1d3439a9295242905ce00180471dfa3be40bb825b181e05cc49c417784b6021c0bb417384b605ca0b5d20f029e42fc10d9147010e17c47ca82112426) (q (ReplayFast.packedGroup 6 0x34f255cc3291572130c0a2986315812ae60a28ab896870b041b591be95e70dac0014987980a2d0c4c3809b0fd62bcc5ca834317512e564c387eb01362d0c579834315522d5c1dc875b1bde2e52579c381155204641c483b9076e000c5cb8d631c7a345c6ff8e371c8616242608fa115e52e5e3ad8f0f06d60a2c08291aa968730145a1809b07563bfc4c38d3f1686026c1c0832906862aa41c48b9f170a2e5ca9697a89a7f2d0c4c3809b03220e041d58aa902324b241dc83b7070a1d6c7398b8105163bfa5c0d1ab21e205c4bfd4b43980a1fac4c3809b1a7e0e0419483ab06862aa41c48b8107721d6c53397910ea248545a1836b2ee22d6a69fcc05130e026c3f583ab155204641dc83b70eb61d4490a91ab06d60a2c69f4987867e261a787c36b1ab93bfe46f8dfa9df72c2c15f8df49a7f237c69f4987930e5c5c4ce93bd01d2562cac486050136025ca3e8edf825a49e24c3cc05130d3b6e1b591829c834cbca9a82ca967f03c49dd94e11c5d239e3b3836b2a7614444738b04930f2cfc3f58eaf130e38dcacd8b091c3e124e1b581210b1e1d54249498786523b2c720899b1a1a33fc319879106d6261a765cecb16164eec7104ecb8ece0daca9d88e715f93abe55e8d57057e026c69e4b3f86860ca459f8cf71b6f36dc74ac145162936de0a28b0f207e2c0267bcc9b2ff636dc7cb8b4b1a0a161c67b4db79b6e49745314c9b98da1d9c0a28bbd16222c0c266858721412cfe3f5959906861fac1948c9b167e33244cd858b099a1e0a64dc7eb065239d404d8c9a9ceb05145614c9b8ece61740a284c319352fb6ac59124906720cc87288b7916e2fb2720c343067e2d12590c76d164137be1b594368a235384288952a9b6f60543a88c6d11d654bc4cd4167851243c40b38e951ce644ac8d482511fd936d60b890ee99ef42843b38783133521ce144829b1959067667b887330f606725c3c5af14f22eac15f8b868fd730143f54d799f6e3e7427d8f3099ef21cc7a281931ea521ce7b9987b21351fae1bd8379076e0ddc1be87eb0b3a166c67b8343065221cc471cb09161a2c2cbb88afc90e70a646a6875b10e6343471b817105120284b2c90ef1ce63faa439c2991a9a20e6a1d88731a165dc467f47eb99ee0d0c1be8377076e026c3f595329067409483647eb9a9a1fac54c8b0d16162ab4a658d788fd7037419482990fd60a6406e8329299620cc6868df51c6e388407888e32cb214fc41c4833853221cc6da8d0a8fd738ec6878e3929961d9c9d08e230fd620ca6dad4ef057e537c5054d69961637d415f8e369a9b4f845384cf786f20dec67b4b8191be2e0267bc33f19ee0ca46a6809b299633cc68b85892ff60df4a968d109a9b33dc1be8329028a2c64a65876d162a026c5818bbd15de161c688c4c3214133de1db8d4d06860ca4a65809b19ee34446b48b489a2324bc47c88932972620267bc32919ee34446b4c58b0eca1d4485084c3028a2a9a67bc3291ad233dc6bcc75b065221cc1448bbd077246aa6b4c5432a553536194809b06fa60fc6938145162d349e3a887672656130c68fc14515e134460a28ab08f07150cbfd86330b624d643c14cf7828a2a7267ac75b02e20a240a28bbd21dd33be078939d125d21ce0788873125d337655a82bf19e92dde65a8b76998f0b3c5004cbfac921202652cc6d1569327633486d6993713345754c998ece3122644cb1116324e241bf8a9e990f1ad4a8e4c83af7e345a640d3b723a92cd614d8291166931ae358951c84ab09549454c638976571a62cc6e52329314e72091d498a32f8c5f097e317bd05de375817688430724210444983321122627c03719ed1e2617487888ce70844339417f8bca3272081c10302fd080e3cf8202900b09b440247e984c21fa2597c52f19111ef623e87bc8bc3178494e42fd86c60bf24d4c0a520991ff605980172949188e1488a6a84ab2cbc12a44878a7a121a2b0c5611351168e2ce9480890f03c43b684ed0b46121ca124565896e35e228cc6230e61121e07884ed024214f41f685190aca1ff424398509877051453f4c33a072462c27d91a4984b0e544d94c158992130c6b447fb824202843fd98a89817162c91d97b48ff71fecc28488b8d0a222a27ec59109f92ff60cc8f5289fb0f2429e875529f213f25fcc76529b52fd626c988e97b3151419d48e78e9e163ca6888e72ac1299e2c78a66945318d49b64327adae57e419347ad81f20d0408b455f8b2213fc51493690abe23ac3d64ba38a9e52ca5c7c54f2935261e9fa898693e727cc6d64b8ba6de261a2d0c5a128d1197632e91de964f163c5934b7b96220afc6fd44df89be2fcc381908096bf337ca00891a966f2ebc6534b278f1a5482570c14315c10cee3c6876506764eba57ac0f92d3d29be2c8937494cf16445054a238b1e49ea4f9cad7057e36124dac8f911264eba4c3c58f171d26166ed84bf1c0125066b984bf1b0124fe2c7874f0a7e2c9a20bc5eb082e43aa478c7af11e10c662e2893e83170c640c5493f8b9e1a9249cc029193523d625684c31b1108060ac942904020e82478d1f91f16102c8f648bf824a23d245ec3c3078a4afa45dc59d2a6522de00682ca916b125404848b1810e4f1a345c0cb1b7d119604a8464882b1a2c20a90e8914f130c5af45bb8e725ca220fc5bb22fa45b40dc8f6682d7) (ReplayFast.packedGroup 6 0x31aa22acc0527790a660b389010779047e0b38299023e145c249809b08aa144471c8d0b1c3e38dc6ab8c1d125d14463ad96590a2234347108d591c764fac9da88808a2353bc533851106d62c948e988e5065e4deca158d0e8a23356c5c0977288ab059c28b809b08aa14444c38fa11c86358c68b8dff0eda5cda288c7eb01ea1ea443988e312ba24bc681851119e1257647b88fd26de22745138a0b18c63712471ce2d130a264a439c1051a9e416c6a047ebab320514580851115d911562a185170eb6059c5fc84552a5a1fac68c8cc91a0a161cb9b809b19e51fae0b382ad0a2e1d6c5fc84550fd6026c07a89870f52238c4ae897d10e6130c26492a092bb38bcbec8e0291c735446a197451a691fae1978543028a2c645de91ad27ad115628b8167055a1d443f5809b01ea010c3d4845511c60dac51291f52522341a471c58b0a86332c4ae8cc28fd711545508a25307d145e04d97bc89270e2408f82ad0532145c3f58b091c3e38dcacd84931aad1fae1c488e30fd63432471d6590eb60e240b383bd0f9e0e1c3f58b5b1db633123f5c32f1d963aba28bc38902ce047c15683bd0f9e0a64531838902ce047c15683bd0f9e0a6404d85170fd6051455947eb865e326c73a45178eb6261c2a18455133613344bf8aa088ab1d442c58872823f0a640b3811f0546145c1d48aa90eb6115228bc11f12020a640b3809b0fd61d6c28b8db511c6387c71b959b17f21d5445b91b491c736d43ad9659077647aa28bc38902ce026c3f5811f120205141dd8cf488ab08d45fc411f8532059c22a8387070a026c3f5811f1a9a2e545798db511c6145c6858b211c6d145e55a8efa823f1fac1de87d50a2e566474a814514ca2ac4196811e8a2f261c28b875b028a2ef44398ab28a2f261c28b4783828a2ef228bc751028a2a9c28b445582ce0a6404b950901361fac3ad87830752049496480f501062fe40aa88a9116e171c2e597cd14ea044c0bc813501c611542c14a7580aa4dcc4fb48738ece0cbc69e47838eb60ef41c487cf0f0635346da887322ea59645988e1e8fd75c5c69593bd2b16562460247838fd629d44c383bd0f9e29dc5a5899b1f2e0ce43c14a77877a0e243e7814514ee2b0c1998cf68fd71fac53ac3bd0f9e0e24531c1451b6e2b023f5c3bd07121f3c3ad8a7513365fec3f59175028a29e45314a7587121d6c0a28bbd14ca5fac54a429982ce026ca65837b06f20a64156837d2f5e29d45798d69156a342c6578df31c3e1d54497876d0f7623dc7078643119224c46e64ab5a85a23e44498ab5057e2ab44408afc956b33b44408a0a94eb261c55a814515662c5458c8aef177a0cbc53a4ab5930e05145de85170f1a2a9c5588aed16021db42618bca954f1e342a1942d0eca23e44798893098648941978aa68a2f2c5c55a8af10ece0cbc688429982ce0de41bd94cb0136145c158890106fa1f5467a8145053235a267ac75b177a47ac53cc339065a2ac228bc37b2996026c1be85171ad2261c41c814514ee2acc58a8aef177a0ccc53ac76d1a2120e60a28b188a2f0df41bc837b2996026c04b829914f2349c0a288a90b8a062428b892f11f2224ca5c8a7519ea2a7214ccd4d1b6a238c41c82989b6b0ce41968d0a9a4f059c04d81451a4e145e5318ab10a86145a693cbbd0f1a299c3ad892f11ee4dbc3d3867d047a0d4c5004a7995e6051458b8ab514f20ccc6934d3f96322b8c5888a9f1bbe2c5269ed17501a24282677d2a9041d3296378917c97f3280499787b2975b0bac8354b9d80e25db25cbc06d1f692e161e183c5002e32d4bf44b81998a0cbc6ab4b5baf06266a512ca2530292d5e26495c684ab028412a41ada1a247840d68fac84ab1ac412a4309865a0c225a9c53f2ee22c6c199863313352d16c4e92f324d92cce28f853302352c6e3b2874f24412bcea1d8b0c88ab49bc22a4ab98b1242824c3c5890b0e282a419c8df15d51fae14d82911665059e1a181668a23130c4c94167930e0ac40b3809b0fd60e04554886502324b241c483b9070a1d6c739851115e620cc55c8b9f1a1a59641448db49067345c5d482c102e20a24419918495733e84579952d15722eb45c28795172d2ae63ad8ab895e71d6c6b18ab916b114461c28381259239cc55483b9071204641948af30eb614446ab8b5315730a245c045118eb614445ab81052e7914462a187512e7a2ae20b3c343130e14440b38a77028a21945cf4ab996ae54ac5ad4511867e0d0c0b389870fd621942888a6594ea29c45318c6d14c914460a28b452eb22e720b3c511130e059c58a8865028a38da0b3c1670a222c6c58c87650fd62b0c3ca8ab90136150c5778b978b125cd20b3c98705621f3c1c383830a2206443f58b971636345c0b38cba972f064454f816715652c6e28881451573261c432809b1df523667b980c51e51059e0b881668a232ae44c387eb01360cfc46c8791065221942888d0b1612566c0908cef06d62c6c71c8387195d14464328b9717f22ab42888b0c97f30afca1d8db319d9236619f8329023f23645cb814515622c5c576836b09864dac4c9811f277a2c025cbc7cf15e523662c58543028a23645fc8ca491b31f3c1c388d9172e5c5c4ce93bd2b165edc602c0e929aa3b7a5cbc75b177a553a55cc98710ca0cfc3f5809b172a2ae4550c14515412e566ab8abd057e))) (q (ReplayFast.packedGroup 6 0x31648c9455fa45a1bbc37a92388a831bb437b92308a2f08747df44b1ac7a41da22fcde922d90d4683b83992c790d2612e825b15cd0c9e14b84c685c3224c44042dd9ac635946a08c691a66351c42f8bae85971e2c3c482eb05aa406a0b3cf7505ba3ce208fc2e122c904162a082ca81df04140b380ef023e0e0c1bf96670b2e0e0419383492d1e34fa1a4c0ef07020c9c082811f02ce599c1bf838301362bbc5888b19153e1ac41488b1515f602ec36e80a51492506c7f443278136059c08f966701de0dfc1c1810507022ddc19385af02ce0e0c1a8859701260dfcb3383770692295c65d8e3d1ac637fc05093890f2a13144a188fb1c32232cb4794cf1bb25a1c12a863517510d260b385af07060d441bf966707022dec15f8c971bbe0d246dd43519c860afc7014105864e041404d8167023e599c077837f07020e0c5bb837730720d249dc8351153a2b0457682a3161d0d461c09687307203745de8a6727725bb45038a0b0cfe2bfa082c105064f240c08f41058136117c0b3811f2cce03bc1bf838107062ddc0499687020a221c12a410581de60e4533811f283a1294b4380e301ba059c5d180f9012e599c1bf838107062ddc1bb85af064e1d8c258885f0abe1ed447b88fb0c864dbc465810506a2145c5e28b2286a3325465383511915145ea6782a31b7104166a081051a6624c46a744b194ce0afca04899715ee282a22fc16701de0e0408f966706fe0e0c04d8b770693024c0b39667012e5a1ca6b989d01c64dccaa085cd02b20d221a8c36b09f909562a78b9726e5047e077811f06a20e0412a8b1486a30d440778381023e09545844351823e0954077838101362bb4261838130720ddc580899315810c9e07781672b220c9cc5d924908bd047e08f814504aa38da165c80d1b9612fc6f842b1812e4212151d3890d620a4491f411f828a0954077983906fe32bc08f8e3906ee355c090878d1c3e1d6c3aa836b144e37bc47283bb10764dec1a8918285335d2cbf4425581de0e0404d82551df60e0c1bb9839130e05145778b192e722b0a12ac255013603bc1c08377172a0e0c14c8af284ab095404d80ef02ce0e0408f8b1d0b16150c0a282a30f1a1d9447982ad8986132456c42a3960a2b948e28af0853350b447b936f3072299c5924255875603bc1c0825501360a640b3837f05620ef45c2809701f260e4a6b8551313a045c3ad809301c655049b9815b14010a6646f8df1028a2baa12ac6e3023e03bc1bb83810136095477d85433072261c26685b1112a4dec0a28c891585095604d86e302ce0954275811f0faa0ef414c82ad0c66196c406922e84ab026c37180ef02ce047c3ea83bd05320a041c080f90aa260e408b8a6701ba095457996592d1231e450342558c66150c26695c51d3a226c50588cb0cfe29aa08fc38301df059c08f966704aa03bc08f809302ce599c1518d17136226bc04b854f05964dcc074875b2ff662745cb8b4b1906196c19c91de8547059c08f966701de266c04984b1135a26ac04b854f17660b2c15180e9313a2e5c3ad8ce51692196c7a3863505360eec8cf44b1823e03bc0b39667133600742d7809b19ba025cc3f84b12d1203741658937121912c650582bf15550b2eae880f70cb909561c280970596165c12a40ef823e03bc04b81672cce145c165c54f176612c416545178b2e0e140b38255ad1e0952165d2c9171e4e1c1dd88870295095660192c881df03bc08f809302ce599c12a8a5714b238f404b854f283a026c4a384a530fe37fc0338e2b0546627407b8b971bb257445d4863501ba4db2151d3730cb90956077811f02ce599c1518b11125224ac04d8aef30fe2c0c12a8ae3177a1e1212ac01d0b2e024c0b38254854703bc0b3811f0b5e0afc15182cb0a2e1ec404d987f167e350a28bc0ef023e026c00e8e02859716bc15f81672cce0df41bc809b192e380c5bd8ddf1b750a8e2cb809302ce503c94787d11436286412ad89d10e64dcca9940ef823e026c00e809302ce599c2d380970a9e61fca0e84a501de145c3db84e50fd60374071875b0abe0b2ca558a67012e059c5fc815511c6008c4a380f7172e0fdc02a80571152118c2e285c904aa0cb43bc82a31cca3f2c0628a0291c7285c5269013124d157e71f8e011c5a35946ed867f06d6157a3f5d5d101ee19744938a5b1b66270a3dbc5972d1e627400b865d01c64dcc165875b02aa280232ed38317da49e228bc0ef023e50742528bb30136059cc3f854f012e00742cb80932cce0de4a99851716ee0374071875b128e008c0338ea300ae62745cb865d08c609563db8e25194e095458047b7865a196c3aa90fb23be475c0b887b71b71197671f8e011c5a376c5148baa81df026c08f816730fe0074b3385af0cba21cc47180ef01ba5bb450582bf15760cbc47340ef82ce047cb33809b003a197443988e330fe574407780f70fd624bc47c889329c222044dd48e3b0fe16bc9dc82bf2a763512439cbb302ce165c04996672d1e627400b87eb0a2e4dca3f5c167012e599c9c1812724f25bd42e681550bb61a741d482a3047919765d9816730fe153c2cb80932cce16bc1bc953316ee03743ad851726e662745cb87eb065e196ca828a0b057e1d4432e47eb8ece299c2d793b90ea22e1c15f83332eb6282a28bc5cd02aa05645cc451185221ac437d4493899a) (q (ReplayFast.packedGroup 6 0x5a7237ec0ef30ed1acebed809c867b290419e89208d5f46bc00b43af875e0ec41d991ce875f45fc1d791728c63089484d460f8e3e1c1c8404489824a0dec24445a1802e134c36890808ab314ec605450b852e183a245c83b091644ac10e91a687070ec48ba433f889a4c0424040a7814e01cc4b840af86560b041b18753110220b45344073867e02bc053838107062f6c1bd8bef00e6311a1c1c389067f029c0a280a7151e0cfc53e838314fe01ce636807287072a3c19f8a7d0ece0cbc053807330ba130c26484cd096e156219fc0a70292142c0578e6686671e6c09585ab06c20e4c4254309825a2432057c3330a1602bc18480a7155260e4a65814514fa29fc9f588f711fa4dbc44e833f150a52344398a82867f5c5c3a380a70b122c8c03940af815e142c199c149014d04ee3b293c8815f04ec05742e18f1a1d4c29d858711ee23e4321936f11265c5465087aa815f02bc1c082e1014e14ec2c38a8306662a3426685b1112e190c053853b0b0e0cfc07c85510d66045a199c0af07020b845418a8f0666225c32180a7067e03e42a8811701ba5c52199c381014e590426184b7150a2a1c19f8adf168902be057889526f60ccc1c140af814e590405782e1014e051426684c3096e0dec2acc12b150e24145418907151a5f745424383815e029c1bd8382815f168417080a70c621db40578be917be051453f855917c61bf42618be118a249b4354809f0f7223ec41286ae8dfb029c29d88e700e515663b680a70a76161c25b8c870ab2029a057c6310eda1684053853b0b0e555425b93eb11ee190c05385870a761db4aaa8145098602bc5438c130b3a528c359c0dd109e1402057c0a70b0e14ec3b69555098605149f588f911260b8437e859d102a1acc936896712d22a3405780a910d120564408c0c8dfb220460d46b3814e161c29d876d2aaa031c0a293eb11f62094bf186a915be232435788350d6629ea357c1191192238a318c0a7129625345e3814514fa18c4b2084c3096e2f345e780e116764b22318c89526f64cb43b28bd68b43029c29d85870b422f1c26681450b6229f444a937b271204622d0c0730eda029c29d84cd11cd156608c8c3a8707051453e42e182760e0c5478383014e161c29d84c90b62156453e82e1113115661c180a70b0e13241bb80a714fe25f45474383814e161c29d84c90b6222549bd838106f60ccc5e3897d17ad0cce497807282770514053c0a700e61abc46f833301ba5bb405385590a160e0c09d8865188504ee05386af11be01cc19980dd14be190c46b887f10c220bc2ac850b02760e0c2658c9918922f6c289854f2f1a2052199c3830c62156428580a70d5e165c09b812515260afc60f98ad188625cc4ba8085024e237c09d854f2d0e4704c578bdb106a30ac59580f106661682318c0a7105e1abc37e85590a1601cc3ad91250b2e04dc042812711be04ec48c968716a62c6c41a863112d24702357c0a70ab2142c1c1859700e6311c4248a8f0d5e5a1ca998bd71b662faa357c0a70ab2142c2cb8919187e153c4248a8f00e620c4184858f0706311c3c6882f027603747cf947b0a0219fc43c8c1b279e62bc61380a30d5e2d9a424c0a70ab2142c4b6896b270d20c637e80a6905f029c09d853d11bd1b4e36992828ab3050c2ac456186e247522acc0a7027601cc2b0878d0ab2165c37e83090a7a20bc1b88072905f2a3c2ccca9b294515862ac8383188d1566053807311be163c29f833b0ab204ac1d58383014e153c4a49383028653fc0738a9328ea4b222acc0a700e6237c3a783ab070604ec2a7894929fe15645158bef07c24ffcb31455980e6237c28ac58f0a7e0cea1c1c01d014f0e0c2b080a7073a15642cc839b17a6142c28a8be706c60cac1da8845109220c44498c3924b6220478b9719061115861c189010a15029e1c1850b12021454417838312c6259496480f5013e0e8405380ad01664dcc6118c39187a14545f3882f17a64fac47d88750706142cb6396c10ac23022417c51517ce0e0c2858c3d105e2a2c1cb8c390ab2513c19b859911fe21341b183b4905f54c41c1c51517ce0e0c5458aa907020e241848bd3187a4fac47b936f144e01ca1c1c51517ce30e4039953b17a660e41848a2711ca4deca27838318791456481882f17a60dec54594cb061201cc28a8c38921b0264232482f86ee240a28ac2bf065e305c28a882e9207142c48083910ab216641ca8c3d071a2f4c285832b00e60dc4755490182862a2a473c58b2e3d238e359883491bf1bf418448878b262a9237ec13b07f603a45409370861330c437e8309185a04ec0398887186a1e343b28545136a513237ec309185a25844af850b0dfa4e1c54446fd910e30d41848c2d186204ec039878d057e282cc568c2f0dfa2624610488786120074616430992e20c240a2837b15110c265f28971028a2a2407a838102320e245e88c3527d60b0447c88fd273622744398c07110e20d40b88308910f0d0c3d448738992571c0394541850215042af485f8446085c89f91450efe44c241dc48b042a088c8af480d883a10b429b47ebb1361fac86b821d210d1fae10c822522bd1ede25c84b31ae11ed60ac94e28f133eb40cb91108f0b1b94373922e8ef35c3c8d492410dee48d232ec07b27a518d631a919123361b9c8ce46358c6a1bc437591a28c6b) (ReplayFast.packedGroup 6 0x178600892788887004422145df80221e72078c0110bc5008e0088022817b03c405e45dd842a596a2ecd19b0f5645ca2e9c5cd2d79172e2e590cd0432455a2e5c225043a41fa0d6c1ad0b9606bc0d88f868b974f6485844538b9642dc229917c8b97172c10f82252335172e86682232125168610a8f348ab703bc3e14559843a447a285cafd057e387a18cc3190ab5137e07792ea89a742f486a82232131133ebe6851c896303bc258807286730cb419c8cd88923124440b90b489230ba417690c8831f08f4077818f00e512261ba836f16d5104e2ff929e87ff03bc97443c387860ffc8d882e723c90ffe1e182f305b2470a1e2c6d50fa90f0e833904305b6412a1e0d65916610d2e2e385d70ed10d264198b0e864f0d2419384ad096e37c21a4c4b9098a13346f043279c1a130c6f1428382b60c9c14189e285c3590493a8c108507056c19382830bbe17341a487592e2e275c4f382e113da0e6c6128c6d13310b86170942c8693056c1938911028a0a0a04dc09b014d0c9e0a4828385060d241938a430286247c1ca839b137a268c18f8a3e8693056c4ed8327803a0a0a16bc363066e4b7ca27428385ae0a0c0ad8bb3283a1c9c3eb42d7948e0a0c140815b13b60b5c52183710f1a0ed4422937b289a28fa141c283148e290c0ad89db064e05540ac823d0bb6173404d869f02aa056411e815b05061a64053833d8fb23a92193ca0f2d6628fa141c15902aa08f42cb854f0bb617342db828327bd0b2e165879285af0cdc51f42c186e229ba141c479202d08f611e9077014d056e07780730bbe05640aa815b050641dc16083b926362802160c15902aa03bc7528072850703bc03985df02aa17340ad83bb076e0a0c500837506d21d7ca6589c4850703bc039815902aa056c85f91bf228e3a9416b8213076e32020f8d077031f0eec3f5409d8022063c009805d0cad024e04980a680431db43dd4019ab5a482200bd3eb11ee20f4077807306d20b041a581f1023100463c380191766006400b80110756245200bc0170032007e26c941c802300444f480ef004200642ec85cb17e6007c34f402180221bf44f440118022008400c80ef0bb2172c34f8bf330ed008600880190fa60082008c01118c22792010c01917ea005a00fc4df29b9004600c85dd0b961d5c00b83c1078a004401084d921021b4400f859509be2fcc65f921522c61a6438380a7042a46aa00fc0170032136484086d10bba172c3ab85d9003e274407780730fa6082c352921522c6087492340218022008404e86fd13a1027600c80170bb2172c2ca8bf309a21a7c07792268043006400b83c3013a4a0c3e38020813b004400c85dd0b961d5c2ec89d10d3a03bc3e88a15248d008635780188023115c010828300221bf404e40118b96176434e8019002e0f0400883c5003e51bc26a926923ba4204134827516e20764ba342838b96115c2ec80210d3a00642ee8757002e0f0437e89e1013a19fca3791dd193e2dc40ef91a4813b27944ec89cd2d462782010c019002e256426c90810d52008404e87d313ca27644f889cd28aa03669b083e0813b008400b801909b2115c2ee85cb0eae0f042ec9229246e116c92386a501de0362010d40d0033005c1e280190042027414189e913ca27644e8874f146e273419e88d11dae1f643548326867b006414189e913ca27643a7809d13a217742e587570bb21a743ef939913c10c9e04e80210bba172c3ab8017078248a4193923712f2135c51d432789860082026c04d0df50a0e0a48020813b02742d088030136029c1428017013a134c4dc8bc3064d02762ec85cb127a2f0c00c87df0bba172c3ab92470022172c04d80a70a1646ac15c834922c6086c97390da804300642ee85cb0eae290452283ff0042027451e87df0506026c9238681014d0a0e00c89dd013a28f414e8a4107fe17742e587570fbe46ac2ec82390d3d027600c80210b3a29041ff89dd002e0f0404d85a124ce029c4018283064d008600c8a2d14820ffc4ee85dd0b961d5c00b83c1078a0cf450880210bc2200c1468327013a104c3ec88d117f627ec67e83c92319104e00b83c12452116c1e4923709ae27ea193c0190bba172c3ab83270c1e46aa193c7d90e362fea04ec0190bba172c3ab9247234a1f643938bfa8043284452083ff148a00642ee85cb0eae176451e869d0fbe4e6200cc019013a29041ff80ef0bba172c3ab80170bb2174c37e80210d3e26e426790108043005c1e18020813b29140778073002e0f0c3408685147a2844010d7db0911006607785d90b96008434f801900e60c9c3ea809d142a1aca04ec5d90b961a7c2ee8757002e26e425284cf013a1a0452a8a4d146227fc3b28979092259043c086a9112e2284573936f0fea027cc02822301a50c9e07785d90b96008434f801900e6005c37e89b90826129426783270d02293451889c12c821e441b68b8b112d0c9e2c58327149a28c44e084912c821e448104327864e28d42ac89c2864f162c2a185b1112e4dbcbda8327136d1eae3bf91a48d6717742e58757013b2f0c923402181de005c00883c3003e1acc04e40198042006404ec0ef0022007c04e8489802e16a426985a10b3a22f42448cb48043006452e8a390b0e296407780170bb2172c34f8a510dfa26e42678a0517864ea200cc0110042007c00c81450712)))) (q (q (ReplayFast.packedGroup 6 0x566c4009118937b0c5413f49bb8156531a4dcd3010c0208324dbc0db0045080607684ef0d66195c02f8666820304942d6930919720b140a08101040126d62f28611034a18f24d8c675041526be3019344935b19d40fd47ab8c0625fa31ac3430779157e3d581408a8318d42a086f30abd26ae31480f0934730dc24049998bd2101430697f085cf40f48b582e72355263623c988e9313052400b484b86e22c9a0a3c147002d0846108884a930b08448964835842220d24bfc21125e1174e108932086a308442e9433384220cca18cc21106310ac61088350814f0ac405347b58f6a029a4bdc211279903be07780a692f30844a3a497584224b720dec211037925ce108963e916308444584971842258ca100c201014d25b6108933c9003084440042bd84220af2040c2110101080e10180a68d271a4c053496b84224ada4b4c21126fd259e59680a692cb08445394963842241ca4b0c21118bd257e10892e892bb0844bca495b842240aa4abc21116a925361088ba681ab084406a494b84224e4a4a3c2112c7925161088ea888cf0844233494384222cf234bc697014d24fe108974e927b084460c49378422256a498c211143d24ae1088d1292530844749448d84221232493d54d014d248e1088bb092430844c2042098422082248fc21130b124661088c0e922b0844c3a490d8422548a483c21128812416108977692074fdc05349018422354a47fc2112f9d23e610897c891cf0844bb548e384223e9246fc2112dd523261089634917b0844b17488b84224b5a43ed60f014d21ce75c80a690db0844ad94865842239ea40ec2112b291fee10895248d7f0844a0946a584224aba34cc21125711a4610892b489db084440e44d184224a021fcc21124a108ee11d80a6846f08dc053416182c2029a1bdc21125cd08be11780a6846b08d405342398472029a119c233014d025e04b80a6846308c405342298452029a116c22d014d08ae11580a683ff07fc05341fd83fa029a0a9c21102a505a61088168856b084415a42b784220ada103c211040d0ae610882b8869f1a4405342af855e029a152c2a5014d0a8634c80a6841b0844352420b842208320fdc21104150476108811c82430a8405340a383f6029a039c0170b2e01cc1a493b280e7005ca0e801702420afc1bd8073149e37ec2a7886509a238545e283f9174a0d0c5cb846480e7005c09082bf06f612941a784d10146294c4328e290e9e385c1f681390d7e151407780730eb60dd45da8fff09da266a051c54501465a1cbb3899a8d3b1e6408b40a381ba1e342a280ef00e60a0c3a8837510fa5d9c4cd88650272381c3ad80a31ffe13b61bf80ba86f7005c077807306f60d3c26d89fd1bae21944398dc2869f005c07780731bfa284c4328a6714160d3cb4380dd06ea4e121bdcdfb09b63752090c59701de01cc71e8e3f02423574a9980dd1c7a1e345258865178a38941ba858f10fa4d546e988ef09b613544368df91236384a090c78d1496129407780730242219471284ed0b1e0dec6e984db09aa37e44458e1286f7292c4328e2501de01cc1b6878d0a7a0dec4cd8a9b2d0d0dee2c7854f0f1a4ddc24388f71c264dbcc578cdf1bf1005e719801713360decc1c8e1d0d3a35543fd8e35144e23949bd944f1c611fee1bd801717e11a761bd801706ee266a00bc01706f60de46aa8e3306f61a7400bccad06f61fec58383891552005c70e47fb86f603bc0398e3306ea1fec6aa94cb1c3a163c3aa837d26ea38d234ec2ff047e046482f45a58f8e40021bdc37b133638cc6ce85a51c6a38c418f81431aaa0e54583437b9b3a0dec2d2839b1c6916963d887db1b3a38cc1b8800286f7050c5834017960e005c6ce8e3506f60e342d2437b802e367471a837b0b4b266c4fa8e3286f735546ce839712f60b5c71840179c6a16941bd80171aa90d261a4869d10c325243ef469d87120a0c34e87d4869321844918ad101de01cc1a48b07003a21945898aff161e2c44439c78d0a7e0d3cb4380dd06ea5b6a1a7c0ef00e60d3c4cd4465813211921a7c375065e24fa1a4c5af10c22b445888873161e0d242ce88bd15fe2fc4636834f12ad22f6a659839157e31b44cd48738b5e1f52057c53f015d218643083ab003a1f7a434c2830d3d2196b8b899d01d2115454097b690c30eac4a487da90a312b43dd8513246504be0978022909f00944278215042639fa427cebb043239e2426c43d09ba1f7a425c03902664c7ca3148499c3e05145804845a39e1dfc901483b907a20ec8cd483d842a088c8ab45d98bb220f410e9809271645b241ed12922361dfc891483b843a448a2dfc8110b7d20d604382bd2c7d20ce2e3855a906304d4bd24309a3f642d4110917a8023004418442558022095222ac01108a90ac600882b08f6b00443da40ab802202aa417c0112b0920b6008885088cb0044232420180220802040c0110101199e00886668caf004432b482580224b3a3bbc0110eed205e0088a908d2700443494815802234ea401c01113191a5e00886968f8700444a347ab802250ba3cec011258d1e660088bb68f2700445c94787802227da3c0c01112891da60088b8c8eb300449d343df80220f7a37ec01129211bee00896f28d670044b7e40fd802203f2357c01129391a7e00893728d3b00449c3460f80224e422f1c0110f31) (q (ReplayFast.packedGroup 6 0x268e01282151d81266646689a2925324a44cc49cf837227524ccc75b133124a61dd80ef125226644278e77139e17fc98d949f263e174a4e7c3bb01de24a44cc884f1cee15bc2c08211135211f428449a98bfe27ec07749178dee1bac48b91810432425a4ccc3bb01de213c73b89290772256607787b3140204d410887433175255673a8d58928362ec500435586ae0d5498f49038132240a494c3bb0479246e2c093bd0eb5240e04a802291f71a8c47cc0c70a2d056e0ad846491d7627434f48e194523de2014c40b11c200a467148e79f523e3410e8f5e91af1bac4ff45bb92e6165c2dd48bf8b8e493a443c4a5064e49ac082487d87ee02c424e47d18cde4d12039c5af0fa201ca385c9210b050196294852509ea019228bcfc70e16089428b46a38d4621f410e822520f921f68a98219218d21d679a821d1e85145e28b8fc690d7456c905821921a5212e13292f2906f09643f5474992320d6410445cb8b961d2240dcfc1017e3cda104c91904124cdc103401b8036003428647938f263a923ddc0310072044a258c0ef11ce12c23d0c0fd27d2008a3c9c883091516ee2f081368aaf04dc01c88e28a7b055c51844fd8dd626621e0c4f70781118eadf823c88c303bc43e445d8e8628921d5c1571405080e1a7820281ff085c07f42fd833e155a100c32b05f905ee0ad8792820321fc43583c90b1a53ea019cbb30066007c095820118ae16bc08082bf0eca50349c196cd01ba0cdca808b0315b616445ec41018286080400f8b1502020fec62b837109fa5b34580403384021ec41d58c57283a5034387872109b21c6c393801f00660e8c2a783ab06821eb41418255074a021c041817a8067153c2cb87b10756169c22e8329074a0e8c07c94b3022e00cc0a586532c2e09fc5178fcb01221dc43d097a488bb5b34a5587b107560e8c2a78e710eb60e0c3ad85a70b5e1184903920d230647d477a845d103644240cf8463057e1d949b2940288c3050c18643838706474a1f6c56d2129080662b8201281a007c1f6814315dd0fb62a78a0b0f620eac2d3884b01ba4e0c19dc57b117e03e43d68115022e00c403d83171f9508064aa8c572d990406a068ae1003f315cc23940d01ba21d400f8bb30f9a0404100833b14ce0fb46ed8dc50f1a0dc4a9043ed867608040808bb30f9a21d400f940d18ae0fb450596b31b910fb6c2380dd0e9e297c29f864326d2235c4758ce728425bb469b838d19d10cee100810117661f3443a801f308e0374a068c571bb2371c6dd8ddd0b1a20da100c20102022ecc3e68875003e611c01c80dd18ae507496480e3094a136404f82830ffa0cec6ff8e2b1c8638644e78cba86770cec2308a1d1bca325c41b83ed0aaa2d8a230c7530a8a16341e488372906386a19dca0b1c5e382c65487650f7508060808bb30f9a21d400f984718ae0cec10080dd14be4da4475887f10d6299cb768a2b097e0f249b3846084030cec0808bb30f9a21d400f98470eb64b24a0e870f0e4e0a0c29e803901ba038c3fe8a0306e21d5451192112212460c1248cbc82032ecc3e68875308e00e42cb940d18ae169c2a386a709b21c6c3938283110e14343598657040202b40808903047a16ecb40410189de46dc08048878126021c47c823c86772ecc3e698470072503462b833b283a5b9c96480e309b2282c7168a330ffa38243c68b3686772ecc43a801f0a8a1f34c238039281a315ca0e96e72592038c387872714ce0a0c3ad83710ea20cec3fe8a03242244248c18249195521d62cb8c5701de1f4c6208928803f21d46d5859710ea007c5528d96803f315c43a8d810b2250346b98941308e037427f83c910fe21ac938801f1b1921d6c2380dd142e21d4b768c57110e00746c24887a81a315cc238039142e21d427b83e30e9e221c47d84bf079200746c884d90eb6486247dcd7712b235aa443c875281a129c00e8d7690eb165c43a8aa5003a366a43ad8470072503462b88871416275c6b6942d11ee23ec43388751236007c6c3491b92364bdc04f80fa923726a448d80930cae027c3fe92f718dd285e2cb8a17154a366250bca17003a36ba50bd40d1aea1d94c2380dd281a315c50b8d830b1a13fc1e48b50947335dc6ba8d732dda35b251ad12f1e6d24260128909042a087476449099d76085c77647378e6e2424b26406580ca008a28cc61f0a3128c6c378a02945b10142068f5b04323cf2514cf81043a3d5a42ac855145241e411291349453086410e90aa944b0d7c3d04a1f943e39e474382231cfd287e50f821f044a3b2250fceed04423aea50dcf2f004a3bb410d8e7e94333e547db87a51f61285e6c184bf1ae926b648c89ad3065036606c942c8aa75dc42a996ec9427284c8c942c9a1062fe41648a00942b3ce410f8f649423285450b8a111e6d285e11082231e7528567b78f43043e3e3a509c225212128461128f668463119c1184a058cca01f4b484a038106017401149ff805226624fecec51d8e160a4fdcf77041927de0ea896493eb202c4df49f195460e3c55b49eda1c609248b041a7834e3db2281c5030eb527a6868906505f6490a4f2d087205e0bec8b149e3a13640f417d91aa93a342a44e881b121152786073869f1f961f0a4eec5bf100d27662d6965e93a306dc85449cda19648dc17d906293871ff432b49c1a78a2b340a28d929003) (ReplayFast.packedGroup 6 0xce5d9941d003a25244a98c57066a1c6c26c96cd020e02f401982550eb61424aa98a0108ba3b8477a82e91d1509562a785970b4e04dcb6f940702261eec514403392920cd45d9941d0e36041c05e854f0b2e169c3dd8033026e5b7ca038a29022500ce284894918ae254cb66875b01ba0cd45d9941d0e36041c05e87bb29561c842a782d500ce18dc3e180330ed60954049840b10790b56284894918ae254cb66875b066a2ecca0e871b020e02f439082d523a6460c7c9920730120ecc06282fe85ab14244a48c5712a65b343ad83351766507438d8107017a1eec26c8721003e095419d82d507fa0e9c04980c52bd2403a16ac3ad07050956284894918ae254cb66875b066a2ecca0e871b020e02f42a785a7234a3b3c8949175043a0b54049916904aa2784190832a87fb50744a4850918ae254cb66875b066a2ecc38d8107017a1eec26c870f003e0cec1d3809305fe1a7cb168736874f25e4111873e85ff14244a48c5712a65b343ad83351766507438d8107017a1364387801f0dc6007404982550d3e57a4329962d1fe240547e883a7036a183412482ff12150cee2a78faf0f86088c049410782aa056411e40bd9292315c4a996cd2956507426c8bb30e361c843878335003e1b8c2a7801d0b4e16bc257823f0eb61424083833b01ba042c7d78f711f263ecc7cd8fab1cb2088c019860d0762024c1fe840913e64f540628f2704ee016c7a88763033e02f4485433b92a6153c00e85970b4e0cec09b410780ce252462b89532d9a52aca0e8bb30e420cd42a7875b0a12041c08a80dd0c6e00cc3b5840b0196467a3b5c0cb231900ce4a48c5712a65b3400e8a3900660dc46ee46378a12252462b89532d9a1d6c19a80cb230512be4a48c5712a65b34a0e84d9066a007c00e80bb074e0c5c3ad8509095e18dc3b5873700fd1dae0658fea8c6f02ec7c987371e4d14264a48c5712a65b3400f801d0b5e03ac5de803314564f0c15f8e2c820f165c07c80f7020e04dc09585e11c8200ec822445d8b2e169c11e8133012211742c144bb88f21fda257c54f0b2e169c0858031145e04da244cd23028a2ada184c1bf2c49087e1848a130446087c86340ed8f6e362c2658d6a8013166c00480ed055502ae055975300450c3eb8b899d08aa5eda155c30f026d00663b5801885533fec22d8ff4854b3ffc7fa84fb1f79095e055935c82bb00ec4bc4051895e12ec69c401980321c7415282590e4e1a8c13288f88033295c0ae871f0e0e1c6412c82a505560aa4028845708fa10f400c8257214a3e5485f921323ee480401384fc84af0dd41b784891b5618dc6ba405184ae014452b80f902ba1c7c38c8335054a0aa428492cd07d210f40d68c9110ea1fbc1b787ae8a1308347bb8311273d095e0288a5702ba1c7c38c8335054a0aac15486950bfe18049cf8311087a06b464884890ff221d2028ca5705560aa4028415d94ae0aac154815d00a301442e485ff11f5057628482a9054a0e5c52b82570e320cd4155838b24aa295462989d706d20dbc0ae8b4e94ab03a43ad450994ae095c15287b305961cf4284801b07164b02284c5ff08fe11f4284875684af042c12b8311208d095e52b82a500a2095c2e486950bfe0e4c52a4a5784b21fac1524a558036294a43acb7309862dba3d1c7a310ea089410c8f6094a70b4c8224029996e3edc9148029248523ee1a289d5198d20de77c8e8d044a3c4a12bc257066b50743938bb284af096441b8257054a0aa415587d906565fca12bc051054a1c74301833504ad20de15592b282a73ddc1a28bf880a3014441b872704b2099415282a902a623ea528c0c70d45293e7fc8fcd1f863ff40cc8618949b291c525c36506e6352425b8d589493183c3e54837854a01441548153106d014615582a9068a01424e2c36506e62712028c3350e321c7415282a902a6014412bc25723a91e2e1b7878a84af44e410c90b080a30a9415481530e3e1c7411f86e304b6095c337820d08fa47648ed8ff321fa478402890b0914f050c0a48a7090d742d439390be8fdf0aac1548b65096e13244538b6115be2d7219cc7ef10d50cd615582a906570ce419a833706562d2219cc33916d20cbc5a041a5a1a241d40d28f44948f5e3c264980a914f229c5b241b9834606e47994a458776248a521d203190a47c22ddc5bb01dd26a601d89a894830d0c0f0498d931a174a3c5c375300d0b2e165878a947f45e47b3917d190a43a233ac4630cd319d4334823c8e6f1cdc1b89442947b020c3dd8113147701540114a338eb637ba518c3312ee128be2bd8a299f96178209dd6b10275167e2cf93da82f308d44c88179046a073c2b4857b127e04da07fc5e50c2203fa512c4ef07d22422511cb9d0045280e5018c37140613bc50ec09b008527fe4ff8f12942f024c0114a039fc21494294851b140601e43d481d7087d280e01d81550a4a146c0b29861012601bc34f49ff84463b4a4fdce8d1d1e160a4ebd0b121b61dfc86849d58f66035c50049a986f603ba2e9c9a9076e174a498cf4104323d7a2e9c9a90772220c2e9803901de238c75245a1946a087c2d0468d9d1a087c76945d381de26a4441801b0ba624c48228311059d16862d08f3685bb0b74228868d13aa1e446578e0f1be62bcc5d78dcc93ab051493982ad200526a644180ef0ba626a44a0c9410f65))) (q (ReplayFast.packedGroup 6 0x32e427a8a2307cd161616d81b90e4e006435185850d23033406387a3310e145a2c2c2db03721c4439386a3016a167404a81f1003216a4225941f3066147c2988125143604dc06687a306560a0c4f040b5837202d4bc589790a2e0b6c3938a50816b06e416d8727003200c405a8947056319e435140b583e206e401c87b3208a00c4005897305b61c9c00c86530fb216ac1ca80b50b0a3a9c15845858d461e8c061851683730b6c32981f1047a3a2450f87d903720ac6095808709620d4c1c98901026a41120dcc23d010e07c416d86530fb212c450f8e89020e1a441588831208a18dc0dc42db8d661af411e810705b60e4c1cc89850bae4e7c169801508ca006a16dc6b30d7a08f40438a1f1d1207c413882730e5e0b6c095835b06a63d7482280390a190b6e04389210d224e7c41887b305b603ec2c246bd80321ace3f5894706a64e7a342c3532089194e01981f183e2021c3298e89143e1a14471859d057a1acc099837905591ace0f8868511c6194c2ce8a1f1d12021c82286b3130a0ab42eb92a28d6707c434288bb11c51a160f88087001a00e43d985852089194e32981f08cf303343d14653803205d42eb83b7128118de00a800d0d5e006a310c56f0af604ac10445bba1b20894922458586220d4c0dcc2d30bae082a0d0c1b903410cee4e8833a8a9f0064a9c41a18342153c8e38f388a9f06c44d2452d88164562276c6212f8913a601880831475136602b8e98899f094499a8485177e1af2243c487248248f437491a0890f61b48d386e50de646a201fc03f0c7d11468bd8de72301102623a803d11c50ffe04986b305550ee62ff87d0875301445d9438780a226321bfd1eb05f2413a1bdc8411e7d0d76692836b1b4d0b764d9836d13cd0b5602887d8855b1a4438542a586b21c2a0f0ce89143e0af2028c3b900a1056e036815a823700d4486405180a2046c0f0803501de20cc1bd41e180a20eec26c855b0cf219dc0778a1f1d120d7441882ca82370ee402884d90776046c043855b0cee19e40778a1f1d12041c0899489026a04cc28e89e0823703bc02888bf0ab5027672b82231ca5014608d83bb077201441c0838509b208f4077809d02ca01ac0f5409d847a00ec083809d0b8a493a0bdc72109d1046e028812509b20eec11e810701de1044081c15d011301542324073a24208748bd40518776136411e80ef12be0eec26c807307720144bd780ef01125c5c11e87d52f5a0b541c384ed0f062f1414b880080a30eec1dc807309b208f4077805106f205ec4af808903c20ab2044c6370a9d01461dd83b900e6136402880890b3a0dfc11e810701de2c74232989d07fe4b6416a926701761144081806d127e0a94424410381de2ccc0818164811301443e783b90776136411e803b01de1434042808901f20b74089811b06f604d426742dd80a203e41dd84d901de08f401d850d0f9e0ee4484806705ba04d41bd894d0b925f34c5d852c85bb0eec26c823d0772014403983a9020e0c3c02180f901de00ec286808902ba0dfc3e781170a3e1544bf484e305b90ea61dd84d901de0ee40f042d581de078611e803b121a01ac2ec405187761364077823d0076078428687cf077201cc4848107061e01443fd813506f601acbe685d924a61024156c78307822122028c0ef0776136411e83b902ca0784083830f008600ec286808502ba1f3c1d48073026e044c2c288c9037e01e413f86a90e1e1b4416a8747090e5a6c2dd82ad158a25543b28a072a3a1a140288d2c855b5a6c329883912fa0514156465386da1e44ab088e511de4dec44e944d0b62198c3428d1e8b7735a45ca94ef15e60db49aa936328d5121e42485bb028a35a471c8d0b172a37347079781090d16ee5608aed162a2d7c57c42d58bb2212415280c5018e5b4c619821d224107863e783bb07720ea426c823d0076041c077846503c203bc036817d120901ce26c83bb047a03bc16a8073068624fa05ec2151ec101ce26c83bb047a00ec16a85bb01de1fec1dd80ef0fa601cc14b80bd0a9d16ee077837b0b9262ea16ac5970776136411e813705aa26a42e492a285ab13641dd823d007603bc520823d0076041c2dd80ef0ca61d6c16a473f8e6e20ec111821d0de2448239bc7370dea329239bd1f90de645ea331c0d122fd17768bf92030dda482a2ecc5d90c6e217c2ee88448ca71a9c23a89608a9f60242a791a48c6f6024111821522b9153e10e91288a1303bc40e88cd11fe0d0c4cf44d9a9ce220c49444d38b3a32fa1e1c05d25e50a961e184d3042a0a92269cfeb1fca13ec7dd43c39fae3f7427d8fb886bf4bfc1af931e86bb0f0ca73892881ab16042ba857b0ade0d7406a445d88ba5f02258c79b124112be17c82fb2171117626982250442460a1e1c3bb047a0d4c1dd823d01de12c44c285d706fe0b3216ac2d5078510267588ed1042e3c421fec03511990ece33182fc875b149427989aa874f23d46be41b9834206bc0dc43838292388219dcf7f2bc63ce219ac80503cd0b5616a821717410cae0ed8254864304ac2ce882485ff1c8c0ee8b78848327b412282412229018e29b8063072655aa16ac2d520650ba63918fee85b70c44afe42d980321f7a16ac2d505e60b648b442d5a0760b6c81842b587264bfa12ac2b500322de208fc9dd123902f605e82ed05b6459a05ec11f22d9) (q (ReplayFast.packedGroup 6 0x14e016813122fe04f4354811b228209140d491050c26052c0ec81d5240617748e78053131647c42f481030b7e209c4558e49066e18ea081c02d02aa040c0cd405382621aa4016814b03b2177490181a9220a066c8bf811b22820914332813d07f610a4029414b835244140cd8055026245fc08d9141048a19940168035027a1aa40a58f4d07f610a490185dd00a747c42f4805305fa115c0ae41a9805a05540cd84e9006a3bb477881bf2e46154407982771249066e098811b228200b401a917f027a3fec03e819b220a06fcb9181c107f610a490191f10bd2580445592d5129a1fb20cdcffb22fe4504332813d005a1aa40b78613306209fc96888190ce6232444881d52406473c2f3895f2419046e016822f005a00d4098917f1192480c0cd81d5037e473c88281a91ff6046c90685e71156204473091b906a6251208dc11b005906a60168e9f103222442f3890d2419066e4b2802c826300b4098822903363e3c0e887ba83371edc01681310336096c3e9419b8a8a08a2098d141005a04c4016803b032a3e3c0e981bb220a093c05f8ffb010608d4286840108ae290a0cac02d03a204c209ec13d032204c4016413d832200b48bf813d1f1e06dc1849203045e259a09ec02d03221f840ca91cf02220644084917f027a1aa47768ef12282066c901819f220a015c49289bd1ac1066e0ca91cf0216415c0888191005a00ec084975d241a04f47fd8eed1de217f44458871266a2e0c5cd881f23e20fec2f94195805a00ec8bf81911dda3bc40da81b30336480c7c791052c4e5c8c2a880f908460c9429b413d805a0644098917f032a04f49014195836a067c8e79353220904f68b8802c82631edc12a8234805b42e40ca802d026204f47c7805503223bb47788f4d240606640d78227220904f60d881a9032e10da098c1c3047a00b40ca8eed1de204c409e8251220a0cac04b83aa8657201424a83c3260e022c09a93f084a304f4098819504a23e3c19597e684a3070c8bf802d21723f2499182508657070c098813d032a041c8bf832b075e0924309823d005a42e47768ef109d2621c2418495011611dc627813523e24fc40af83530622201cc2f89c9111e197c3d886c0865745fc12480ef032a08f401684a51dda3bc40658f8f2fce621c24a808b08ee313c63885970b3604d48f88c7718fa31d482b84fb09f24fecac6413d838608f41388194826306540e1823d04e206540168083047a45fc7768ef1123e134441a92f302623d7445880cb1f1d022e045813d06b233ba0e1c4af06563e3c01681952172198c07782510456201c8a085bf220a0f0c3be81c3241e2e3c684477da51a483a331c7b70a8b248c90744af84ca0652200c475007a25e2195c19505d21edc01681952172042c0ed832b20ae00ac20086e30576098412d9105228216fcbe888072832480a200d0b9032a042c82b802b0f6e0cac016840107f610d490185eb0c1a398a200c1db2d9500b60ca90b90d5247ec43b8f8f00aa100401684d90f6e042c0ed84af0656415c9019257005617ac3069419101e224431e83fb080a01ec01b91f089b3198c8fd402da17213648bf823d0356064c901802d220913660c890b9021612bc9018199220a055c1308e7306261e1a257c10b20ae3bb47788871241e1c8c9a484af241910de8bf920326664412200c19510ee3e3c174d1cf21724f2c177828320ae035c2744251a1d6057c9018e2723e1089e21091ce832b0654163917e832b3fec85c8eed1de21f4c7c78031044e08ac8a09335103e202c3f3819523f6094420082e9220a3d3cb958421240610a48e785eb23e206bc017924a880306440e287ae85d357ec168c1992fa2480a128c727241d06561138ffb0456450499a88211086094433287d31f1e12144d39203032a1b8c00c86bb09b2184c88241958fa63e3c113822b22823fec99a88211086269c90181df103e1f9c3db803121723bb477882bb241e065430f96272e56108c21b818b2692502a0cacffb1dda3bc488295fb032a473c084811105d24d049fc42278d521f4c7c787b705023fec85c8eeb1dde095419582d1032207140ef91cf23f6495c8829203262a013c12985eb0cbe19946608cfb2282089c2a2877d080205d44c288230fca0064181838b13350b463e98f8f1ff642e40a688bd04aa0cac9018191038a473c2f5860d220a57ec40992ef0faa22c400d9141189e199450291f1068e0efc446873505a24f2a3ead1cf21723bb4778846b28160bbc9e5905701ae1cf4168835710611f4e0338ffb017e3e3a3ddc2550f6f0eec90747afabf6441232dc3fb0cb51e0e1c9820a861306dc0d49203111642e20b4c035061206fc2e281688ed71c1c38e87ca8e9309ac3a443bd80a20ef23b1ce77109e0842293c4f3109e056433780f0856b1fec15a8e77109e1dac29387628ed719ac33688308ec71fec15a884f1cee17fc106846f10621cec14180f08a4f174498d42b5ac9219bc2ff83b9041a11bc23f8527056a315c16a4527a686261409981590ff659143ac43ad8a4e0eb2385ce8d04323be235ed0cb240208648aa46b38fb63a92329c8891fc5161643687ea85b71a7c0858f2480a71844029863c83e301443ef41b983e2194c16d81b9003209543918727016a025404c859d0b0a05640ba8947123213442e3812b197e14743ec85ab054a) (ReplayFast.packedGroup 6 0x54c05d92f3090601140ca918101963e420cac6610c26046c35b8f67125a230a0a9c395010608f409f820f0736001c03180ef02a5061e30986b682f7020c09f823d000e05ec0a5d8872fbe5b2c62e814a82f705ec739839b030d05ee87480cb1e95032636680c90ce905ce3d886e3217e423479d804b023642ec38781728237198408d413f8122001c09f879701de0e6448d88fa82bf198430986892e861ae2048c6cf0732006411e813f014603bc0438107000e16ac04d809702be1cb40ca830f03360244418817b004604b475b8eb514a505ee1cc830f024e5b8494b817a83371b3c12b812701c604dc2b582712add0656279855d11f5057e09f8019012e08f404381070d9e08fc3d886e3005a057c27a8ef91d763bcc01187210cc209c413580451d42293c44f8e9682bf04fc00c809b073208f40778107000e16ac187875b02be135c048883102f70d143d9415f8732007409f80ef000e006404b809b047a028c043810709c6057c2a7827104d6056c16d932f1401056e0ad829882bf3ad447d415b87ee197209fc019047a021c00381b90726082c2e385d7027e10243ae413f8b9e006408386cf0e5a594c22a9550800f001c00c823d04e2001c00c823d0d9e08fc3d8802d04d604fc1e79180827f06443718661027e3f8c7e18fcd0442184c30c80018d7200044fa88c2827f0644371804f026303148744061a4264004885804f809e227a003c061026208f403180070cea026c048879b0b561f1c1a98ef91062411a064c3950175001e0308131047a03240ca872d027e00740318087020e06443d886e3005a025c04d84e307f6056c0af842902f6001c23485f10cc218340bf88ab115a223c40486b92bbe092a0bdd08d22fa105c7b3415f87f600b40bd908d22f245f40af955702fd05ee062817b1f850656c43833482f73fe47fa8fff191e1d545ea415b832248148c090bb02b6621c03884291ffa008c8f989d502be07244039107102240320add18103ce3e4429e80c11ff9032609f801d0262018c11e810700c206442d5802d0ca21bec0ad809b012236f40648ef323fa42ec90891f31062116c42b8bb8819319440988063013636f4030823d0122041c37d8087032216ac371802d02f606548bc8ee323da20c40649045055202ecc37839b11b50656328809b1b7a065422d91ff1dca20c417d9052832b42d422d90b282f719840bd90bd1cfe42d485985ed10625a1480f885b117105ee2f886891172202c4df815f20a23b8c418415b82f6389c2719185217e484c8fb8457048d052e1ca820e827f0184098823d00c6026c04880870b563ddc107879b025610ca031c23d010e16ac0dc891900c607ea098c2af037204fc15781b9056601840c8801d0b561ec4371802d0fd6286c3888d090e460ce435185cb0cc21794306813108ae052c3d1840d11ae05fc455888f0d6e121428b80bb0fd204942ce86a102ee44ec3e0892a829700b43308191038a621c28b93150d4104c6306802d0cc2064449e8517090a4c5435b88c3115e05fc1fd840d080a5edc3d181c521fd018600e86cd0262604403082b3055e06e448a801b027e1fac28b8d0926ba00c435180c30f4504fe2d5808702ea2464031c4d10c420d2a030c01d026204fc11e810730221a6c36680610a621dcc3b787c530e203c43268b7c80c3021c0a586cd0b5660b403184a12fd21c842b5857703ce07b40ad80610a6e043ca99415b8d3e54ca031c6cd010e052cc168353071e0e542d5851f0a6614941fa83f700c6079c3268721135a127c3da856b0e8a0ffc3ad414b8d9a083c984867730e2127c29883f70f961c840f381ed062a193a09fc23d010e604436685ab006222c4077813f041e4c2433b98710a3e149441887ad177504fe11e810702560d4c09f806d004504fe00a813d8d3e5b82098c08302620abc083823d027a04fc1ca97de827f052c157813f03cd052e1ca8186827f080c04186cd0b56191c32687690c1e03c4390839509e64bcc7258353027e0fdc2b587450a6e140ca99413d82620abc11e80ef01061b341629309027a5f9c1e18e4b03ce1c841cf413d82620abc11e985f26120b141cd85d7055e041c2d58097024a20bc65c84f52aa220c416690448263020c366848303221ec4371802d0262247c19c823d0fd6198439387230d46172c30686b7118622bc0bf840d0f4600c402a828308ca1432098c0830d9a1e6c1ca97010a1a04ac2d1411b84921862029c0510fad00b6029917f058e046c029917f005a482c24c80cb04fa621c7c7411b89b2014e3db80528207049c0114053805a482c02981031ff6031c8fd871304ce0ae2081c053005a482c081848c80a700b4905805302071c44907405380a64414016920b02063e3c08d91fb018e3fec11a82690576076c174411b846a42e4016920b029e4504389811b1ff604c409e898b23e20b44476413d886a10a4901890f23e104c685c819103b6233c8e7880728160bbc0af905723e210a41a6411b80aa09a424c955e820700b49058eed1de2033405f91fb1ff61c4c04d953f21e616cca074053805a482c4c78f8f00a6312c3e94053805a482c4c788771f1d00b601691fb00a606540668f8e80a745fc1f2802d805a3e3c09880cb22fd00b6098917f058e1aa4016805301de0554274808302ba040cbf195e9070a61ba081c15b2d95))))) (q (q (q (ReplayFast.packedGroup 6 0x4d416541b780520ea408c83bd04b205d42e7835b02560564077820f0aad046e1c381190ba600a4a7384790256046c1b085790ae60f744ac411b8ba611fc08c9533077a0a0c07798bb06ae17444b6811b05664d2a0c7c18f036e076485f41b7836e5eca0c7d185036e469a0bdc02f09f9057e08c879f005203bc1ad8357031e3a9448383b705c9046e08c859d025600a4077805103ca0ddc1bc811b2a6605ec110857102be00a407794e70ab63ddc0dc417b805203bc27784f302f6156caa88940844316740958901263e0d84a7681b882370adc08d964512023a920f2c0950b3a046407782270b9e0884159837903ca07ec0b785188443173c07781bd0fd6088415381fa844f04642ce812b01de083c11082a702ea1fac237815e844303bc0f2811b2c8a1d24752420f8b3a046409580ef089a175c2e3815f0cde592c41b882482bf05ec0af8582841b1facb2588370417021c15e42039f8a089480341c5838a00b2014c02909bd066e4ff8ef8820b3b5477e82231e2900a60cd83a901de080c01483f90ab500a602881d303a20acc0e780ef25ca041422b8003037605542328509186e0114bf982ed0051041608c80ef0ba6532c021966d09d60414a1e420383a2073c08941c5a4121b9490941c3810e22fc0fd411981de04640e081c3038a014485f8ea5230a4bfc0ecc2210059071607781c3033605920e1c3bb023203bc00181c186ea0da46ac411980a204620b8c9470fd5046608c80ef06ea000a08cc1c312aa070c02880ef0702046496480f5199208fc4ad81c116b239cc0b8832d21be0edc3c941c183862aa46a885870a760e0466483891ace1db407a811900a20d0c3d49669038231ac6af41c380a203bc1b480028383133493e40bd838202f47b741c1843a088c7aa41b7844618c20d9c2b51401066e0288634832b47e48a882192189064e2278b46830f03cc011417b8e1600920b9c0950132270a0b7c4790479057e2ba8eb313f5054e1418464827f0c5418e82ca8263099407d40c99d4a4bfc03188e3007203242ff8684803f007c29040c99d4a018c337820c80c70a846758ea525fe11bcb22847f00c61a54347815908f20322031c2a11d4a591408d806301ab03541af40c9aae6032208dc68d1df10326095875880c720749cf82b5208d01860278061080e3d8c10a8f7280c3463c10a914e809f466410a9154803b1e5c3624007955e617a000c01d005a1ec400380c90002000c3e7807f0dc65ab43888d0904aa064c12a8173009e3e447908f8b099e06fa027c255036243ac4078891009e3ff47fb840d02fd013e02780c323f9013e12a90eb100e223c330860d0d72029435b40018002032409f8007003a1ec4371804f00c21c443e78d09030e018c7e691072202133c11590e080c716acb0996150eea17142e8862700ae0c8c18a831d05962804b0b92fd0ead01862d58ef92216584cb0a87750c4e0c8c18a831d0a6e0434165404f827e00040648007009e04c47e6404fac264d341c784628003032409f87b10dc600b40a9806100c6057c0bd8001009e03148c040019ffa3f8c330861302360924000415f827e018c07780c9000e1b3433a83950b4a510c0a18a61014a29b2030c16f019204fc3d886e3005a057c0ca900100c248242c28611029e182c8a3419582be032409f8007003a1ec4371802d0e221f3c684818702e618440bd81951ffa08ac3059142832b013c7fb822b1faa093c59c84c9089105ee7e1804f2175054e0a9815f02f61c4400e815f02f6032409f80070f621b8c0c380ef1a1205cc0cc819390d63f0c85d84cf038105ce7fc920523f2133c115913e82bf032409f80070f621b8c39187250e1a484c8009201030e133c0d441538296054c384814b02a61c8409f806302de03243d886e3005a05cc8468ee9230245ec2f8815f08ae116cade917882e7064c2228fc282a74eb48c2414bab5645f40c990b6819304fc00380c902e605bc0a9823d0106052c20a4153827e03240b98007030e03bc0ca815302de42fc97d81990216482482e82fb242a4b4c823419582de1b6c3918859217d05ee2be90be82e7032409f800702e608f4041814b082a62540b54173819204fc0038187033603bc0a9d28d0e4605ec0ca86da819304fc003802d0192054c0c380ef02e6066c946872302f6065483891072202440c7a5840d082d066e88581959ce601741cd884a830f09543e787eb06fa251a0b9c153019200743d886e3005a05cc0ca84a50e4e1c9443592131f2a4824330891d049a201c4078457111e22440c38243136906560b9815301921ec4371802d03661c8c0ca819b0cc2011430c824f036e0706115907a836f198430c824f036e06fe1158f58836f198430c824f123a0934403888f030e12b4115913c8367484c7ca93a5035308ac8a3419b82e6054c064813f0f621b8c016955f0456120c0ca8187118623043f392ef11ba44f483d913f110a3d620cad0bb23fa48144428f90830f19840c34173827e001c364816f02a6032409f800702e61c8c0bdc5ab310e5f9cb65855111a20fbc21c80f50aee1f1440641739df21ca4c43822b2fce5b2c41f855118ba192c07a89330c1e50120a9c0c9027e001c01686cd0e221c34389827b217e16149049201221622144c140c9827e032409f823d02f6020c03180070f621b8c016814b02e6) (q (ReplayFast.packedGroup 6 0x414c015c50d0056506231ac71d0e3618c631880d1018a3fda318d17b018e3f8a0d5c71b0e2a18c40d580d123f118c6622871b01a242d2310d1c9239610148e6460ba2f645f42029178825304a401d812b11bd17ce37486e522f917b67c891f3081648122f4cf4b21fe102c8814559a2f215648c5412f887a23c409d40fb81f604ba096c137025a244c2f0407180e204ea2f3c3ef0275177e2cd80e90a9652c415545dd873e000a2e9c011054116ce2a6813a8b4b2dd409d40358542014a014c0352ebe39ba00ec0290039168e01486b2867b00a419e435d80520d7216cc02905b10bfe01482fe8b4300a43c5458580522cd22bec0290c8103b601480ec891300a42444577805227c22bac0291a1115be01488608acb00a4426455d805227022adc0292ced155e01489748a9f00a4339454580524fba25ac029096914f60148c728a4300a4913451f8052265228cc0291a5d1236014848c81d700a407545098052605a281c0291fb513f6014960c89f300a4b1b44eb8052279a26fc02913bd136601489d289a300a45b244cf805227ba257c02913d512b60148910893f00a449a44958052276a12ac02904a90aee01482ba857300a415c44858052336a236c0291b0911a60148ac888ab00a46c0444f8052333a224c0291afd11160148d7c886f00a46c344338052362a211c0291b21107e0148aca882f00a4668441380523622208c0291b350ffe0148d2087f300a466943f58052364a1f2c0291b2d0f7e0148d8e87bb00a46d343cf805236821dec0291b310eee0148daa876f00a46c143af80522daa1d4c02916d90e9e0148b4e874b00a468e43a38052348a1d0c02913650e7e01487dc871300a46d7438780520e821c2c02918f90e060148c5a86ff00a4638437d805231d21bcc02918ed0dde0148c4c86d300a463d436180522b4a1afc029159d0d5e0148ad086a700a4551434d80522b321a5c029152d0d160148ad4868700a456b433580520e8a196c0291b590cae0148da4863300a46cf43098052365217ec02918fd0bb60148da885bb00a46d14213805234a2104c0291a49081e0148cd4812328d42d08f3b04263d62042d74d246d004623e808f186e08f4103808508ea00f404881b9024e04ac099824b1362173c396801131260f7cb29408f8032023c10380290b0215fc2bd856f13b204ac1d2409188fa00a40aa8159011e315c3ec87ea811f081c047847d02aa000409582dc811f023c103858101221804347860f0ed5024604882090d9a00a41038475011e00642c0857f0af615bc62b89d9017604ac61b86a30002145c525944284130244103808508ea023c00c85810afe15ec2b789d9306630dc34886a28123023c00c82070aea1882047c2070412024434c847d047a11d404786c30e5a5b8c1e895510371082623e81068123081c2c0857f0aea15ec2b782ed0d1e1b0c33d8a0d05fa082461b803d08ea087c014858118ae0244526812713750bf6095820685db081c047847d05d330dc11e408f8b0215d42bd856f12ba023c3c142dd8052271416e4207986e11f40dc847b040e141409b420788fa06e410386050e761d7a103c02908fa11b423a803d08f61474103852509ea13bc1748a1f1436056404381b904aa008ca5480712ad90ba62778a0325b1081e23e846d08f62ca42c18029186e3a2400c85ad0176081c1b794431cda089472f4207986e3a240dc80191d023ab404381fb040e532caa842e58b360ffa114c06b047908860148255045106ce21e813a806704942088033006201540a98978806700a45548125082225140b28255047a0fa40418033293205bc04c80e30f1606cc1418781027506ce11e8221036500ce0148aa904aa08f41f48125082203d4019897901ce244ca5194ad027615b419e83192faa06ca03cc07902750b6e947813a858f112ca5a813a84a300a462b8250853319fc016413b82760acc14c42c587ea1b4a09dc029056604ec1628145158d0b1601482c5155235b2162c029056604ec1628d771ae6272c1638c15148e0b460708464858f00a4159813b0b0e1d942a195550b62346c44c838d1126220466642c580520acc09d83951a3635cc1cd8ccd18da35d215ac36d00590ace014803285534b2407094a301521a7a14cc149027700a46e6813b1a6235bc6e782a915ba0e345548ce1072a0a62154c029055104ee014813b15ba0aa60a18d6e827700a46b78dcf0276338418f8dcc827704ec1cd8dd0827737340148d6f0276050c56e413b805235bc5548dc12d3604ea153c097142d0a666e08a311ba109ee01487df000509462ca922684431c5438b822082d345f48b6841f034606bc8748169211909360a590e9035641c20d9c5b92b6a10342d088f0827f04fc18e83150365092e4c2823c848f417417d921484870c4c9cf41d983b206da0c6c31326160632113d11108164432110d1f71f2a101c900420f86fe0bb45d641e58bc226da0ecc2f705ea41aa0dbd0db217e0be4811415f86a627e4209823c823704ac2ef411980520e9c261856481df00a41a240c980525882031c0292c3d0146064818e8053014401480ef00c6063c1db811a80c7539c0db8387036e174c2ce80ef023204ac031896d2a66057cbd54063836e174c08d8029076e018a0dbc02902360edc11e411b805203bc08d87eb00520ea408c8353036e) (ReplayFast.packedGroup 6 0x62c11e840902ee04ec09180871d12287c0cf813500fe09c408e419fa11a40d417182fb22ce4b4c22e4177942243a40258415005a42342f8818b047a10248bc808707f605dc286803929aa40d466b819f0d06402c8be81a3a11a0bec22e82e30bf24a7c8b3419f804e338c1e541778316137426d827a82d315c44cc41639ece085c7ac40ff825e03fc0658e531caa058c23b847908d600b450882171eb20d64094c08702520ab20b1c7f702b700b450882172aa63d6207fc293025e032c7298e551f2a010c38d802d1422085c01d8f5911c6021c15e826d00fd037e26e813a819f46147ca80510182057480040b9847e291415c80cf12e61c7c38987f92216484c3f5813b04a6021c26b80b92001033e26e87f9027502d62f991810de64812021c0430e4e056c15980430e4e01fc04180b5019e11dc23580ff0196394c72a8f59045e04a42c184b105a9033e05a80430e4e1c6c016870f0dc6554c06783fb0196037a05ac0430e4e1c6c016870f0dc63d9c874918102c6554c88e824f0169058e39384750c75048e7b3824d22f903fe021847509ba04ec2f4870f0bda092422b871b005a1c9c37181ef016a05a206fcf671e963e347ac85e5042e0eca067c13b25b6138c2f485ed0906198418280cf1ece3d6412493811086085c92c40cf81be0f34127911c816b198402586190f620b52021c0b5025e048c01e808302c6220c0aa86090e5a033c96d80432aee1524220930f0a660fcc09380e530de036c3ce873d2059033e0978883005a1b8c22b8011045e05a4067917d21d245ec238911c819f033c88091f901fe44f20b4cf671e963e3407f8f5882c702d40adc1e7005102d6388871d016a0954016815b07f6067c05a802d019a0954371910123fa47e42f2817f1a2a22b489e880904422474435415b816a095404d812f0ffe00f409740b5825e0abc04780b5007a4b6c3b09423037102d609782af011e056c02183e92f1202d20adc549088214ac5ce931d025e0f641eb84ef055e023c48a978b0a1a28842f092530bc626e4a06812f055e056c16a87ea82b730dc157400180321b8c194815b000204bc0b187110e3a00b40d18255011e07a402192db2ed215241fd8b9d035224f40b4817701863ff20d4cf8b220247f48fc817f0bca22ac68a8811227a57ec87b8ff6834700040b182af0051067e7a58f8d1f2205fc45585bf037d058e0b18f9480030acc0ad832900321b8c25287270e3e1c4c9048f95221600b490986110bca000415781e9033e05fc68a88ab228e2044b0383010d7e46fa0cfc3fb0ff2023c96d4001805a17943088f951dee1b8c12a819f081e100c11a886b00021c04614937d06620c0c268859f0751067e12a85e51f2a1b8c68a81a882ef030c7e68ff90bca05dc01e978b1fa905a67a58f911f1617d4790415b8e463e54391872502c5052e3ad80eb23d504b616a96d081f7148c07e988a805700ac37a86e7230100ae015917a80af030c7ea40338c1e0b52015c6e923f900a62b7802b056600a404d809904aa00440838465002a00cc31d807f0a9e0a4c3fe81ae806700a4015809b04aa041c23282b30ade015402b92c90c6206bc3908617029500a6159856f005603ec083830f006601fc9648631006206bc2ae87210e1e3a8c0da815b0aa201bc2f081690052067c085812d0ace15a4210814b2aa609fa0cfc117026a038c2f5897b054d05a607980f902120a9c1498168805300c4083806f0bc2154401485eb0296159c2b48924805300a40d186352eba042c303819f2da5056e390807f05665c8c27181a302b6042c31a4033805603ec083830f056615bc01981af09da06acbf380bb0786062c20a872109ae010c09d80690bd23d9c0cf8f8c89db03cc07b84e9054e062c0ae872102d506ae01580fb020e06ac276901d147913b604182b301c61a7c47584e90ac6062a0d5c2b3005603ec083830f006615740d7856f04ee09c411e803b00865d740d596d30c0e03440cf84ed0e42414c8f684fb23fd13b631e905483570c3c02180830566042c34f810f031645c402f843f0ac500ce041802b01f6041c2b7812503560e5c1c880ad04e200cc153823d116e04f20d5c0f5010600ac07d8107056615bc0d5818b0e4219047298f6709da153c271809701c21a7c0f28113062203ba320c56f01f600ac08381ab03161c8418780cb1d7645f4276813b29560932276c0f50b5a1544a6c92770dbe0aa618b80ee835703d42d6808300625b2c02a988709e21b242a8869f03ca0fbc154882d26be0c442b587c509da52d2063cf8b018e3c8207dc2b30ade00ac12a823500020b52009c013010603ea0c5c18b035518f68f784fb240d18ee7b39179019a45ec26e87210276102c8be41b5a2fa03147fc41a3836a068c8744635a39a45b40cf90f48bd704dc34f80870126095411e457da51e1a9c9cb424d881645e20a5c14b049a440a0d7c8a70af900ae015856e835745ec0668f66831703440658f8a805718d4041871d0e2a1c0c62281ab01a203348468ebb1d7a45f47b380552d96154401581af049a45b40848d61124a0e5ca45818a80575b2c1fd8055006245f42f591810c1a020c371863d115a2024141869f08ca00ac81a41ab8c6a020c38e871b0e2a1c0c62290b522f647f48fc81ab019617ac7c5803100aa5b2c1fd9601115a2024141869f08ca))) (q (ReplayFast.packedGroup 6 0xe42ed85cf0bae08f434986970b8e02c409981350246036c27a80150b5a4c0a06dc2b30bb6173c2eb823d00721a4c04b80930d2e19b433480ab01b5048e2eb805f003602c4ad885db0b9e08f401c86930d2e19ac336866908c220c41598deb110e1a2c76040b18072176c2e785d7047a1a4c34b866d0cd202c42cb81231bd6221c6df81298ef6032c7f341238b9e176c2eb823d00721a5c05885c70d26017c00d8123295a15bcb2a83348247173c2ed85d7047a00e434b85970d2602cc06dc32709ce036a00ac01509ea57cc2d49302816300e404985db0b9e175c11e86930d2e19b43348137024e0acc0f880b0814f00c4b1685e0807308f433585c70b9e149c3368e771062017c00d86690bae176c05382d3007213a413f962503920b2a01cc05f0cd200e2053c23d0cd619b42e385cf0a4e39dc41885db0c6d017e095839300be02442cb833c80bf04ac02f8393047a0e442e385cf0bb6046c1a3865f0bae08fc34b8097014e166c2cb813514420e7c0af855d13ca06dc4f181f320c20344065881f139a35e4405831b2b9627a2058c097054e02acb1684e7064e3e9c273832701964662053c5cf0bb6175c2e3811b00364934a994091847a19ac33685cf0b8e149c73b858280bf08f4335859d01361d8c09b401b87160e64058801b00be167404d85210b45017e11e801b0cd2176c3fb8093012e017c13f8181063a0a9c2f0813c80bf176c00d823d0fee029c04b80930cd619b433485d700be58b427884e92c0a17844188cb903ca5d5c18882c880bf006c11e87f7012e02c42ed866b0cda19a41cb8091054e095c02f80db1b620c9c2a6857c81b7062c11e866b0cda36fc0658ec31d82424441882f5206d024600a84f52be616a424d883127a5006e058823d0cd2175c2ed85cf069e2054094801b0b7100e62d080388037006c06684e9012102c611e80b1069e1c6c75240b1847a11e42ed83990cd619b433484bb2b46024c04b80a7027e20c406d827f016217840f285830622048c2cb8c0106365e7a058c0b109ce1394029940e8247568c2ed84bb014e19ac3368831012e0a9c0f283112039036e2ed823d0976029c04b95a308f219b433480db024504fe2ed823d0976025c04984790cda19a427a80ab0566139a094c23d027e09fa06dc5d70bb619ac33681810756178427a8cb910625d5c06d83130591048e1598dea81ff0cec4e790a9034e3d02067c23d010e092c0fd839305aa063a063c85d043a25dc90b40b99f52101c90e40b5881a10147cc821d1eb5027621e813b10c610342028f2281030064b244057816a00b2025c2271ea5000e8c3840b2321000600082b304f50006001804b00020952025c09d0006012c02b8263010204bc38982b88103098c38681c7056d015e02b80030096053c38680ff0f46123406740578006012c04e812f0e2612ec04e812f000602e4025814f005a1e8c2e586a11a0242cc10d913a8097000c01c804b0032031c0dc8f7702e9012e01c800304b20ae201cc04b018e020404e803902ba395472980c7000609543fb81dd08fe3de44a5866b04220bbc79640398096031c040809d0006015c097803904aa0ae40ee81c7047e1fdc22b82ef025100e6025809d00ae04bc2fb80c7024603347738ee51fee414c04180390a1a11fc099896a8247027c0914057809611e406387f68097020404e8003005a1e8c19c821b2276451c02b8a45019e08fc12a8191077e00b410d85f10cc2053413086a10096340430995f70b96204c17f888d10aa1cd417893192289015e016821b000602743d19147227604bc89e872308b6015c99982b90d4208fc0fa40819e7642ec04080cf0102058c00185570e461faa0b1c09d2166020401685ef20f63cec001812f0b96129420586e51a2a41c4435825f0571020604e8f3b018e02040aec4bb025d020606680812169056e1a397ca8253472c8e491d103ea43d207fc5f712fd031e04e80030e3e1c640974001832206ec0e781d30086000204ec00301fe023c15c8475013a096c0638123819a02fc7fb409d986e03fc23a809d056103fe61b80fe800300048ea40ff807a25e4471809d0f46033e05f8516818700b492b814f0d461bc42e540c18af215cc2c0896a813b000c23e809d0fee1c7c38c89c6813b1ef423e800307e60fbc20c87f700321c74aaf90012402030c7ca4027887e04ea001c18b000611e401384bb0005020623c87170fed009e38d80ce800701fc060802702520274040895701fe048c09d818b02ba136c2b2800281ff062c200807e8183009c094809d0102255c0c580ff080211d420486530182056a04ecebb01960272094c0271d7a01ac61b80fe8103009c016808102c601fc065806b21d24474013815d08ae062c2008177049e460474d91848103009c01d818b010e1024aa984570b3a0af4094823f025624dc2588177111617f4040864700a64f9a0bbc0ff147d009e50880cb0346287c744823d02ee067c81a80270316423421881a905f611720d4c19f0c3e17e4983865903960b2a0d1ca1f1d1208f40bb819f206a009c0c584092366068a0cfc087026a01fc136811c804f00b411e81770d4a4604330818b081245e41df908d0be22844013814d010e048c229816b0c1a05fc45588ad0b86214c49c83cb0e9a115c22e801b0a1a00e481a82e305de459c13c845e82ef) (q (ReplayFast.packedGroup 6 0x1767b2840f1ef1007e7b28f7907623dfc0458135003e3d947c086f3002e3e1c3878f831ef2088c02e817f112220ac14f8245045e3d5a02ecf651f021bcc00b8f870e1e3e0c7bc8223045e026c7ab81f9048a120c14f830724c1007e0f58f651f023dfc3798017018a3c7c041805d003d04d67bf808b1eca3e0437980170bca3de41118f870e1e3e0c330813502d23d5c122809702da1e94bae8f8482d33d947bc8223045d04d67b283b11ef1022e7bf816903da03fc13e823d0566026c7288e4f035e4b2408988b5026a022a13ecf65082e005c18086ed1f0609f420a44178e363e1a08dc11b0361069e0d38f651f0e031474d8f1e882b031478f440f9f02088c04d41a79eca3df420780170dea3e0402481a71e72105422b847d0536132c5048f7a882b3d947be840f002e1bd48578f80881f1c247c341a7809208ea0cfc1a7033d10360f88778881307e43908026880f0a4414e836b0709100e22891f90dda47f2200c32709ce36fa1ffc4cb05c50fbe1f781b287f7479c8f086e523d10bfe2d9854705fd0fe680490050dca401a1f9c01b0a960bfa12bc1ef04ae009a1c6cec11d921b9c766407580ea0e32015c02b00590fc621193eb082d0e3603780228657028c0d842a7871a06c207bc0f706550606301897081e703dc063c0f3054d02d605a80c702bd02e60c080b903650fbe265817687cf0dd41b783de80b7199c02d43e3890e1cac00b43dd897e132422243db872a06c21ecc521073d0946128839e87af11f411e4037807a00dc0e685cd061d0dfe148837e87ab1e6c16a43d38e66005a1e8c261002d0f3638a805087970d8c1b583ae8787165c2d985b6871f0e3c0d8418d8b9217140c643b38a821cb400b43a78bce0b34a3f41b9837216921d2c1b70b490e8e2d981b70b6d0e863ba85ab0f410cf6225833c806f00dc178421380a616f20d8c213056606c21c0cc57002d0dee7e593050a6d0d76608875501ba28dc00d91bc86b30d6496442138b5e05241d084892592084c1d2835988ca026c02a83088427052410985af0292122455483ff0986590445087f5112e190c43385872592027c07a83a118221d54b9080dd146e5dd400d800b012e4d7c08a921f00ce01e402a845901a60e9c0f2828105120c4445b892704e20e021abc6d1002d0d3e205802686930a8400b432b83ea14da184c5a10001072604d81cc80130a0c074854b0b36177c9de800901de160434e41b19aae35640e48cc503620e8c1b881430ea22af41ce8aa918ca352c1468cb2839307241cd81b085db0b342f382ee84130abc00b41b183622af45548d4b1ab60e8c6ab85151ab1072655e81b182860e8a0a3c5e70941005e0e4801681c303844344017836208240a382b3002e0cac176879507ba0d741a483090a76264c2cc84c30b3a1122195c32b06120d265548146865706c4104814702720d241cd899b07ba37bcc2b8b4285a31e5442841b1828e0e344cd814703620e54176876d05a2611cac980dd06560c24b7683dc85a30bb426f8147002e2aa418483dd0b1e14ec3c688f3098612dc22482d1086506c60a3839500a5051e1598017028e06c219ec5e70939030e06181aa811709c404541e192d20782101c2031fed04f6093813c82cf059c7bc433b8b76484a06ac0d504650ce633e873e863713dc51942ab8b360aaa0b4ca15000103062b38168802715b4060400b8016004a04ec62b013902f605e8000832716740c9430592be08f2181c9a31dc905d601e817486030a742c24009801e002203dc3fb00f50bfe1fd83e685e30fec1f1413b888204ea177c43902750b8e21d813a85a70f6409d42cd89ae04ea165c42702750b26214813a856f0f4409d42b187aa04ea156c42b027509ee20e813a84f3106c09d426d883204ea130c651027501de03b813a84af192409d42538c8a04ea126c3d3027509261ed813a848f192c09d4227886204ea110c42f0275086e21a813a8423109409d41ff885a04ea037c06f027501d603a813a83f7152409d41f587e604ea0f7c3f10275073e86e867083970a0c3e141478566051c1ab81c9856626220d8c14506ad05de0bb8fa6834b06943c481b117f9071e37181f0837f18b435686f8828320bc0a041b989c204ea0dbc4db027506d693f813683571cdc01641a98b561dcc29b40ed907600b48be8217227d0096464852514060094278849d027606a414a821501da3b920d4c57b0af23afc760840513f901860308000834f2174202840d1eb5067e8a8914b080e3d7a001c43d0276067c0d380031ed5069e202840d1ed1067e21e819f0275068e202840b1b7d067e8c88f6d080e46220c7c5b92b6a10143059137211d062e239979a811f0064047891909a506060008195087a04ec42e821906f505de917840b2435031e063800082eb11d44144163a47a3ec4205922282bf4544915821d23f102e600080b902be101c86182192295057e4988000817328b400040b5800202d447380b9080e08748a5404f809e4802039c0732a15057626a813a829b07fc00a413f96fe13fc5c84133941610441fa83f9086e37b41be4123ad8a018a06dc81b0196031478d40b18162032c05f8fea81633c9c0628f70814f06dc0ec824680bf032c05f8fec80730e6c077401b8aa204ea00ac5db0bae00e43348015014e58b4153801b00be024c166813c802b) (ReplayFast.packedGroup 6 0x16a02bc0090086015c049807f007a05a40fd805f1782195a02fc0ad00bd015e02b807f8012010c01e808a80af00240218057013605a4ade81fb076608ccb16805f85060b9202bc05700be0acc0d7405f8b360024021807d029a079c02f823d07ae05a40fd82610a0d017e004804304e2026c0b4814704c21a9c20083270251015e01e80090086026c41480e90012010c04d882902d207ec0ab805702fa0aaa02bc0090086026c41480570d4e06ba02bc09302ae09dc01e8656808718042fd83b280830d9c14c4009856601040218009155206ba004c04302da0b2410880e92d4a0022021c0570086017a02bc057008206ba02fc1750b9a1724049803d0eb605b4164821100fa1bf408a8af5249a07c49cf404380ae010c020816d059201f416681750176181403f805f01b501fe02f80b100fd017e15781ae80af01f40b682cb0086017c05481750b8e171416680f308c60e54370805681e701f40b68211059202a40ba86050492024c2e48727237a072c9cf80ab86224932054c0a90136139a054c175024a05b42e68249015214a427a8140815305b412485cd008609b410880a90db2024c3e48666815301f40b68211059209b4165804300be07c43028249015217340928b4d0abd02a62e685c9093202a41f18667057602ac053924d273d02ae18b832503d1017e055805f02da0b340f8405f87d208e40b682d309de02ac16680170b5211cc300804300820b2c164807d0466166c02f817f01e60eac093930281e7079c180912b23423dcc84d90f12352277487540ab808605b4164847309ce1c7c38d803d0316017c55480ba808703cc13880f302da0b2403e816b0596010c13581e680af0b541f1404382d611d40b682c900ae139c0d080f302d611d402b84e7015605b402080a3007a062c0d882cb05920f8c135804280af05ac055816d008203cc051803d031606c416582cd002e067c1e58056833f09cc079416b84b203ca055c16d059601f4164804101e607f405182d3056e05ac0ac81a509ce02ac2cd819e834b05b415b80f300820b2c164807d014605ac00c823307c6028c0d8826b03ce010e1e5804282d70974137827503ce05ac0d0c70f00bd05ae0d884e70daa0f2c2ee40f382d601f423a826701e506261f4823c82ff54fc6468705047905ae020816b024200640c4817f035d06260b6826d08ea05ac00c84e7094615fc2b5818902ea067e0da9716831305b403e816b0032005c0208121059618043028189033e0e7c1ce81ae833f071494d87a5031b0bdc86b4189973e05241d7416b82d601f411e8601029a11d40b682c9202e017a0b5c07d008205b416582c904ee079c0b5849f029224ea0b5c07d02da0844164823d07d20b2c13b81e705ca010405681ae81e708f43008e90808305b416582c900fa064407988b3034a1c9c15d804108ea0f14273404182da0b2c164807d01e622cc0c881a50e4e0aec132816d05960b2403e80f3008209b445981a50e4e05aa0bfc0b308ea139a0b5c09b09ce5d2c25140f382da08441648157008203cc08a404182fe01040c8816d05960b2403e80e301d2063406f927f2a3e17140b580190e4e062412181ac82d705ac1d580db01630bdc058418d813603a40bf819102da0b2c164807d24fe547c0f881ad031a4e7a0bfc16d05960b2403e88b30aea0692055c57f024e02aa0b6c16702d21814b8b4169807a07220b3c03d01360bc209ac40308a21bdc377920480bf017c46c407d8fc605542ef8a1c805f0b3400b401f87da06c200ac02f002a08d400f8f851ef20bdc79c402f802a3de40178f39044a08647c08f572bba592478f801909761dea017c015005e238403e871d1f0d01f601788e1002a09540e991e3097604d2017c01504aa074c7bf8e511c9e02047c0803b029e021c0b3401f802a39447bc8e4f003e3e040178f5700fa09541128f3903a600ec0a780871efe059e2868f83057a1b940a8c019002d01f60178f5704560052017c02f00f9022e04d8828805f00bc30281511e723de417a929f0a0a3caa03ec15102cd00be0a88167003e3e047bd808b08b63df40a88f39005e3de410e801525a63dfc7c38727002e05b43728191024207a47c189bf1896201c78f92d500fa07dc1a3831d0f8e0e1a045c15102ce4b4c7bd801f02a23e0400a808b02d205b43938f8682db3dfc79c8f79043a005400b82bb0dca3e0c13182691e9206844768f1e82d3054479c801f1f023de410e81911e122ee20a8c01f1f023de410e82350029007e00a85ff25c6007a09ac47d0115020611b8c6717ba1c7c047401f8bfe005400f8f57045a02043e8401f9e7200547bc8219047100567b2801f034e3e0c09a8f7d002a3e0437480170e423e1a00acf65003e069c7c181351efa1c5c00b829705360a447bc8e2708f208ec1198f7b1e723d5ca878665100e4b5499281f3002a101a09ac0d11ec9007e00f8f6501a23df2045cf7d1efe3dec20281b280bb067c0d9401f9eca022c00f8417002e0a5c11d401f81163dfc00f82b31eca06447c086f3002e17947bc82231f0e1c3c7c1860d00ba04d446288b9115e18e43f18f7b077e08bc1618f571f0a05443a541359f0204d47bc405d9f023d9437980171f0e1c3c7c186610c1a0a240c885e51ef2088c02e81f909061aec46088a30d0e04d63d28f852e623cacbbe82df1ee9)))) (q (q (ReplayFast.packedGroup 6 0x1b8c00941cd864206c20e5c34704950046008801680a3014400b41c986aa06c20b8c34702e1001e1a38006838b1b8c1dc41c38dc61f420dec3470b4106e61a38230836f1b8c3d541b58dc626ba0d6c6e30add06a61a389b0834f0d1c4c241a58dc61fda0d0c6e312fd067e3718350833b0ccc0d8419ba99606c20ccc6e3039d065e37181bc83171b8c15d41898dc625b20c3c6e30a7906163bb80168307205c00b418192c6005a0bfc6e3129505f61a3898082f31b8c9814175a98e005a0b9c34708cd05be3718c6682db1b8c4a1416b8dc64c920b4d481002d05963ac81b082c7517c00b4157a98a005a0a6c6e32549051e371977a82831b8cbc341378dc65dfa098d267002d04ae1a392fe8253110c0d841238dc61b7208fc20503610456347801682131c8c00b41058e3a005a07fc707002d03f6381801681f71b3c00b40f78d9a005a079c6c7002d03b6365801681d31b8c36b40df8e5e005a06dc695002d031e38c8016817b1c5400b40b1825606c2056c6e3073d02961c981b081430e2c0d8406f872206c202dd0492411015e1079214808b0294050841e80770d8c1b583ba803301bc02d8099012a006423c81070076011409283972932157c99780a8808b016c04c8095003211e42358477008a261449088df0bae3a2450f933f10623ddc822404588f2016c2d0802d00de0064083803b047e05bc03580ed060a05944a689f7008617940c880570bb21a04660804508c901be184805b856600ec1c9812b00b611e400c806f1eba0b54082406f88f2006416a819a80b7016c00c8479020e00ec3cd835b00de122c387962d08c902a627480550279016e01d839100b5028e340804280b70004029c3750085006601d823f0032095400b805b02aa05e40dd899103a611d423b847900fe028c0958053026e1fec05484fd073e1e6c7ae40a98002115c0218681209228649118c852225028e00081b101170db4021407f826205ca029c03b0722010c02d812b0b4e05e47ae879b036e00ec00c847908ea264412a81d3002e1a04029816280b711e402d803b0032005c3f58053072606c403f839d008501fe34082b480b7096401d40438566048a01dc03b05721c7c393820d00760ae400880df0e4a1c9c38f8179132200040b1821d0086016c03f840b1e06082a03fce5d0415016e786820a8087453c2968f628077010c02d803b008705bc043804280b7070c466805b000202f40458475052e0854111801700fe4532045c47500b602f42ac807f056607c4245407f81be102c245872101d901be1cf848a80b711e4083809500861194036861680af00b4874821721c1010e0f0816e807b16cc02d40358e6606040284033868e0c341b58344801f003c1328033001e00641598035008600f402b800900fa0e7c03785fb02d20882037d0cb221e06649174057801e0acc9648121035d00f601a803d013600da01ec03503fe09ec037828301260e4c01e82e508ca008c1d088292ab604f201ac033001201f401a80431b7e015c05f8fcf1f8a40248038fd9032e047a02bc22b001d010e159800f0032005c00484cb098a12e426681470136378201ac239001d00ce12f800e803b1dec1fc400f807a01f402b800f003a0534019818300fe002402183f3006901fe0c880ef1db900d6004800f0086015c0c8801d0ba201f40a68033030600d431281850c4e17540638536806b01f427a84ef10e60622019c009006a175402182b3006601963bc805f8e62005a01ac0090766010c31481ef08fa073200ec009001e015c0c8804300fa053400e8e85116625bc15483f302120dec14183ac803b002400783b300ae0644021807d029a055c078801d0a621dc4b1289c6803b01f40048057001e007401a8043029a055c07884f30322016c17f92f904d60c8c18a83d70a6e03fc0e6827a80b7103400b403583223b7418a80ee803b0024021807d029a055c078800f0766015c0c88731054220a40e681fb006a13e400e40358a621dc4b12813a803b002400783b3054200740218829039a07ec03e814d02ae03c42798057032214dc97c827b062a03fa00ec009008620a40e681fb00fa05340ab80f109e6015c0c8852f0a6a03e497c400f80ae0644004804300fa0534007803d013656f441481cd09de007401a815701e2016c02f852f165e03ec5fb81fd1cfa08f202fc4ef03224d1c2d58e4501de0c4c16a8ed880b7200c3a0873901de280201ac19104f20ab403e814d1c8e06747268107047a07f401a80330a6d00d6723853501ee061a00ec03d0012010c04d81cd2b7a01f400780570c3e094c0f8819c801f01f4004805703220a0c00785a70086007430f861d0c3601941eb8c570b2a0b140fe80170cb60ab415883a5006a0a6c1c692850cce016c02f4065803a0024021806504a600f40e640658012015c00781910cb60ab4109405f84fe07f405180fd0669011e1298016803b015c0c880090086011c156803d011616da007c05703220024021801d0baa003c0838f19008e022c72681b8803b015c0c883930012010c03e814d007a019402f861f01e219541cc839d0f9a0072032c65b18ae073202fc0090086015c0c8807d029a00f417f822104f2017c524808b0f9a1954032807e811711ec2c9882880ff08f41eb986880cb07f413880650f3206a202fc56d0f8216d202dc03d05fe) (q (ReplayFast.packedGroup 6 0x5e011801d003200140d983c7002e11f433c4023803200740028c3703650076001801102a2095400280190996008c0e8802504b60974040801c804b000c12a802303a2001400c8025186e02d2012c0190022000c12a802303a21dec012847d04ca0272012c00304aa008c0e88001002205442658005003200940af847d08fe0fbc0f7839d0051009600182550046074400881510996001400c825b0ef64012011c0030022054426580050032008c78291f91e0e06548628225245e48ac0f680d508fe04ac0ce4023800600440a884cb00320094351847f0d7a07bc1ce802300530044021836d0149008e00c80110046068c001815109960094351825503b60f1c00286210032000c008815103124c6c24840258006095400c80110046068c0ed83c702a2132c002825d004a495c31081c509210096001801102b201fc0294023800600440a884cb0006004412c801780321a8c23e90c1229208648f64011800607c41c0801104aa001400c802306ea023c00b80b900ba06cc0dd80b501fe04140bb804b10de13241278cb08047000c0f88011000a00640978017800609540368152800700640118005012a0e04001802512d205cc00b805f014a0b5200bc003004602540128173016225a408a80db0506005c2ce80fd01da3b542378164804b0094001c019004600141c0800307660f4c3e382d48007008c00880050032005c00183fd0046005c01580110702001400c845700a239dc42795b50b7203f4014836d016206c498f4029a2f200a48469181032205ea00bc0230702006414a801702aa0564083849500a216e407e84c9096e0b1c26c40178056008c00880050032005c1ba812e802f00f4149801900460e040028035002e012403781ae809300ac1b68028806b00d403c403d806a01e42a740358092132404a803d006a031400c802b06ea3fda024c0190046025401e8035052a0e0420984b3018a39ac0118381003202542ce8ff71cd2088c10a81c1200e3f64058846f054900d602a8035016d00f614a82850032008c00880950b3a0e0422581fd0306026401e837902ea21f41ab80a90bc21d0c0b4403d8b3a008c0088019089607f40c184f3007a04c42d48095099202240ba8157023a03f4027403d80321674011801108960b1c2f38181026203f43c9403581124b22015c0230022001400c80430056000c9648283011100ae1428295070a13ac0f0806e80470a5c01584cb0032008c0398087000a0ecc0d4886d00de028c8c9402b806a008c1748019000a008c0d58297006a01cc19c84b9234e00ac2f383e6806b008c012c019000a05fc1d94023852e001400c819708fa11bc001802502565924011805910fa01241778035014a00f2024c019052e001423e8025038a05bc265860b232e0bdc848402380320a5c002847d000600c4012808702de067c01184f50092132c74180d502790126012866f2c9204ac23e8197000a006402482ef006a0294432833d01d10126002801909ea0094095866f08fe065c29585e701aa067407481ef00c9009600c8297000a11f4001803108fe067c0cb80251d4a063c73b884f0b7256d448b802b03ea179c01e87bf24a6040c98f402b800a006410981c6804b006414b800508fa000c018846f08fe06240cf8197036a06dc30180c1004a0cfc09a81cd024a022a009d1ab230a1e948d340058136001412a81df03e60122002c00500c2012404d8019311e0a5c00c9185233213340e0400580260184015809b0b3a01ac00284cb0745001610b8297003216e47f388c9017e0012035c1c700c1004e03080910056026c10b819f00d6004a048c5a70b5602b2035c0190a361494512830309e20ffa009c02b00c217dc04d8013033e06842ce8049003205b40c98127024a01aca0f83f7120501ae05b805501160002015c09b00c2012400c8095045206a40de802a80c3012400c859d018e018405e809b00221204226806b03950186063801900c2037c06780f30136069c2454061818e00640f38091069202540dc88c900c20f4462240cf8032037c04d886d0915031e0638151021231540b8809a8093026c2ce811f00920e0400c8011025202f4240844d00d6033a094c06b00a1047e0248019018e042462a809b011e1faa048c20d0691012604d811f099612e400c8049042e0244094802b02ff09cc4364129803204a4432814f867a0f9a094c019058e0f9a048c049099612e400c8255029e077c16383e700010126024822904aa074c0ef86788093132c25c84cd003211fc02482c7012209540ef83a3000238441b98412812317dc0cf8197025205fc237847f08fa132c00c80b10132046c048851d01820724464852505c5047e00c809b052e047c7618ec1040616e403981550bfa06240cb81cc8407026c10182178bee070a101c09b0032047c035821e823f006412a81d3023e085c35e411f803207c412a81df1b7e074c08f825b02fe02fc101421783e2006405281ec842716cc17740198032026a108c1f5004d00f63718c9c806b1b8c01e4017806a005a106c3cd002d082e371887a840b102400b40258dc600920ffc6e309cd07f65e4801683ef0e9c00b41f3868e0c220f8c6e3057107be37183d883db1b8c12841b187aa06c20f4c247002d079e2e9801683c30d1c1ac408f811e005a0e7c2ed002d07061a381c08027) (ReplayFast.packedGroup 6 0x5600183b6801f0a2c000400785220002002c6ff000300040a48003001e00045548987002a14e400d84c90b6222549bd8007000a25f4153942d1132224c281972f090900160018001001e2aa400a801b000a0f9400c8454802b00040a48003001e00040038aa9130e00a401082a70eb61ec415982d50056052c077801503b207548de40158006003c00080071552261c014802100de0a9c964809f01ba0052015c003001e00040038aa9130e00a4010806f054e4b2404f80f506520bac08b801580160052014c00f15521d6c00387b105660b540009215029203aa010c00300760dac1b1897d09860eda00ec5251cb63c041a78f0a802b000c00387b100020acc08c813305c25904064983b07bd002e07a894f01c1001e00280070712000c0078aa900020e6c1db848501d60eec2618767065e2ae2003c003001e2aa400280070822000423684c32c8222843fa88970c864b2404f899306ba1d540378067146e0bf4069807905120ea2003c0030002003c554898701ea16b415983db000e1d6c0758ef5242a55843e288ef113a2d5c00d85370bce0464ae289930a860f92003c00f06d60f6a002c1490003000c00782b325922aa4003800b0036008406e80e701c6043c086801d050620bc3fe833700020054034800504122e445bf8b89020204fa002c003002a01a415981f9075600140f581e301960334014400580060acc0fc9299000a45ba010c01b0042044c0038aa905661d6c000802b01de00e428f839706220b5411a929905cd00ae00083290682000c3ad82b302ce08240158df31c3e38dc1e483c106e247d2015c0030566596401583711c4237d4b508d0c8057460c0658f928043000c96480830036001c55482b300aa044401b803100f61434104812d07b60e743ad836300420cdcb2c91d280430acc70f8caf051a5b4a005c003001e001c55480f525920acc005935f237a020c0188055050614340f2831100421d6c0778df31c3e38dc03c83c907820dc40b391f48043002c9af92c901062aa4a518283237a00c407a805503ca0c442b480070b5a0accb2c875b01de076c0ea80a705aa1f141ed839d0a6e0d8cc43849723fe03448c1400ba592038c141801d09d2002a00ec0032592039c14180e30ffa20bc06e800715520acc6f98e1f1c1e32bc00e8d0b07360a9c1688e38803b000c1598df30b1a008471c83db07820802005c00329360ca496480e70506038c3fe882f000e2aa4159800b15ea00745058e05194633fc0108e2307b60c7c710401d80064b24073828301c61ff441780dd013e0acc3a9801d19da324c3b38881015e5d6c46a83db0aaa4dec9bb8df6803b1d4c29f82b32a025464289876710f22c7c67c400b80060ca496480e70506038c3fe80dd000e2aa415980ef00724a64153836305ae0ed46fb8e23108e163429f9472800f0acc18c801d000e006ca4d935f00f2156c015400780062aa415983f5092a1114964800701ba039c07184ff105e0404209400780060acc1ee8319003a2aa41fa8495088a4b2404f80f50226002c03380a9079e129c3a780d907c2104c16e887f01ee02cc1cd83db0fe60de400387f102fa0904069401d80062aa415983f5088a0ca4015801d00360f3c06c967905ba1d9c1cd82068057000c55482b307ea14fc222858d092a4b2404f80dd01ce038c41787532a02104c280851312a10076001832915520acc1fa8495088a03d496491bd294601542b5800b00620f3c0f2855306220b74103839d0ece621cb3c81f6801f003c0a4801c804b0bcc82e401d801e00743a3971702860acc474401d80060acc007802502862c245568ae9050635a400e8371063e029454c828d14d214fc0154025801e050c1598025161a0e6400182b305062a64017830f0eb500be001800f05662ba40128b0d1ad216441b88b09066e474c1a0838f1a9a0a1c592402580060acc0128d6880570c3c28540258006003c1598b092d662ba200ec00316162ba458682c11559003e1598023028a0d1400184ad061e000c01a88991126225c3218469069a14ec1b084b507c25dd41e3800f2e360d4a007c003003600ac01a8895279e11a4261800f069612b415980f9004a107c05d8045003a0c2ca9e834307d61aa47ef84f50c2a39a40498075040900962d481cf005e179c0f4804702c60614012402b800600aa01ac00308d2130c2569641061e0d32007c003028a003c015c34508d2130c2c483610a8616c444b936f2e42337c0cd84b4801f05141a28003028a003c4ce834d08d2130cb20889726de289c001814508d2130c007899d069a590444a937b014a0d0c0508353125e0d12007c00308d2130c2c4802b001e107c35480fb088e12a4ae087b9068500ae1ab800e8053058431f833722dd0096c5080f0804700441af401d8d6a12a4bb7401981d628da000c36f0001004600180110889005e0018df480230afc18c4005899244ca001c09b000600440a8801d000a06240cf8255002e01c403b81d103b6240c35780e501ae5d5c50040058006095400b81d1003a00440a8800500320b6c01186a304ba0b640464023803a000c16d801904aa005c0e8801102a2001406184b9099a070401187eb014a02b2011c003003a004400c825b029d005e00e800300220544002801903660934011801704ba070c16d81c7011a0cec3c286eb2479))) (q (ReplayFast.packedGroup 6 0x26841c14013800a0004003801100d205740608061234e00b416a836507b6004a003c00d0086001c14780c8800f0054008815d000e0a3c05840158022086c1138013001646f2009c00d00850046000800500d200a41598019001f0004900919906de08d486582f700ae48da003c0150006004a000c005000204e4159801080030acc0078005056600041a280050002001c1c4839b090a00a41e7858920522264449850924c9005600180d28027006c03c8016800f001c14180c4800f00540038005056600041e74007800a00a400381450026590429d889526f6020400e801f015e35ec1a2401f8f62001c964839701660fc200ec005056600041c24015800a0acc00383f5028a004c1a68437259202cc1be80bd0779004e0028589088e022a003c2b3001a001c0378062801b00141598000800f0acc002800d006a001c1538011000900360028029002600340038001054e018a009c2b30f620b540094007800e00541e74007800a16240038385090a05143b6834501762aa429d83bc800f00142c480590f1a001c1bb892f11ee23f49b7889d0f4e59043a3971706f9001e0028067000e02e402688c70a1e4deca354017827600240134015800a081c1bc8007125e019c06a4013800a00a43d880cf015a01d491a40118002018a007c00500020eea006c15d078500160028015000a0acc0a48016800b003400282b3007a031402880550032050c027800f008e0c6c153400f8566001419887672ee2123c1ed8052801b0524002c2b3008a00842c5804b0a8640a444a889711324dec9b788930ea24994592807b00920e3c05440018002003400c8059000a008c18c8029001e2aa4bc283f4801f008c18c801915520fd4048874f246e033c0058024800b00340028019066e1582002c019001a5b44000800516120a3c657809f1c720f6c0478040800b050c0084001828a0004002800f002600742c8802b2052225c9b7889526f6150c44c889300f601bc04a83db05f900763a88004802700ac002854300b235ea007c59100560014814889726de003c0198082801f1644015800520522264449889726de22549bd8543000205242c8834b014a0d0c3a8807a800b0004002814900560da400e889726de003c037400180560004002814900260076b208aa907c9004e0a4889711364dbc46580b9065a0f6c007c03b010500160a483608003016401585912052226c465800501a2225c0068019001e001c04480b70172026c35480730c5601c400083db029201640098747243d004e25784cf26de219c2c880590ea25c8403f87a72356491c3c782370b86234c4eb40018c5616440159029112e4dbc2a180590f22028c66f87a70e8e1d3c3bf8001011a476c11b800913ae5e748ec400f80561644814889b119622642a180b902920d0c00780330145003e44985432e3615da002c00f00da0012006c0c3003a003406083750059003600e805700260034047801e801b004c00e8057001a007e016818d248d003602b8013001a042c053400d801a004c02b801f230a46ac17b909a803f007c3008009010e019200fc06900ae031c01c80cb01d63eda009c00d00ae004c11d805a8027015c00e823500fa220c9238013006201a4042803901d5007602b867d001a016c0178085007e00744528002803b015c006867d00b6017401f809700be004c00f867d00b600bc042805d001200e402f801300b20a0c09081db04ae0844013801d0bc2179c05a80cf00ee165c05f403f803619f401780850566000a01cd57d2d02000c0fd400d80ae003433e805d00b200fc0098039010a00242e0823d00d201ac066832b06d637bc85f8bb923ed00fe0ee800d003f02c402c8057003e0dac1b8806f015e05145d98044803f48543aa971700a1003602b801f248e485404c8093013a17dc337800c803f015c01f8099012602742fb866f001a3bf477c8883273e42fc95182fb014241740ad801e801b0a0c1b5811b0622493416781d9001a075c454403f805a0bdc17c90d7007e41a200fc0ab003d015e14180c50eb500961078057004a475204fc06900ce027a06ad3c10111027e04493c1013d034e2f380ce808f0acc023400187f60002020c041000103460df80008007000c1058000819f000400181fe819b0004001837e819307c400040c787de0002062c003061d030e0d680008183000c0d28000809b013400040bf8332000205ec2a3000102ee24980008173144400040b78c46000205ac003132d02c60c58000815f000c2a28000815b061c00040a980061462051d06f00010286000800302f1027e9448000813b000c0b580008137131c00040998002000c0a64095a1da0002049c003028e0002048c00302820002047c003026e0002046d1770001022eadc80008113509c00040878002000cafa4083aa6e0002040d389000101fea36800080f72ffc0004077a536000203ac123000101ce355800080e318bc000406d8c660002035c29b000101a614e800080cf1ac400040618d06000202fc6f300010176340800080b319fc0004055800637ca029c0031bed01460018a0a809f000c574404b80061152024c003089d011e0018cec808b000c222403d8006283a01cc6f5000100de2558000806b12f400040318dee0002017c6f1000100ae2608000805313140004021899a000200cc1c70001) (q (ReplayFast.packedGroup 1 0x40678019233100160108005001100060348000800b00dc0024009801a3842003c00d00860034000801100260024003806902ba006402b80390016) (ReplayFast.packedGroup 0 0x41598003002100061598019000e033c00280010502003a000c007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40566 : (runProg 6 (evenMask 217) (s40566,get4 s40566 0) p40566).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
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
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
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
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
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
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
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
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h64 h70 h76 h78 h90 h94 h95 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40566 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3465,(R (R Z7144 u64 64) u94 94),(R u1 Z3 1)⟩,⟨Z1076,(R Z4612 u124 124),(R (R Z7786 u64 64) u94 94),Z1076⟩,⟨Z1843,Z5472,Z1843,Z1843⟩,⟨(R u113 Z2554 113),(R Z5836 u124 124),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3713,Z7419,(R u1 Z213 1)⟩,⟨Z1201,Z5212,Z1201,Z1201⟩,⟨Z1990,Z5551,Z1990,Z1990⟩,⟨Z2749,(R Z6316 u94 94),Z2749,Z2749⟩⟩,⟨⟨(R u107 Z557 107),Z4190,(R Z7533 u94 94),(R u107 Z557 107)⟩,⟨Z1362,(R Z5300 u124 124),Z1362,Z1362⟩,⟨Z2178,Z5694,Z2178,Z2178⟩,⟨Z2867,(R Z6650 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z979,Z4400,(R Z7657 u94 94),Z979⟩,⟨(R u95 Z1604 95),Z5393,(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u109 Z2327 109),(R Z5765 u124 124),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3073 u64 64),Z6844,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3525,Z7200,(R u65 Z32 65)⟩,⟨Z1108,Z4652,Z7828,Z1108⟩,⟨Z1870,Z5488,Z1870,Z1870⟩,⟨(R u113 Z2612 113),(R Z5855 u126 126),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3764,Z7441,(R u8 Z308 8)⟩,⟨Z1228,Z5247,Z1228,Z1228⟩,⟨Z2047,(R Z5570 u126 126),Z2047,Z2047⟩,⟨Z2783,Z6410,Z2783,Z2783⟩⟩,⟨⟨(R u45 Z634 45),Z4236,Z7572,(R u45 Z634 45)⟩,⟨(R u95 Z1399 95),Z5318,(R u95 Z1399 95),(R u95 Z1399 95)⟩,⟨(R u107 Z2229 107),Z5711,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2883,(R Z6739 u94 94),Z2883,Z2883⟩⟩,⟨⟨Z997,Z4488,(R Z7681 u64 64),Z997⟩,⟨(R u95 Z1620 95),Z5411,(R u95 Z1620 95),(R u95 Z1620 95)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5781 u126 126),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3153 u126 126),Z6870,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3596,(R Z7239 u94 94),(R u65 Z70 65)⟩,⟨Z1149,(R Z4700 u124 124),(R Z7847 u64 64),Z1149⟩,⟨Z1888,(R Z5504 u126 126),Z1888,Z1888⟩,⟨Z2653,(R Z5871 u126 126),Z2653,Z2653⟩⟩,⟨⟨(R u8 Z359 8),Z3820,Z7468,(R u8 Z359 8)⟩,⟨(R u26 Z1255 26),(R Z5265 u124 124),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2063,Z5653,Z2063,Z2063⟩,⟨Z2813,Z6470,Z2813,Z2813⟩⟩,⟨⟨(R Z772 u80 80),Z4300,(R Z7601 u94 94),(R Z772 u80 80)⟩,⟨(R u76 Z1447 76),Z5353,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u43 Z2247 43),(R Z5729 u124 124),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u113 Z2934 113),Z6788,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z1019,Z4540,Z7725,Z1019⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5428 u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2495 49),Z5802,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u95 Z3241 95),Z7070,(R u95 Z3241 95),(R u95 Z3241 95)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3656,(R Z7277 u64 64),(R u65 Z128 65)⟩,⟨Z1180,Z5194,Z1180,Z1180⟩,⟨(R Z1965 u6 6),Z5535,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u49 Z2682 49),Z6118,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z3866,(R Z7492 u94 94),(R (R Z481 u12 12) u14 14)⟩,⟨(R u26 Z1314 26),(R Z5282 u124 124),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2092,Z5675,Z2092,Z2092⟩,⟨Z2839,Z6562,Z2839,Z2839⟩⟩,⟨⟨Z921,Z4348,Z7630,Z921⟩,⟨(R Z1517 u94 94),Z5375,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2310 45),Z5749,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z6814,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z1035,Z4576,(R Z7762 u64 64),Z1035⟩,⟨Z1778,Z5456,Z1778,Z1778⟩,⟨(R u113 Z2520 113),Z5818,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3318,Z7108,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,Z7160,(R u65 Z19 65)⟩,⟨Z1090,Z4624,(R (R Z7790 u64 64) u94 94),Z1090⟩,⟨Z1851,Z5476,Z1851,Z1851⟩,⟨(R u113 Z2558 113),(R Z5840 u124 124),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3719,Z7423,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u8 Z1207 8),Z5216,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2017,Z5555,Z2017,Z2017⟩,⟨Z2757,Z6336,Z2757,Z2757⟩⟩,⟨⟨(R u76 Z599 76),Z4200,(R Z7537 u94 94),(R u76 Z599 76)⟩,⟨(R Z1381 u31 31),(R Z5304 u124 124),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨Z2203,Z5698,Z2203,Z2203⟩,⟨Z2871,Z6682,Z2871,Z2871⟩⟩,⟨⟨Z984,Z4404,Z7668,Z984⟩,⟨(R u95 Z1608 95),Z5398,(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R u45 Z2331 45),Z5769,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3078 u64 64),(R Z6849 u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3546,Z7216,(R u1 Z39 1)⟩,⟨Z1122,(R Z4668 u126 126),(R Z7832 u64 64),Z1122⟩,⟨Z1876,(R Z5492 u126 126),Z1876,Z1876⟩,⟨Z2626,Z5859,Z2626,Z2626⟩⟩,⟨⟨Z341,Z3774,Z7448,Z341⟩,⟨Z1234,Z5251,Z1234,Z1234⟩,⟨Z2051,(R Z5575 u126 126),Z2051,Z2051⟩,⟨Z2787,Z6430,Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4246 u126 126),Z7576,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1413,Z5322,Z1413,Z1413⟩,⟨(R u107 Z2234 107),(R Z5715 u126 126),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2887,(R Z6747 u64 64),Z2887,Z2887⟩⟩,⟨⟨Z1001,Z4500,(R Z7686 u64 64),Z1001⟩,⟨(R u95 Z1624 95),(R (R Z5415 u124 124) u126 126),(R u95 Z1624 95),(R u95 Z1624 95)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5785,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3180 u64 64),Z6874,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3616,(R Z7248 u94 94),(R u1 Z90 1)⟩,⟨Z1155,Z4708,(R Z7852 u64 64),Z1155⟩,⟨(R u45 Z1899 45),(R Z5508 u126 126),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2664,Z5978,Z2664,Z2664⟩⟩,⟨⟨(R u8 Z363 8),Z3828,Z7477,(R u8 Z363 8)⟩,⟨Z1296,Z5269,Z1296,Z1296⟩,⟨(R u8 Z2067 8),(R Z5661 u126 126),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2819,Z6478,Z2819,Z2819⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4316,Z7612,(R u16 (R u8 Z797 8) 16)⟩,⟨Z1471,(R Z5360 u124 124),Z1471,Z1471⟩,⟨(R u107 Z2270 107),(R Z5736 u126 126),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2949,Z6796,Z2949,Z2949⟩⟩,⟨⟨Z1023,Z4552,(R Z7734 u94 94),Z1023⟩,⟨Z1742,Z5444,Z1742,Z1742⟩,⟨(R u113 Z2508 113),Z5806,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u95 Z3255 95),Z7080,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3674,(R Z7289 u64 64),(R u8 Z160 8)⟩,⟨Z1184,Z5199,Z1184,Z1184⟩,⟨Z1970,(R Z5539 u124 124),Z1970,Z1970⟩,⟨(R u113 Z2708 113),Z6146,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),Z3875,(R Z7503 u94 94),(R u78 (R u76 Z498 76) 78)⟩,⟨(R u26 Z1318 26),Z5287,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R Z2100 u72 72),Z5679,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2844,(R Z6582 u94 94),Z2844,Z2844⟩⟩,⟨⟨Z932,Z4356,Z7641,Z932⟩,⟨(R u26 Z1524 26),(R Z5379 u124 124),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 Z2314 109),Z5753,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3011 43),Z6822,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z1039,(R Z4584 u126 126),(R Z7767 u64 64),Z1039⟩,⟨Z1782,Z5460,Z1782,Z1782⟩,⟨(R u49 Z2525 49),Z5824,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3328,Z7115,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,Z7167,(R u65 Z23 65)⟩,⟨Z1095,Z4632,(R Z7794 u94 94),Z1095⟩,⟨Z1858,Z5480,Z1858,Z1858⟩,⟨(R u49 Z2579 49),(R Z5845 u126 126),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3737,Z7428,(R u65 Z239 65)⟩,⟨(R u8 Z1211 8),(R Z5220 u126 126),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2023,Z5560,Z2023,Z2023⟩,⟨Z2764,Z6350,Z2764,Z2764⟩⟩,⟨⟨(R u76 Z611 76),Z4214,(R Z7560 u64 64),(R u76 Z611 76)⟩,⟨(R u95 Z1387 95),(R Z5308 u126 126),(R u95 Z1387 95),(R u95 Z1387 95)⟩,⟨(R u43 Z2214 43),(R Z5702 u124 124),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2875,Z6696,Z2875,Z2875⟩⟩,⟨⟨Z989,(R Z4416 u126 126),Z7673,Z989⟩,⟨(R u95 Z1612 95),Z5403,(R u95 Z1612 95),(R u95 Z1612 95)⟩,⟨(R u45 Z2337 45),Z5773,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 Z3115 45),(R Z6853 u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3572,Z7227,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1128,Z4680,Z7837,Z1128⟩,⟨Z1880,(R Z5496 u124 124),Z1880,Z1880⟩,⟨Z2645,(R Z5863 u124 124),Z2645,Z2645⟩⟩,⟨⟨Z345,Z3799,(R Z7452 u64 64),Z345⟩,⟨Z1242,(R Z5255 u124 124),Z1242,Z1242⟩,⟨Z2055,(R Z5579 u126 126),Z2055,Z2055⟩,⟨Z2796,Z6444,Z2796,Z2796⟩⟩,⟨⟨(R u109 Z660 109),Z4256,(R Z7588 u94 94),(R u109 Z660 109)⟩,⟨Z1420,Z5326,Z1420,Z1420⟩,⟨(R u107 Z2238 107),Z5720,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2891,(R Z6763 u64 64),Z2891,Z2891⟩⟩,⟨⟨Z1005,(R Z4508 u126 126),Z7693,Z1005⟩,⟨(R u16 Z1639 16),Z5420,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R Z2456 u64 64),Z5789,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3211,(R Z6880 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3632,(R Z7258 u94 94),(R u1 Z102 1)⟩,⟨Z1164,(R Z4716 u126 126),Z1164,Z1164⟩,⟨(R u109 Z1930 109),Z5527,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2673,Z5992,Z2673,Z2673⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3835,(R Z7482 u64 64),(R u16 (R u8 Z373 8) 16)⟩,⟨(R Z1305 u90 90),Z5273,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2077,Z5665,Z2077,Z2077⟩,⟨Z2823,Z6488,Z2823,Z2823⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4332,Z7618,(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1490 u31 31),Z5367,(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z5741 u126 126),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u26 Z2959 26),Z6804,(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨Z1027,Z4560,(R Z7738 u94 94),Z1027⟩,⟨Z1768,Z5448,Z1768,Z1768⟩,⟨(R u113 Z2512 113),Z5810,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3300,Z7093,Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z177,Z3682,(R Z7402 u94 94),Z177⟩,⟨(R u95 Z1188 95),Z5203,(R u95 Z1188 95),(R u95 Z1188 95)⟩,⟨Z1980,Z5543,Z1980,Z1980⟩,⟨(R u113 Z2718 113),Z6186,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3879,(R Z7511 u64 64),(R u43 Z531 43)⟩,⟨(R u26 Z1322 26),Z5291,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5684 u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2852,(R Z6588 u94 94),Z2852,Z2852⟩⟩,⟨⟨Z941,(R Z4364 u126 126),Z7647,Z941⟩,⟨(R u26 Z1532 26),Z5384,(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u109 Z2319 109),Z5757,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3041 107),Z6827,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z1044,Z4588,(R Z7778 u94 94),Z1044⟩,⟨(R u107 Z1818 107),Z5464,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2529 49),Z5828,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3359,Z7135,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3506,Z7190,(R u65 Z27 65)⟩,⟨Z1100,(R Z4642 u126 126),Z7821,Z1100⟩,⟨Z1864,Z5484,Z1864,Z1864⟩,⟨(R u113 Z2602 113),(R (R Z5850 u124 124) u126 126),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3760,Z7432,(R u78 (R u70 Z291 70) 78)⟩,⟨(R u8 Z1218 8),Z5230,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2032,Z5565,Z2032,Z2032⟩,⟨Z2776,Z6384,Z2776,Z2776⟩⟩,⟨⟨(R u76 Z615 76),Z4224,Z7567,(R u76 Z615 76)⟩,⟨Z1394,(R Z5312 u126 126),Z1394,Z1394⟩,⟨(R u43 Z2225 43),(R Z5707 u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2879,(R Z6712 u64 64),Z2879,Z2879⟩⟩,⟨⟨Z993,Z4474,(R Z7677 u64 64),Z993⟩,⟨(R u95 Z1616 95),Z5407,(R u95 Z1616 95),(R u95 Z1616 95)⟩,⟨(R u109 Z2360 109),(R Z5777 u126 126),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3145 109),Z6865,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3579,Z7234,(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1137 70),(R Z4688 u126 126),Z7843,(R u70 Z1137 70)⟩,⟨Z1884,(R Z5500 u124 124),Z1884,Z1884⟩,⟨Z2649,(R Z5867 u124 124),Z2649,Z2649⟩⟩,⟨⟨(R Z349 u72 72),Z3813,(R Z7457 u94 94),(R Z349 u72 72)⟩,⟨(R Z1251 u72 72),Z5260,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u8 Z2059 8),Z5583,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2809,Z6456,Z2809,Z2809⟩⟩,⟨⟨Z724,Z4288,(R Z7596 u64 64),Z724⟩,⟨(R u26 Z1428 26),Z5335,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨Z2242,Z5725,Z2242,Z2242⟩,⟨(R u113 Z2921 113),Z6783,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z1009,Z4528,(R Z7701 u94 94),Z1009⟩,⟨(R u95 Z1658 95),Z5424,(R u95 Z1658 95),(R u95 Z1658 95)⟩,⟨(R Z2484 u80 80),(R Z5793 u124 124),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨(R (R Z3236 u31 31) u64 64),Z7040,(R (R Z3236 u31 31) u64 64),(R (R Z3236 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,(R Z7262 u94 94),(R u65 Z118 65)⟩,⟨(R u95 Z1176 95),(R (R Z4724 u124 124) u126 126),(R u95 Z1176 95),(R u95 Z1176 95)⟩,⟨Z1949,Z5531,Z1949,Z1949⟩,⟨(R Z2678 u124 124),Z6022,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z3860,(R Z7487 u64 64),(R u65 Z446 65)⟩,⟨(R u26 Z1310 26),Z5277,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2083,(R Z5669 u124 124),Z2083,Z2083⟩,⟨Z2835,(R Z6532 u64 64),Z2835,Z2835⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4340,(R Z7626 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u95 Z1506 95),(R Z5371 u126 126),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u45 Z2306 45),(R Z5745 u126 126),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z6809 u94 94),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z1031,Z4568,(R Z7753 u64 64),Z1031⟩,⟨Z1772,(R Z5452 u126 126),Z1772,Z1772⟩,⟨(R u113 Z2516 113),(R (R Z5814 u124 124) u126 126),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7101,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3707,Z7413,(R u76 Z187 76)⟩,⟨(R u95 Z1192 95),Z5207,(R u95 Z1192 95),(R u95 Z1192 95)⟩,⟨(R u70 Z1985 70),Z5547,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u113 Z2726 113),Z6302,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z3883,Z7527,(R u107 (R u76 Z548 76) 107)⟩,⟨(R u26 Z1326 26),(R Z5295 u124 124),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2170,Z5688,Z2170,Z2170⟩,⟨(R Z2861 u64 64),(R (R Z6598 u64 64) u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z960,Z4388,(R Z7653 u94 94),Z960⟩,⟨(R u95 Z1600 95),Z5389,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u109 Z2323 109),Z5761,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3047 u124 124),(R Z6839 u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z1068,Z4600,(R Z7782 u94 94),Z1068⟩,⟨Z1833,Z5468,Z1833,Z1833⟩,⟨(R u113 Z2550 113),(R Z5832 u124 124),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3460,(R Z7140 u94 94),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3467,Z7152,(R u1 Z8 1)⟩,⟨Z1077,(R Z4614 u126 126),(R Z7787 u94 94),Z1077⟩,⟨Z1847,Z5473,Z1847,Z1847⟩,⟨(R u113 Z2555 113),(R Z5837 u126 126),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3715,Z7420,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1203,Z5213,Z1203,Z1203⟩,⟨Z1996,Z5552,Z1996,Z1996⟩,⟨Z2750,Z6328,Z2750,Z2750⟩⟩,⟨⟨(R u107 Z558 107),Z4192,(R Z7534 u94 94),(R u107 Z558 107)⟩,⟨Z1368,(R Z5301 u126 126),Z1368,Z1368⟩,⟨Z2197,(R Z5695 u124 124),Z2197,Z2197⟩,⟨Z2868,(R Z6652 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z980,Z4401,(R Z7658 u94 94),Z980⟩,⟨(R u95 Z1605 95),(R Z5394 u124 124),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R u109 Z2328 109),(R Z5766 u126 126),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3074 u64 64),Z6845,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3528,(R Z7201 u64 64),(R u65 Z34 65)⟩,⟨Z1110,Z4656,(R Z7829 u64 64),Z1110⟩,⟨Z1873,Z5489,Z1873,Z1873⟩,⟨(R u113 Z2614 113),Z5856,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3765,Z7442,(R u8 Z309 8)⟩,⟨Z1229,Z5248,Z1229,Z1229⟩,⟨Z2048,Z5572,Z2048,Z2048⟩,⟨(R Z2784 u126 126),(R Z6414 u94 94),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u45 Z638 45),Z4238,Z7573,(R u45 Z638 45)⟩,⟨(R u95 Z1403 95),Z5319,(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨(R u107 Z2230 107),Z5712,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2884,Z6741,Z2884,Z2884⟩⟩,⟨⟨Z998,Z4494,Z7682,Z998⟩,⟨(R u95 Z1621 95),(R Z5412 u124 124),(R u95 Z1621 95),(R u95 Z1621 95)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5782,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3163,Z6871,Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,Z7244,(R u65 Z71 65)⟩,⟨Z1151,(R Z4702 u126 126),(R Z7848 u64 64),Z1151⟩,⟨Z1889,Z5505,Z1889,Z1889⟩,⟨Z2654,(R (R Z5872 u124 124) u126 126),Z2654,Z2654⟩⟩,⟨⟨(R u8 Z360 8),Z3821,Z7469,(R u8 Z360 8)⟩,⟨(R u26 Z1258 26),(R Z5266 u126 126),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u8 Z2064 8),Z5655,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2815,Z6472,Z2815,Z2815⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z4302 u124 124),(R Z7602 u94 94),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u76 Z1456 76),Z5357,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u43 Z2248 43),(R Z5730 u126 126),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u113 Z2937 113),Z6789,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z1020,(R Z4544 u124 124),Z7728,Z1020⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5429 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2505 49),Z5803,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3242,(R Z7073 u94 94),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3658,(R Z7282 u64 64),(R u65 Z130 65)⟩,⟨Z1181,Z5196,Z1181,Z1181⟩,⟨(R Z1966 u6 6),Z5536,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u49 Z2688 49),Z6122,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),Z3868,Z7499,(R u78 (R u76 Z486 76) 78)⟩,⟨(R u26 Z1315 26),(R Z5283 u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R Z2097 u72 72),Z5676,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2840,(R Z6574 u94 94),Z2840,Z2840⟩⟩,⟨⟨Z922,Z4350,(R Z7632 u64 64),Z922⟩,⟨(R u26 Z1520 26),Z5376,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2311 45),(R (R Z5750 u124 124) u126 126),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2999,(R Z6817 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z1036,(R Z4578 u124 124),Z7763,Z1036⟩,⟨Z1779,Z5457,Z1779,Z1779⟩,⟨(R u113 Z2521 113),Z5819,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3320,(R Z7109 u94 94),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,Z7161,(R u65 Z20 65)⟩,⟨Z1091,Z4626,(R Z7791 u94 94),Z1091⟩,⟨Z1853,Z5477,Z1853,Z1853⟩,⟨Z2574,(R Z5841 u126 126),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z232 65),Z3722,Z7424,(R u65 Z232 65)⟩,⟨Z1208,Z5217,Z1208,Z1208⟩,⟨Z2018,(R Z5556 u124 124),Z2018,Z2018⟩,⟨Z2759,Z6342,Z2759,Z2759⟩⟩,⟨⟨(R u76 Z605 76),Z4206,(R (R Z7538 u64 64) u94 94),(R u76 Z605 76)⟩,⟨(R Z1382 u31 31),(R Z5305 u126 126),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨Z2204,(R Z5699 u124 124),Z2204,Z2204⟩,⟨Z2872,(R Z6686 u64 64),Z2872,Z2872⟩⟩,⟨⟨Z985,Z4406,Z7669,Z985⟩,⟨(R u95 Z1609 95),Z5399,(R u95 Z1609 95),(R u95 Z1609 95)⟩,⟨(R u45 Z2332 45),Z5770,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3105,(R Z6850 u94 94),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3551,Z7217,(R u1 Z43 1)⟩,⟨(R u70 Z1124 70),Z4672,Z7833,(R u70 Z1124 70)⟩,⟨Z1877,Z5493,Z1877,Z1877⟩,⟨Z2628,(R (R Z5860 u124 124) u126 126),Z2628,Z2628⟩⟩,⟨⟨Z342,Z3793,Z7449,Z342⟩,⟨Z1236,Z5252,Z1236,Z1236⟩,⟨Z2052,Z5576,Z2052,Z2052⟩,⟨Z2791,Z6434,Z2791,Z2791⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4248 u126 126),(R Z7577 u64 64),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u26 Z1414 26),Z5323,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2235 107),Z5716,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2888,Z6754,Z2888,Z2888⟩⟩,⟨⟨Z1002,(R Z4502 u124 124),(R Z7687 u64 64),Z1002⟩,⟨Z1625,(R Z5416 u124 124),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z5786 u124 124) u126 126),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3181 u64 64),Z6876,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,Z7253,(R u1 Z91 1)⟩,⟨Z1158,(R Z4710 u124 124),Z1158,Z1158⟩,⟨(R u109 Z1918 109),Z5521,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2666,Z5982,Z2666,Z2666⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3829,(R Z7478 u64 64),(R u16 (R u8 Z370 8) 16)⟩,⟨(R Z1301 u90 90),Z5270,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u8 Z2068 8),Z5662,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2820,Z6480,Z2820,Z2820⟩⟩,⟨⟨(R u16 (R (R Z800 u12 12) u14 14) 16),Z4322,Z7613,(R u16 (R (R Z800 u12 12) u14 14) 16)⟩,⟨(R Z1487 u31 31),(R Z5361 u126 126),(R Z1487 u31 31),(R Z1487 u31 31)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z5738,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u26 Z2950 26),(R Z6797 u94 94),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨Z1024,Z4554,(R Z7735 u94 94),Z1024⟩,⟨Z1754,Z5445,Z1754,Z1754⟩,⟨(R u113 Z2509 113),Z5807,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3258,Z7083,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3675,(R Z7292 u64 64),(R Z165 u12 12)⟩,⟨(R u95 Z1185 95),Z5200,(R u95 Z1185 95),(R u95 Z1185 95)⟩,⟨(R u70 Z1973 70),(R Z5540 u126 126),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u113 Z2712 113),Z6148,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u76 Z500 76),Z3876,Z7507,(R u76 Z500 76)⟩,⟨(R u26 Z1319 26),Z5288,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R Z2101 u72 72),Z5681,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2846,(R Z6585 u94 94),Z2846,Z2846⟩⟩,⟨⟨(R Z933 u90 90),(R Z4358 u124 124),(R Z7642 u64 64),(R Z933 u90 90)⟩,⟨(R u26 Z1526 26),(R Z5380 u126 126),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u109 Z2315 109),Z5754,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3015 43),Z6823,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z1040,Z4585,(R Z7768 u64 64),Z1040⟩,⟨Z1784,(R Z5461 u124 124),Z1784,Z1784⟩,⟨(R u49 Z2526 49),(R Z5825 u124 124),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3337,Z7116,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,Z7168,(R u65 Z24 65)⟩,⟨Z1096,Z4634,(R (R Z7795 u64 64) u94 94),Z1096⟩,⟨Z1859,Z5481,Z1859,Z1859⟩,⟨(R u49 Z2588 49),(R Z5847 u124 124),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3756,Z7429,(R u78 (R u70 Z281 70) 78)⟩,⟨(R u8 Z1213 8),Z5221,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2025,Z5561,Z2025,Z2025⟩,⟨Z2770,Z6354,Z2770,Z2770⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4216,(R Z7563 u64 64),(R (R u76 Z612 76) u80 80)⟩,⟨Z1388,Z5309,Z1388,Z1388⟩,⟨(R u43 Z2222 43),(R Z5703 u126 126),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2876,(R Z6698 u64 64),Z2876,Z2876⟩⟩,⟨⟨Z990,Z4418,Z7674,Z990⟩,⟨(R u95 Z1613 95),Z5404,(R u95 Z1613 95),(R u95 Z1613 95)⟩,⟨(R u109 Z2356 109),Z5774,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 Z3117 45),(R Z6854 u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3574,Z7228,(R u65 Z63 65)⟩,⟨(R u70 Z1131 70),(R Z4682 u124 124),(R Z7839 u64 64),(R u70 Z1131 70)⟩,⟨Z1881,(R Z5497 u126 126),Z1881,Z1881⟩,⟨Z2646,(R Z5864 u126 126),Z2646,Z2646⟩⟩,⟨⟨Z346,Z3800,(R Z7454 u94 94),Z346⟩,⟨Z1245,(R Z5256 u126 126),Z1245,Z1245⟩,⟨(R u8 Z2056 8),Z5580,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2797,(R Z6448 u64 64),Z2797,Z2797⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4258,Z7592,(R u78 (R u70 Z702 70) 78)⟩,⟨Z1422,Z5328,Z1422,Z1422⟩,⟨(R u107 Z2239 107),(R Z5722 u124 124),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2892,Z6779,Z2892,Z2892⟩⟩,⟨⟨Z1006,Z4514,Z7694,Z1006⟩,⟨(R u16 Z1642 16),Z5421,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2478,Z5790,Z2478,Z2478⟩,⟨(R Z3232 u64 64),Z6881,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3633,(R Z7259 u94 94),(R u1 Z104 1)⟩,⟨Z1167,Z4718,Z1167,Z1167⟩,⟨(R u109 Z1931 109),Z5528,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2675 u124 124),(R Z5994 u94 94),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z3854,Z7483,(R u8 (R Z376 u6 6) 8)⟩,⟨Z1306,(R Z5274 u124 124),Z1306,Z1306⟩,⟨Z2078,Z5666,Z2078,Z2078⟩,⟨Z2832,(R Z6490 u64 64),Z2832,Z2832⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4334,Z7619,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u95 Z1503 95),Z5368,(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u45 Z2299 45),Z5742,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u26 Z2962 26),(R Z6805 u64 64),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z1028,Z4562,(R Z7739 u94 94),Z1028⟩,⟨Z1769,Z5449,Z1769,Z1769⟩,⟨(R u113 Z2513 113),(R Z5811 u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3310,Z7095,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3683,Z7406,(R u76 Z181 76)⟩,⟨(R u95 Z1189 95),Z5204,(R u95 Z1189 95),(R u95 Z1189 95)⟩,⟨Z1981,Z5544,Z1981,Z1981⟩,⟨(R u113 Z2719 113),Z6296,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z3880,Z7520,(R u107 (R u76 Z542 76) 107)⟩,⟨(R u26 Z1323 26),Z5292,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5685 u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2853,(R Z6590 u94 94),Z2853,Z2853⟩⟩,⟨⟨Z957,Z4366,Z7648,Z957⟩,⟨Z1534,Z5385,Z1534,Z1534⟩,⟨(R u109 Z2320 109),(R Z5758 u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3042 107),(R Z6828 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z1064,Z4592,(R Z7779 u94 94),Z1064⟩,⟨(R u107 Z1819 107),Z5465,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2530 49),(R Z5829 u124 124),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3395,(R Z7136 u64 64),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3517,Z7191,(R u65 Z28 65)⟩,⟨Z1102,(R Z4644 u126 126),(R Z7822 u64 64),Z1102⟩,⟨Z1866,(R Z5485 u124 124),Z1866,Z1866⟩,⟨(R u113 Z2603 113),(R Z5852 u126 126),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3761,(R Z7433 u64 64),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u8 Z1220 8),Z5231,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2043,Z5566,Z2043,Z2043⟩,⟨Z2779,Z6402,Z2779,Z2779⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4228,Z7568,(R (R u76 Z616 76) u80 80)⟩,⟨Z1395,Z5315,Z1395,Z1395⟩,⟨(R u107 Z2226 107),Z5708,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2880,Z6733,Z2880,Z2880⟩⟩,⟨⟨Z994,Z4476,Z7678,Z994⟩,⟨(R u95 Z1617 95),Z5408,(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5778,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u109 Z3147 109),Z6867,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3589,Z7236,(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1140 70),Z4692,Z7844,(R u70 Z1140 70)⟩,⟨Z1885,(R Z5501 u126 126),Z1885,Z1885⟩,⟨Z2650,(R Z5868 u126 126),Z2650,Z2650⟩⟩,⟨⟨(R Z350 u72 72),Z3816,(R Z7458 u94 94),(R Z350 u72 72)⟩,⟨(R Z1252 u72 72),Z5262,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2060,(R (R Z5584 u124 124) u126 126),Z2060,Z2060⟩,⟨Z2810,(R Z6458 u94 94),Z2810,Z2810⟩⟩,⟨⟨(R Z750 u31 31),Z4294,(R Z7598 u94 94),(R Z750 u31 31)⟩,⟨Z1431,(R Z5337 u124 124),Z1431,Z1431⟩,⟨(R u43 Z2243 43),Z5726,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2924 113),(R Z6784 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z1016,Z4532,(R Z7702 u94 94),Z1016⟩,⟨(R u95 Z1660 95),Z5425,(R u95 Z1660 95),(R u95 Z1660 95)⟩,⟨(R Z2485 u80 80),(R Z5794 u126 126),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨(R Z3237 u31 31),Z7041,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3652,(R Z7263 u94 94),(R u65 Z125 65)⟩,⟨Z1177,(R Z4728 u124 124),Z1177,Z1177⟩,⟨Z1955,Z5532,Z1955,Z1955⟩,⟨(R Z2679 u124 124),(R Z6026 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z455,Z3861,(R Z7488 u64 64),Z455⟩,⟨(R u26 Z1311 26),Z5279,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2086,(R Z5670 u126 126),Z2086,Z2086⟩,⟨Z2836,Z6550,Z2836,Z2836⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4342,Z7627,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u95 Z1507 95),Z5372,(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u45 Z2307 45),Z5746,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z6811,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z1032,Z4570,(R Z7758 u64 64),Z1032⟩,⟨Z1773,Z5453,Z1773,Z1773⟩,⟨(R u113 Z2517 113),(R Z5815 u124 124),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3314 u126 126),Z7103,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3708,(R Z7414 u94 94),(R Z190 u72 72)⟩,⟨Z1193,Z5208,Z1193,Z1193⟩,⟨(R u70 Z1987 70),(R Z5548 u124 124),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2731,Z6304,Z2731,Z2731⟩⟩,⟨⟨(R u107 Z551 107),Z3884,Z7529,(R u107 Z551 107)⟩,⟨(R u26 Z1327 26),(R Z5296 u126 126),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2175,Z5689,Z2175,Z2175⟩,⟨(R Z2864 u64 64),(R (R Z6599 u64 64) u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z967,Z4392,(R Z7654 u94 94),Z967⟩,⟨(R u95 Z1601 95),Z5390,(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨(R u109 Z2324 109),Z5762,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3054,Z6841,Z3054,Z3054⟩⟩,⟨⟨Z1070,Z4604,(R Z7783 u94 94),Z1070⟩,⟨Z1837,Z5469,Z1837,Z1837⟩,⟨(R u113 Z2551 113),(R Z5833 u126 126),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3462,(R Z7141 u94 94),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3469,Z7158,(R u1 Z11 1)⟩,⟨Z1083,(R Z4616 u126 126),(R Z7788 u94 94),Z1083⟩,⟨Z1849,Z5474,Z1849,Z1849⟩,⟨(R u113 Z2556 113),Z5838,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3716,Z7421,(R u70 (R u65 Z225 65) 70)⟩,⟨(R u8 Z1204 8),Z5214,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2006,Z5553,Z2006,Z2006⟩,⟨Z2754,Z6332,Z2754,Z2754⟩⟩,⟨⟨(R u76 Z593 76),Z4194,(R Z7535 u94 94),(R u76 Z593 76)⟩,⟨Z1369,Z5302,Z1369,Z1369⟩,⟨Z2201,(R Z5696 u126 126),Z2201,Z2201⟩,⟨Z2869,Z6654,Z2869,Z2869⟩⟩,⟨⟨Z981,Z4402,(R (R Z7659 u64 64) u94 94),Z981⟩,⟨(R u95 Z1606 95),(R Z5395 u126 126),(R u95 Z1606 95),(R u95 Z1606 95)⟩,⟨Z2329,Z5767,Z2329,Z2329⟩,⟨(R Z3075 u64 64),Z6846,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3540,Z7203,(R u1 Z37 1)⟩,⟨Z1113,Z4660,Z7830,Z1113⟩,⟨Z1874,Z5490,Z1874,Z1874⟩,⟨(R u113 Z2616 113),(R Z5857 u124 124),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3767,(R Z7443 u64 64),(R u8 Z310 8)⟩,⟨Z1231,Z5249,Z1231,Z1231⟩,⟨Z2049,Z5573,Z2049,Z2049⟩,⟨(R Z2785 u126 126),(R Z6416 u94 94),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4240,Z7574,(R u109 (R u78 Z648 78) 109)⟩,⟨(R u95 Z1404 95),Z5320,(R u95 Z1404 95),(R u95 Z1404 95)⟩,⟨(R u107 Z2232 107),Z5713,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2885,Z6742,Z2885,Z2885⟩⟩,⟨⟨Z999,Z4496,Z7683,Z999⟩,⟨(R u95 Z1622 95),(R Z5413 u126 126),(R u95 Z1622 95),(R u95 Z1622 95)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5783 u124 124),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3176,Z6872,Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z88,Z3614,Z7246,Z88⟩,⟨Z1152,(R Z4704 u126 126),(R Z7850 u64 64),Z1152⟩,⟨Z1890,(R (R Z5506 u124 124) u126 126),Z1890,Z1890⟩,⟨Z2660,Z5972,Z2660,Z2660⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3825,Z7474,(R u16 (R u8 Z361 8) 16)⟩,⟨(R u26 Z1261 26),Z5267,(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R u8 Z2065 8),Z5658,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2816,Z6474,Z2816,Z2816⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z4304 u124 124),(R Z7603 u94 94),(R u16 (R u8 Z786 8) 16)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5358,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2250 43),Z5731,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2942,(R Z6792 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z1021,(R Z4546 u126 126),Z7730,Z1021⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5430,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2506 113),(R Z5804 u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u95 Z3244 95),Z7076,(R u95 Z3244 95),(R u95 Z3244 95)⟩⟩⟩,⟨⟨⟨Z139,Z3671,(R Z7286 u64 64),Z139⟩,⟨(R u95 Z1182 95),Z5197,(R u95 Z1182 95),(R u95 Z1182 95)⟩,⟨(R Z1967 u6 6),Z5537,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u49 Z2694 49),Z6130,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 Z492 78),Z3873,Z7501,(R u78 Z492 78)⟩,⟨(R u26 Z1316 26),Z5284,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R Z2098 u72 72),(R Z5677 u124 124),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2841,(R Z6578 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R Z930 u90 90),Z4352,Z7633,(R Z930 u90 90)⟩,⟨Z1521,Z5377,Z1521,Z1521⟩,⟨(R u45 Z2312 45),(R Z5751 u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3005 43),Z6819,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z1037,(R Z4580 u124 124),Z7764,Z1037⟩,⟨Z1780,Z5458,Z1780,Z1780⟩,⟨(R u49 Z2523 49),(R Z5821 u126 126),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3321,Z7111,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,Z7164,(R u65 Z21 65)⟩,⟨Z1093,Z4628,(R Z7792 u94 94),Z1093⟩,⟨Z1856,(R Z5478 u124 124),Z1856,Z1856⟩,⟨(R u49 Z2576 49),Z5843,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3733,(R Z7425 u94 94),(R u65 Z233 65)⟩,⟨(R u8 Z1209 8),Z5218,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2020,(R Z5557 u126 126),Z2020,Z2020⟩,⟨Z2760,(R Z6346 u64 64),Z2760,Z2760⟩⟩,⟨⟨(R u76 Z606 76),Z4208,(R Z7551 u64 64),(R u76 Z606 76)⟩,⟨(R Z1383 u31 31),Z5306,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u43 Z2212 43),(R Z5700 u126 126),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2873,(R Z6688 u64 64),Z2873,Z2873⟩⟩,⟨⟨Z986,Z4408,Z7671,Z986⟩,⟨(R u95 Z1610 95),(R Z5400 u124 124),(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R u45 Z2334 45),(R Z5771 u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 Z3108 45),(R Z6851 u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3563,Z7225,(R u1 Z44 1)⟩,⟨Z1125,Z4676,Z7834,Z1125⟩,⟨Z1878,Z5494,Z1878,Z1878⟩,⟨Z2633,(R Z5861 u124 124),Z2633,Z2633⟩⟩,⟨⟨Z343,Z3794,Z7450,Z343⟩,⟨Z1238,Z5253,Z1238,Z1238⟩,⟨(R u8 Z2053 8),Z5577,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2794,Z6436,Z2794,Z2794⟩⟩,⟨⟨(R u109 Z657 109),Z4252,Z7578,(R u109 Z657 109)⟩,⟨(R u26 Z1415 26),(R Z5324 u124 124),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2236 107),Z5717,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2889,(R Z6755 u94 94),Z2889,Z2889⟩⟩,⟨⟨Z1003,(R Z4504 u124 124),(R Z7688 u94 94),Z1003⟩,⟨Z1636,(R Z5417 u126 126),Z1636,Z1636⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5787 u124 124),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3182 u64 64),(R Z6877 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3619,Z7255,(R u1 Z92 1)⟩,⟨Z1160,(R Z4712 u124 124),Z1160,Z1160⟩,⟨(R u109 Z1924 109),Z5522,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2667,Z5984,Z2667,Z2667⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3830,Z7479,(R u16 (R u8 Z371 8) 16)⟩,⟨(R Z1302 u90 90),Z5271,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u8 Z2069 8),Z5663,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2821,Z6482,Z2821,Z2821⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4324,Z7614,(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1488 u31 31),Z5362,(R Z1488 u31 31),(R Z1488 u31 31)⟩,⟨(R u107 Z2273 107),Z5739,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u26 Z2956 26),Z6800,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨Z1025,Z4556,(R Z7736 u94 94),Z1025⟩,⟨Z1755,Z5446,Z1755,Z1755⟩,⟨(R u113 Z2510 113),(R Z5808 u124 124),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3298,(R Z7086 u94 94),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3677,Z7399,(R u76 Z175 76)⟩,⟨Z1186,Z5201,Z1186,Z1186⟩,⟨(R u70 Z1976 70),Z5541,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u113 Z2713 113),Z6156,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3877,Z7509,(R u78 Z503 78)⟩,⟨(R u26 Z1320 26),(R Z5289 u124 124),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5682,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2847,(R Z6586 u94 94),Z2847,Z2847⟩⟩,⟨⟨(R Z934 u90 90),(R Z4360 u124 124),(R Z7643 u94 94),(R Z934 u90 90)⟩,⟨Z1528,Z5381,Z1528,Z1528⟩,⟨(R u109 Z2316 109),Z5755,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u43 Z3018 43),Z6824,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z1041,Z4586,(R Z7776 u94 94),Z1041⟩,⟨(R u43 Z1789 43),(R Z5462 u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2527 49),(R Z5826 u126 126),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3351,(R Z7117 u64 64),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,Z7170,(R u65 Z25 65)⟩,⟨Z1097,Z4636,(R (R Z7796 u64 64) u94 94),Z1097⟩,⟨Z1862,Z5482,Z1862,Z1862⟩,⟨(R u49 Z2590 49),(R Z5848 u126 126),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3758,Z7430,(R u78 (R u70 Z282 70) 78)⟩,⟨(R u8 Z1215 8),Z5224,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2026,(R Z5563 u124 124),Z2026,Z2026⟩,⟨Z2772,Z6356,Z2772,Z2772⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4218,Z7564,(R (R u76 Z613 76) u80 80)⟩,⟨(R u95 Z1391 95),(R (R Z5310 u124 124) u126 126),(R u95 Z1391 95),(R u95 Z1391 95)⟩,⟨(R u43 Z2223 43),Z5704,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2877,(R Z6700 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z991,Z4420,Z7675,Z991⟩,⟨(R u95 Z1614 95),(R Z5405 u124 124),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R u109 Z2357 109),Z5775,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 Z3121 45),(R (R Z6855 u64 64) u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3575,(R Z7229 u94 94),(R u65 Z64 65)⟩,⟨(R u70 Z1133 70),(R Z4684 u124 124),(R Z7841 u64 64),(R u70 Z1133 70)⟩,⟨Z1882,Z5498,Z1882,Z1882⟩,⟨Z2647,Z5865,Z2647,Z2647⟩⟩,⟨⟨(R Z347 u72 72),Z3810,(R Z7455 u94 94),(R Z347 u72 72)⟩,⟨(R Z1248 u72 72),Z5257,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2057,(R Z5581 u124 124),Z2057,Z2057⟩,⟨Z2807,Z6450,Z2807,Z2807⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4274,Z7593,(R u78 (R u70 Z715 70) 78)⟩,⟨(R u26 Z1424 26),Z5330,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2240 107),(R Z5723 u126 126),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2893,Z6780,Z2893,Z2893⟩⟩,⟨⟨Z1007,Z4516,Z7695,Z1007⟩,⟨(R (R Z1647 u31 31) u64 64),Z5422,(R (R Z1647 u31 31) u64 64),(R (R Z1647 u31 31) u64 64)⟩,⟨Z2482,Z5791,Z2482,Z2482⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z6882 u64 64),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,(R Z7260 u94 94),(R u65 Z115 65)⟩,⟨(R Z1173 u31 31),Z4720,(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z1939,(R Z5529 u124 124),Z1939,Z1939⟩,⟨(R Z2676 u124 124),(R Z5996 u94 94),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u1 Z414 1),Z3858,Z7484,(R u1 Z414 1)⟩,⟨(R u26 Z1308 26),(R Z5275 u126 126),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2080,Z5667,Z2080,Z2080⟩,⟨Z2833,(R Z6492 u64 64),Z2833,Z2833⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4336,(R Z7622 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u95 Z1504 95),Z5369,(R u95 Z1504 95),(R u95 Z1504 95)⟩,⟨(R u45 Z2300 45),Z5743,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u26 Z2965 26),Z6806,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z1029,Z4564,(R (R Z7740 u64 64) u94 94),Z1029⟩,⟨Z1770,Z5450,Z1770,Z1770⟩,⟨(R u113 Z2514 113),(R Z5812 u126 126),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z7098 u94 94),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3684,(R Z7410 u64 64),(R u76 Z182 76)⟩,⟨Z1190,(R Z5205 u124 124),Z1190,Z1190⟩,⟨(R u70 Z1982 70),Z5545,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u113 Z2720 113),Z6298,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z3881,(R Z7522 u94 94),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u26 Z1324 26),Z5293,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5686,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2856,(R Z6594 u94 94),Z2856,Z2856⟩⟩,⟨⟨Z958,Z4368,Z7650,Z958⟩,⟨(R u26 Z1537 26),(R Z5387 u124 124),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u109 Z2321 109),(R Z5759 u126 126),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3044 107),Z6829,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z1065,Z4596,(R Z7780 u94 94),Z1065⟩,⟨(R u107 Z1827 107),Z5466,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2532 49),(R Z5830 u126 126),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3399,(R Z7138 u94 94),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3519,Z7192,(R u65 Z29 65)⟩,⟨Z1104,Z4646,Z7823,Z1104⟩,⟨Z1867,(R Z5486 u126 126),Z1867,Z1867⟩,⟨(R u113 Z2604 113),Z5853,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3762,Z7434,(R (R u70 Z296 70) u72 72)⟩,⟨(R u8 Z1221 8),(R Z5232 u124 124),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2044,Z5567,Z2044,Z2044⟩,⟨(R Z2781 u126 126),Z6404,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4232,(R Z7569 u94 94),(R (R u76 Z617 76) u80 80)⟩,⟨(R u95 Z1397 95),Z5316,(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨(R u107 Z2227 107),Z5709,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2881,Z6736,Z2881,Z2881⟩⟩,⟨⟨Z995,Z4480,Z7679,Z995⟩,⟨(R u95 Z1618 95),(R Z5409 u124 124),(R u95 Z1618 95),(R u95 Z1618 95)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5779,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u109 Z3150 109),(R Z6868 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3591,(R Z7237 u64 64),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1143 u94 94),Z4696,(R Z7845 u64 64),(R Z1143 u94 94)⟩,⟨Z1886,Z5502,Z1886,Z1886⟩,⟨Z2651,(R (R Z5869 u124 124) u126 126),Z2651,Z2651⟩⟩,⟨⟨(R Z351 u72 72),Z3817,(R Z7459 u94 94),(R Z351 u72 72)⟩,⟨(R Z1253 u72 72),Z5263,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2061,(R Z5585 u124 124),Z2061,Z2061⟩,⟨Z2811,(R Z6460 u94 94),Z2811,Z2811⟩⟩,⟨⟨(R u95 Z764 95),Z4296,(R Z7599 u94 94),(R u95 Z764 95)⟩,⟨Z1444,Z5339,Z1444,Z1444⟩,⟨(R u43 Z2244 43),Z5727,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u113 Z2928 113),Z6786,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z1017,Z4534,(R Z7703 u94 94),Z1017⟩,⟨(R (R Z1677 u80 80) u94 94),Z5426,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R Z2486 u80 80),Z5795,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3238,(R Z7044 u94 94),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3653,(R (R Z7264 u64 64) u94 94),(R u65 Z126 65)⟩,⟨Z1178,(R Z4732 u126 126),Z1178,Z1178⟩,⟨Z1960,Z5533,Z1960,Z1960⟩,⟨(R Z2680 u124 124),(R Z6028 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z459,Z3862,Z7489,Z459⟩,⟨(R u26 Z1312 26),Z5280,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2087,Z5671,Z2087,Z2087⟩,⟨Z2837,Z6552,Z2837,Z2837⟩⟩,⟨⟨(R u26 Z894 26),Z4344,Z7628,(R u26 Z894 26)⟩,⟨Z1509,Z5373,Z1509,Z1509⟩,⟨(R u45 Z2308 45),(R Z5747 u124 124),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R Z2996 u90 90) u124 124),Z6812,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z1033,Z4572,Z7759,Z1033⟩,⟨Z1774,Z5454,Z1774,Z1774⟩,⟨(R u113 Z2518 113),(R Z5816 u126 126),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3315 u124 124),Z7105,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3710,Z7417,(R u1 Z206 1)⟩,⟨(R u95 Z1194 95),Z5210,(R u95 Z1194 95),(R u95 Z1194 95)⟩,⟨(R u70 Z1988 70),(R Z5549 u126 126),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2734,Z6312,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z554 107),Z3885,(R Z7530 u64 64),(R u107 Z554 107)⟩,⟨(R u26 Z1330 26),Z5298,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2176,(R Z5691 u126 126),Z2176,Z2176⟩,⟨(R Z2865 u64 64),(R (R Z6600 u64 64) u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z968,Z4396,(R Z7655 u94 94),Z968⟩,⟨(R u95 Z1602 95),Z5391,(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R u109 Z2325 109),Z5763,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3061,Z6842,Z3061,Z3061⟩⟩,⟨⟨Z1071,Z4606,(R Z7784 u94 94),Z1071⟩,⟨Z1840,(R Z5470 u124 124),Z1840,Z1840⟩,⟨(R u113 Z2552 113),Z5834,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3463,(R Z7142 u94 94),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3488,Z7159,(R u1 Z18 1)⟩,⟨Z1089,Z4620,(R Z7789 u94 94),Z1089⟩,⟨Z1850,Z5475,Z1850,Z1850⟩,⟨(R u113 Z2557 113),Z5839,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3718,(R Z7422 u64 64),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1206,Z5215,Z1206,Z1206⟩,⟨Z2012,Z5554,Z2012,Z2012⟩,⟨Z2756,Z6334,Z2756,Z2756⟩⟩,⟨⟨(R u76 Z594 76),Z4196,(R Z7536 u94 94),(R u76 Z594 76)⟩,⟨Z1374,Z5303,Z1374,Z1374⟩,⟨Z2202,Z5697,Z2202,Z2202⟩,⟨Z2870,Z6656,Z2870,Z2870⟩⟩,⟨⟨Z983,Z4403,Z7667,Z983⟩,⟨(R u95 Z1607 95),Z5396,(R u95 Z1607 95),(R u95 Z1607 95)⟩,⟨(R u45 Z2330 45),Z5768,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3077 u64 64),(R Z6847 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3545,(R Z7206 u94 94),(R u1 Z38 1)⟩,⟨(R Z1119 u6 6),(R Z4664 u124 124),(R Z7831 u64 64),(R Z1119 u6 6)⟩,⟨Z1875,(R Z5491 u124 124),Z1875,Z1875⟩,⟨(R u113 Z2617 113),(R Z5858 u126 126),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z340,Z3769,(R Z7444 u94 94),Z340⟩,⟨Z1232,Z5250,Z1232,Z1232⟩,⟨Z2050,(R Z5574 u124 124),Z2050,Z2050⟩,⟨(R Z2786 u126 126),Z6422,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4244 u124 124),Z7575,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1410,Z5321,Z1410,Z1410⟩,⟨(R u107 Z2233 107),(R Z5714 u124 124),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2886,Z6746,Z2886,Z2886⟩⟩,⟨⟨Z1000,Z4498,(R Z7684 u64 64),Z1000⟩,⟨(R u95 Z1623 95),Z5414,(R u95 Z1623 95),(R u95 Z1623 95)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5784 u126 126),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3179 u64 64),(R Z6873 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,(R Z7247 u64 64),(R u1 Z89 1)⟩,⟨Z1154,Z4706,(R Z7851 u64 64),Z1154⟩,⟨(R u45 Z1892 45),(R Z5507 u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2661,Z5976,Z2661,Z2661⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3826,Z7475,(R u16 (R u8 Z362 8) 16)⟩,⟨Z1293,Z5268,Z1293,Z1293⟩,⟨Z2066,Z5659,Z2066,Z2066⟩,⟨Z2817,Z6476,Z2817,Z2817⟩⟩,⟨⟨(R u16 Z787 16),Z4314,(R (R Z7604 u64 64) u94 94),(R u16 Z787 16)⟩,⟨Z1466,Z5359,Z1466,Z1466⟩,⟨(R u107 Z2269 107),(R Z5735 u124 124),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2946,Z6794,Z2946,Z2946⟩⟩,⟨⟨Z1022,(R Z4548 u126 126),(R Z7732 u64 64),Z1022⟩,⟨Z1731,Z5443,Z1731,Z1731⟩,⟨(R u113 Z2507 113),(R Z5805 u126 126),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u95 Z3246 95),Z7078,(R u95 Z3246 95),(R u95 Z3246 95)⟩⟩⟩,⟨⟨⟨Z141,Z3672,Z7288,Z141⟩,⟨(R u95 Z1183 95),Z5198,(R u95 Z1183 95),(R u95 Z1183 95)⟩,⟨(R Z1969 u6 6),Z5538,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u49 Z2700 49),Z6132,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z3874,Z7502,(R u78 (R u76 Z496 76) 78)⟩,⟨(R u26 Z1317 26),Z5286,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R Z2099 u72 72),(R Z5678 u126 126),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2843,(R Z6580 u94 94),Z2843,Z2843⟩⟩,⟨⟨(R Z931 u90 90),Z4354,(R Z7634 u94 94),(R Z931 u90 90)⟩,⟨Z1523,Z5378,Z1523,Z1523⟩,⟨(R u109 Z2313 109),(R Z5752 u126 126),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u43 Z3009 43),(R Z6820 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z1038,(R Z4582 u126 126),(R Z7765 u64 64),Z1038⟩,⟨Z1781,Z5459,Z1781,Z1781⟩,⟨(R u49 Z2524 49),Z5823,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3322,Z7112,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,Z7165,(R u65 Z22 65)⟩,⟨Z1094,Z4630,(R (R Z7793 u64 64) u94 94),Z1094⟩,⟨Z1857,(R Z5479 u126 126),Z1857,Z1857⟩,⟨(R u49 Z2577 49),(R Z5844 u124 124),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3735,Z7427,(R u65 Z237 65)⟩,⟨Z1210,(R Z5219 u124 124),Z1210,Z1210⟩,⟨Z2021,Z5558,Z2021,Z2021⟩,⟨Z2763,(R Z6348 u64 64),Z2763,Z2763⟩⟩,⟨⟨(R u76 Z607 76),Z4212,(R Z7556 u64 64),(R u76 Z607 76)⟩,⟨(R Z1385 u31 31),(R Z5307 u124 124),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u43 Z2213 43),Z5701,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2874,Z6694,Z2874,Z2874⟩⟩,⟨⟨Z988,(R Z4412 u124 124),(R Z7672 u64 64),Z988⟩,⟨(R u95 Z1611 95),(R Z5401 u126 126),(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u45 Z2335 45),(R Z5772 u126 126),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3111 45),(R Z6852 u94 94),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3569,(R Z7226 u64 64),(R u1 Z45 1)⟩,⟨(R u70 Z1127 70),Z4678,(R Z7836 u64 64),(R u70 Z1127 70)⟩,⟨Z1879,Z5495,Z1879,Z1879⟩,⟨Z2639,(R Z5862 u126 126),Z2639,Z2639⟩⟩,⟨⟨Z344,Z3795,Z7451,Z344⟩,⟨Z1240,Z5254,Z1240,Z1240⟩,⟨Z2054,(R Z5578 u124 124),Z2054,Z2054⟩,⟨Z2795,Z6442,Z2795,Z2795⟩⟩,⟨⟨(R u109 Z659 109),Z4254,Z7586,(R u109 Z659 109)⟩,⟨(R u26 Z1417 26),(R Z5325 u126 126),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u107 Z2237 107),Z5719,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2890,Z6758,Z2890,Z2890⟩⟩,⟨⟨Z1004,(R Z4506 u126 126),Z7692,Z1004⟩,⟨(R u16 Z1637 16),Z5419,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2435,(R Z5788 u126 126),Z2435,Z2435⟩,⟨(R Z3184 u64 64),Z6879,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3620,(R Z7256 u64 64),(R u1 Z100 1)⟩,⟨Z1161,(R Z4714 u126 126),Z1161,Z1161⟩,⟨(R u109 Z1925 109),Z5526,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2670,Z5990,Z2670,Z2670⟩⟩,⟨⟨(R u8 Z372 8),Z3831,Z7481,(R u8 Z372 8)⟩,⟨(R Z1304 u90 90),Z5272,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2076,Z5664,Z2076,Z2076⟩,⟨Z2822,Z6486,Z2822,Z2822⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4330,(R Z7617 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1489 u31 31),Z5363,(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z5740 u124 124),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z2958,Z6801,Z2958,Z2958⟩⟩,⟨⟨Z1026,Z4558,(R Z7737 u94 94),Z1026⟩,⟨Z1756,Z5447,Z1756,Z1756⟩,⟨(R u113 Z2511 113),(R Z5809 u126 126),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3299,Z7089,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3680,Z7401,(R u76 Z176 76)⟩,⟨Z1187,Z5202,Z1187,Z1187⟩,⟨(R u70 Z1979 70),Z5542,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u113 Z2714 113),Z6182,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z512,Z3878,Z7510,Z512⟩,⟨(R u26 Z1321 26),(R Z5290 u126 126),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5683,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2850,(R Z6587 u94 94),Z2850,Z2850⟩⟩,⟨⟨Z936,(R Z4362 u126 126),Z7646,Z936⟩,⟨(R u26 Z1530 26),Z5382,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2317 109),Z5756,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3037 107),Z6825,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z1042,Z4587,(R Z7777 u94 94),Z1042⟩,⟨(R u107 Z1815 107),Z5463,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2528 49),Z5827,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3357,Z7126,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3505,(R Z7172 u64 64),(R u65 Z26 65)⟩,⟨Z1099,(R Z4640 u124 124),Z7819,Z1099⟩,⟨Z1863,Z5483,Z1863,Z1863⟩,⟨(R u49 Z2591 49),Z5849,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3759,Z7431,(R u78 (R u70 Z290 70) 78)⟩,⟨(R u8 Z1217 8),Z5225,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2029,(R Z5564 u126 126),Z2029,Z2029⟩,⟨Z2773,(R Z6366 u94 94),Z2773,Z2773⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4220,(R Z7566 u64 64),(R (R u76 Z614 76) u80 80)⟩,⟨(R u95 Z1393 95),(R Z5311 u124 124),(R u95 Z1393 95),(R u95 Z1393 95)⟩,⟨(R u43 Z2224 43),(R (R Z5705 u124 124) u126 126),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2878,(R Z6710 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z992,Z4472,Z7676,Z992⟩,⟨(R u95 Z1615 95),(R Z5406 u126 126),(R u95 Z1615 95),(R u95 Z1615 95)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z5776 u124 124),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u109 Z3143 109),Z6863,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3578,Z7232,(R u65 Z65 65)⟩,⟨Z1134,(R Z4686 u126 126),(R Z7842 u64 64),Z1134⟩,⟨Z1883,Z5499,Z1883,Z1883⟩,⟨Z2648,(R (R Z5866 u124 124) u126 126),Z2648,Z2648⟩⟩,⟨⟨(R Z348 u72 72),Z3811,(R Z7456 u94 94),(R Z348 u72 72)⟩,⟨(R Z1250 u72 72),Z5258,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u8 Z2058 8),(R Z5582 u126 126),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2808,Z6454,Z2808,Z2808⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4280,Z7595,(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R u26 Z1426 26),Z5332,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u107 Z2241 107),Z5724,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2916,Z6781,Z2916,Z2916⟩⟩,⟨⟨Z1008,Z4520,(R Z7696 u64 64),Z1008⟩,⟨(R u95 Z1656 95),Z5423,(R u95 Z1656 95),(R u95 Z1656 95)⟩,⟨(R Z2483 u80 80),Z5792,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z6883 u64 64),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,(R Z7261 u94 94),(R u65 Z117 65)⟩,⟨Z1175,(R (R Z4722 u124 124) u126 126),Z1175,Z1175⟩,⟨Z1943,(R Z5530 u126 126),Z1943,Z1943⟩,⟨Z2677,Z6014,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z440 65),Z3859,(R Z7485 u64 64),(R u65 Z440 65)⟩,⟨(R u26 Z1309 26),Z5276,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2081,Z5668,Z2081,Z2081⟩,⟨Z2834,Z6526,Z2834,Z2834⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4338,Z7623,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u95 Z1505 95),(R Z5370 u124 124),(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨(R u45 Z2301 45),(R Z5744 u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z2993 u124 124) u126 126),Z6808,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z1030,Z4566,Z7752,Z1030⟩,⟨Z1771,(R Z5451 u124 124),Z1771,Z1771⟩,⟨(R u113 Z2515 113),Z5813,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R Z3312 u124 124) u126 126),Z7100,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z183,Z3686,Z7411,Z183⟩,⟨(R u95 Z1191 95),(R Z5206 u126 126),(R u95 Z1191 95),(R u95 Z1191 95)⟩,⟨(R u70 Z1984 70),Z5546,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u113 Z2725 113),Z6300,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z3882,Z7526,(R u107 (R u76 Z547 76) 107)⟩,⟨(R u26 Z1325 26),Z5294,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2155,Z5687,Z2155,Z2155⟩,⟨Z2859,(R (R Z6597 u64 64) u94 94),Z2859,Z2859⟩⟩,⟨⟨Z959,Z4384,(R Z7651 u64 64),Z959⟩,⟨(R u95 Z1599 95),(R Z5388 u126 126),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R u109 Z2322 109),Z5760,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3045 107),Z6833,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z1067,Z4598,(R (R Z7781 u64 64) u94 94),Z1067⟩,⟨(R u107 Z1828 107),Z5467,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2549 113),Z5831,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3412,(R Z7139 u94 94),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3521,(R Z7193 u94 94),(R u65 Z30 65)⟩,⟨Z1106,Z4648,Z7825,Z1106⟩,⟨Z1869,Z5487,Z1869,Z1869⟩,⟨(R u113 Z2605 113),(R Z5854 u124 124),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z300,Z3763,(R Z7435 u94 94),Z300⟩,⟨Z1223,(R Z5233 u126 126),Z1223,Z1223⟩,⟨Z2046,(R Z5569 u124 124),Z2046,Z2046⟩,⟨(R Z2782 u126 126),Z6406,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z618,Z4234,Z7571,Z618⟩,⟨(R u95 Z1398 95),Z5317,(R u95 Z1398 95),(R u95 Z1398 95)⟩,⟨(R u107 Z2228 107),Z5710,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2882,Z6738,Z2882,Z2882⟩⟩,⟨⟨Z996,Z4482,Z7680,Z996⟩,⟨(R u95 Z1619 95),(R Z5410 u126 126),(R u95 Z1619 95),(R u95 Z1619 95)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5780 u124 124),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3151 109),Z6869,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3593,Z7238,(R u65 Z69 65)⟩,⟨Z1148,(R Z4698 u124 124),Z7846,Z1148⟩,⟨Z1887,(R Z5503 u124 124),Z1887,Z1887⟩,⟨Z2652,(R Z5870 u124 124),Z2652,Z2652⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3818,(R (R Z7460 u64 64) u94 94),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1254,Z5264,Z1254,Z1254⟩,⟨(R u8 Z2062 8),(R Z5586 u126 126),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2812,Z6466,Z2812,Z2812⟩⟩,⟨⟨(R u95 Z767 95),Z4298,(R Z7600 u94 94),(R u95 Z767 95)⟩,⟨(R u76 Z1445 76),Z5352,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u43 Z2245 43),Z5728,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u113 Z2930 113),Z6787,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z1018,Z4536,(R (R Z7704 u64 64) u94 94),Z1018⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5427,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2490 49),Z5798,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3239,Z7069,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3654,Z7276,(R u65 Z127 65)⟩,⟨(R u95 Z1179 95),Z5193,(R u95 Z1179 95),(R u95 Z1179 95)⟩,⟨Z1964,Z5534,Z1964,Z1964⟩,⟨Z2681,Z6112,Z2681,Z2681⟩⟩,⟨⟨(R u26 Z469 26),Z3863,Z7491,(R u26 Z469 26)⟩,⟨(R u26 Z1313 26),Z5281,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2089,Z5674,Z2089,Z2089⟩,⟨Z2838,Z6554,Z2838,Z2838⟩⟩,⟨⟨Z906,Z4346,(R Z7629 u64 64),Z906⟩,⟨Z1510,Z5374,Z1510,Z1510⟩,⟨(R u45 Z2309 45),(R Z5748 u126 126),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z2997 u90 90) u126 126),Z6813,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z1034,Z4574,Z7761,Z1034⟩,⟨Z1775,Z5455,Z1775,Z1775⟩,⟨(R u113 Z2519 113),Z5817,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7107,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3712,Z7418,(R u1 Z211 1)⟩,⟨Z1197,Z5211,Z1197,Z1197⟩,⟨(R u70 Z1989 70),Z5550,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2748,(R Z6314 u94 94),Z2748,Z2748⟩⟩,⟨⟨(R u107 Z556 107),Z3886,(R Z7532 u94 94),(R u107 Z556 107)⟩,⟨Z1360,Z5299,Z1360,Z1360⟩,⟨Z2177,Z5693,Z2177,Z2177⟩,⟨(R Z2866 u64 64),Z6646,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z970,Z4398,(R Z7656 u94 94),Z970⟩,⟨(R u95 Z1603 95),Z5392,(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨(R u109 Z2326 109),Z5764,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3067,Z6843,Z3067,Z3067⟩⟩,⟨⟨Z1072,Z4608,(R Z7785 u94 94),Z1072⟩,⟨Z1841,(R Z5471 u126 126),Z1841,Z1841⟩,⟨(R u113 Z2553 113),(R (R Z5835 u124 124) u126 126),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3464,(R Z7143 u94 94),Z3464,Z3464⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40566 ok40566)
