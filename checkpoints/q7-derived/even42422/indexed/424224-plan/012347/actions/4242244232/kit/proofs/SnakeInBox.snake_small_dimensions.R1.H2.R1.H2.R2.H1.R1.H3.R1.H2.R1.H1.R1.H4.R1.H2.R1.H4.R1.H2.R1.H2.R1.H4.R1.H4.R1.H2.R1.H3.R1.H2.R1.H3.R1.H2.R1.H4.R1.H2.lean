import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s28224 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 205077) (lf 3589) (lf 3589)) (node (lf 5263726381305709572) (lf 6767926803721240) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 11122667829094444) (lf 6202088480577544) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 56729760) (lf 22858987562) (lf 56729760) (lf 56729760))) (node (node (lf 9293624183622660) (lf 211265) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 6051088909) (lf 13217257521196) (lf 6051088909) (lf 6051088909)) (node (lf 28641168005) (lf 8597649457442824) (lf 28641168005) (lf 28641168005)) (node (lf 12674634408839240) (lf 7330603494040612) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 9575653213215756) (lf 219517) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 17064465) (lf 17067427295290) (lf 17064465) (lf 17064465)) (node (lf 5984586550283113484) (lf 12113434140684) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 41521) (lf 14316489177130) (lf 41521) (lf 41521))) (node (node (lf 9857679021583368) (lf 26222852160) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 25684176535) (lf 28374548560) (lf 25684176535) (lf 25684176535)) (node (lf 29181184661) (lf 11703824700436) (lf 29181184661) (lf 29181184661)) (node (lf 33355323) (lf 16792278825016) (lf 33355323) (lf 33355323)))) (node (node (node (lf 99975) (lf 202021) (lf 99975) (lf 99975)) (node (lf 60640903) (lf 8953893374980120) (lf 60640903) (lf 60640903)) (node (lf 11197297584796726) (lf 8313288260590600) (lf 11197297584796726) (lf 11197297584796726)) (node (lf 120551) (lf 16241729263666) (lf 120551) (lf 120551))) (node (node (lf 40704651) (lf 212301) (lf 40704651) (lf 40704651)) (node (lf 5408123594653062156) (lf 24997033012) (lf 5408123594653062156) (lf 5408123594653062156)) (node (lf 102985) (lf 8599298724896776) (lf 102985) (lf 102985)) (node (lf 62248651) (lf 7331840444631076) (lf 62248651) (lf 62248651))) (node (node (lf 7329364009621640) (lf 17062862800408) (lf 7329364009621640) (lf 7329364009621640)) (node (lf 5516420955310679586) (lf 14594331420736) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 16245767637132) (lf 16374054811660) (lf 16245767637132) (lf 16245767637132)) (node (lf 6705727369736931380) (lf 12668021796912) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 79499) (lf 33337178232) (lf 79499) (lf 79499)) (node (lf 16257413687) (lf 14523744937002) (lf 16257413687) (lf 16257413687)) (node (lf 111303) (lf 6274520420209684) (lf 111303) (lf 111303)) (node (lf 34291445487) (lf 15969252575292) (lf 34291445487) (lf 34291445487)))) (node (node (node (lf 18098693) (lf 212269) (lf 18098693) (lf 18098693)) (node (lf 61174437) (lf 6768202486936606) (lf 61174437) (lf 61174437)) (node (lf 8740698681) (lf 6485212726839304) (lf 8740698681) (lf 8740698681)) (node (lf 28625477) (lf 15970877886544) (lf 28625477) (lf 28625477))) (node (node (lf 45423243) (lf 217431) (lf 45423243) (lf 45423243)) (node (lf 16241060825228) (lf 33318563892) (lf 16241060825228) (lf 16241060825228)) (node (lf 28104298121) (lf 11428944694284) (lf 28104298121) (lf 28104298121)) (node (lf 31871060172) (lf 12254362756134) (lf 31871060172) (lf 31871060172))) (node (node (lf 11415071237) (lf 14041901471788) (lf 11415071237) (lf 11415071237)) (node (lf 8201201173) (lf 8953901428043860) (lf 8201201173) (lf 8201201173)) (node (lf 16383071587470) (lf 14315163262990) (lf 16383071587470) (lf 16383071587470)) (node (lf 31247927) (lf 8176266991667248) (lf 31247927) (lf 31247927))) (node (node (lf 10069198377858070) (lf 12801165256720) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 65372857) (lf 16246162642992) (lf 65372857) (lf 65372857)) (node (lf 31765017) (lf 12664263700500) (lf 31765017) (lf 31765017)) (node (lf 32830017) (lf 8317006360119358) (lf 32830017) (lf 32830017)))) (node (node (node (lf 10231303) (lf 214327) (lf 10231303) (lf 10231303)) (node (lf 10492233063875594) (lf 12530044397612) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 25953919136) (lf 6486037360566280) (lf 25953919136) (lf 25953919136)) (node (lf 118375) (lf 6696735035905060) (lf 118375) (lf 118375))) (node (node (lf 41754247) (lf 205711) (lf 41754247) (lf 41754247)) (node (lf 62750379) (lf 8953897401511990) (lf 62750379) (lf 62750379)) (node (lf 20748875) (lf 7329638200133644) (lf 20748875) (lf 20748875)) (node (lf 29153841) (lf 6486041923969066) (lf 29153841) (lf 29153841))) (node (node (lf 14433815) (lf 13770116599866) (lf 14433815) (lf 14433815)) (node (lf 5552520258781471764) (lf 14524542382092) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 54893257) (lf 13488094214158) (lf 54893257) (lf 54893257)) (node (lf 31773241) (lf 13492926052402) (lf 31773241) (lf 31773241))) (node (node (lf 82577) (lf 7262018771392528) (lf 82577) (lf 82577)) (node (lf 33737762475) (lf 15971288404030) (lf 33737762475) (lf 33737762475)) (node (lf 6237280849675981850) (lf 12116681580580) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 200969)))) (node (node (node (node (lf 9735) (lf 214297) (lf 9735) (lf 9735)) (node (lf 15691169481860) (lf 8738526533284888) (lf 15691169481860) (lf 15691169481860)) (node (lf 11126791401138220) (lf 6905775927597064) (lf 11126791401138220) (lf 11126791401138220)) (node (lf 54885) (lf 16240655521834) (lf 54885) (lf 54885))) (node (node (lf 52761223) (lf 222127) (lf 52761223) (lf 52761223)) (node (lf 14641550861) (lf 17065548247084) (lf 14641550861) (lf 14641550861)) (node (lf 8036632260609156) (lf 15961199507464) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 33481411273) (lf 8316178236731428) (lf 33481411273) (lf 33481411273))) (node (node (lf 21647138441) (lf 13425300239376) (lf 21647138441) (lf 21647138441)) (node (lf 90769) (lf 8739493974675520) (lf 90769) (lf 90769)) (node (lf 28105348749) (lf 8174887770284044) (lf 28105348749) (lf 28105348749)) (node (lf 65923827) (lf 16790399776810) (lf 65923827) (lf 65923827))) (node (node (lf 21649238665) (lf 26894727240) (lf 21649238665) (lf 21649238665)) (node (lf 33201942195) (lf 14523743364132) (lf 33201942195) (lf 33201942195)) (node (lf 14872050501780) (lf 16239310198804) (lf 14872050501780) (lf 14872050501780)) (node (lf 66975419) (lf 8177092699136056) (lf 66975419) (lf 66975419)))) (node (node (node (lf 83603) (lf 197927) (lf 83603) (lf 83603)) (node (lf 48582309) (lf 11840988928030) (lf 48582309) (lf 48582309)) (node (lf 50691767) (lf 10188751906824) (lf 50691767) (lf 50691767)) (node (lf 124651) (lf 15967656661048) (lf 124651) (lf 124651))) (node (node (lf 44899979) (lf 210255) (lf 44899979) (lf 44899979)) (node (lf 31856089771) (lf 14594320924724) (lf 31856089771) (lf 31856089771)) (node (lf 14114132549) (lf 8390116636153864) (lf 14114132549) (lf 14114132549)) (node (lf 62772907) (lf 8388196248887332) (lf 62772907) (lf 62772907))) (node (node (lf 75283) (lf 26212366360) (lf 75283) (lf 75283)) (node (lf 32664022707) (lf 17480549988416) (lf 32664022707) (lf 32664022707)) (node (lf 6020121941324106766) (lf 7331837223405580) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 33484557013) (lf 8316179847344176) (lf 33484557013) (lf 33484557013))) (node (node (lf 49102491) (lf 34142485628) (lf 49102491) (lf 49102491)) (node (lf 16255314457) (lf 14526160865322) (lf 16255314457) (lf 16255314457)) (node (lf 126675) (lf 8596688995374100) (lf 126675) (lf 126675)) (node (lf 34291182830) (lf 15970863194172) (lf 34291182830) (lf 34291182830)))) (node (node (node (lf 43324037) (lf 201009) (lf 43324037) (lf 43324037)) (node (lf 61170313) (lf 8949633572697118) (lf 61170313) (lf 61170313)) (node (lf 17071673) (lf 8314800089090056) (lf 17071673) (lf 17071673)) (node (lf 26511909) (lf 16248977021032) (lf 26511909) (lf 26511909))) (node (node (lf 27560059533) (lf 207763) (lf 27560059533) (lf 27560059533)) (node (lf 46487183) (lf 8738530559816758) (lf 46487183) (lf 46487183)) (node (lf 31329718981) (lf 21511567372) (lf 31329718981) (lf 31329718981)) (node (lf 16317982808236) (lf 13491315439654) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 4974933052512019460) (lf 24470383668) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 15717393941) (lf 14523467587592) (lf 15717393941) (lf 15717393941)) (node (lf 10892384785) (lf 8314800894396430) (lf 10892384785) (lf 10892384785)) (node (lf 65400503) (lf 8317829114798128) (lf 65400503) (lf 65400503))) (node (node (lf 25677872795) (lf 6767925729979408) (lf 25677872795) (lf 25677872795)) (node (lf 8471737907) (lf 16246163167282) (lf 8471737907) (lf 8471737907)) (node (lf 56994457) (lf 13076581087252) (lf 56994457) (lf 56994457)) (node (lf 199555) (lf 8319480261300286) (lf 199555) (lf 199555)))) (node (node (node (lf 43848327) (lf 205113) (lf 43848327) (lf 43848327)) (node (lf 45438603) (lf 17065547163692) (lf 45438603) (lf 45438603)) (node (lf 36419) (lf 7330462296989704) (lf 36419) (lf 36419)) (node (lf 27037223) (lf 8385584908751908) (lf 27037223) (lf 27037223))) (node (node (lf 74257) (lf 202101) (lf 74257) (lf 74257)) (node (lf 62738063) (lf 7261199774810170) (lf 62738063) (lf 62738063)) (node (lf 53843595) (lf 11426239368204) (lf 53843595) (lf 53843595)) (node (lf 56913) (lf 8174891796815914) (lf 56913) (lf 56913))) (node (node (lf 41758355) (lf 26221279290) (lf 41758355) (lf 41758355)) (node (lf 7664854567) (lf 16246153205772) (lf 7664854567) (lf 7664854567)) (node (lf 14390073069712) (lf 16374323247118) (lf 14390073069712) (lf 14390073069712)) (node (lf 33484559065) (lf 16791473518642) (lf 33484559065) (lf 33484559065))) (node (node (lf 20003) (lf 17474107537424) (lf 20003) (lf 20003)) (node (lf 17205419660442) (lf 16246167885892) (lf 17205419660442) (lf 17205419660442)) (node (lf 128715) (lf 13491071125540) (lf 128715) (lf 128715)) (lf 199949)))) (node (node (node (node (lf 69253) (lf 210207) (lf 69253) (lf 69253)) (node (lf 20217226609670) (lf 13214573166616) (lf 20217226609670) (lf 20217226609670)) (node (lf 17062723131) (lf 11014210853896) (lf 17062723131) (lf 17062723131)) (node (lf 58987) (lf 13080364874800) (lf 58987) (lf 58987))) (node (node (lf 52769417) (lf 204101) (lf 52769417) (lf 52769417)) (node (lf 8200149517) (lf 13218583964724) (lf 8200149517) (lf 8200149517)) (node (lf 5876288089845695494) (lf 6909211901459464) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 17073763371208) (lf 14315683870756) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 28089588361) (lf 17061789074960) (lf 28089588361) (lf 28089588361)) (node (lf 50684561) (lf 8739768852584512) (lf 50684561) (lf 50684561)) (node (lf 31864494789) (lf 12663189958668) (lf 31864494789) (lf 31864494789)) (node (lf 65922739) (lf 8317003675764778) (lf 65922739) (lf 65922739))) (node (node (lf 6484940155332744) (lf 17482178690124) (lf 6484940155332744) (lf 6484940155332744)) (node (lf 8668024526163094) (lf 14527769911332) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 45639) (lf 6485214337452052) (lf 45639) (lf 45639)) (node (lf 32827965) (lf 8601229312710712) (lf 32827965) (lf 32827965)))) (node (node (node (lf 3412485) (lf 207143) (lf 3412485) (lf 3412485)) (node (lf 46485129) (lf 13765120649246) (lf 46485129) (lf 46485129)) (node (lf 34275686071) (lf 12116138418184) (lf 34275686071) (lf 34275686071)) (node (lf 124579) (lf 27959271484) (lf 124579) (lf 124579))) (node (node (lf 72205) (lf 221519) (lf 72205) (lf 72205)) (node (lf 23801973389) (lf 14595394670644) (lf 23801973389) (lf 23801973389)) (node (lf 14114132489) (lf 6202226456402956) (lf 14114132489) (lf 14114132489)) (node (lf 121453) (lf 8601226628356132) (lf 121453) (lf 121453))) (node (node (lf 40708755) (lf 13216058474526) (lf 40708755) (lf 40708755)) (node (lf 16654588003474) (lf 17481623730248) (lf 16654588003474) (lf 16654588003474)) (node (lf 28105873039) (lf 8599299261767692) (lf 28105873039) (lf 28105873039)) (node (lf 17075377129684) (lf 14317294483504) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 42284685) (lf 6414432739015696) (lf 42284685) (lf 42284685)) (node (lf 10985778093516824) (lf 16383600024618) (lf 10985778093516824) (lf 10985778093516824)) (node (lf 126615) (lf 8174888844025876) (lf 126615) (lf 126615)) (node (lf 17557085609150) (lf 16248963387452) (lf 17557085609150) (lf 17557085609150)))) (node (node (node (lf 51714693) (lf 202035) (lf 51714693) (lf 51714693)) (node (lf 15966584522888) (lf 8738939655454750) (lf 15966584522888) (lf 15966584522888)) (node (lf 17070641) (lf 8314937528044552) (lf 17070641) (lf 17070641)) (node (lf 61196965) (lf 5992772710976548) (lf 61196965) (lf 61196965))) (node (node (lf 7189451020506244) (lf 207203) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 62743207) (lf 8738942876680246) (lf 62743207) (lf 62743207)) (node (lf 31327621769) (lf 16239308101644) (lf 31327621769) (lf 31327621769)) (node (lf 66969323) (lf 16377544472614) (lf 66969323) (lf 66969323))) (node (node (lf 55913107) (lf 33328787508) (lf 55913107) (lf 55913107)) (node (lf 7664323093) (lf 14311929716744) (lf 7664323093) (lf 7664323093)) (node (lf 21273161) (lf 12113702576142) (lf 21273161) (lf 21273161)) (node (lf 66973367) (lf 8389847126954032) (lf 66973367) (lf 66973367))) (node (node (lf 13078217174158) (lf 7050087903559696) (lf 13078217174158) (lf 13078217174158)) (node (lf 5658706694147429402) (lf 14525359225912) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 65385161) (lf 16237689075732) (lf 65385161) (lf 65385161)) (node (lf 203659) (lf 8319481066606660) (lf 203659) (lf 203659)))) (node (node (node (lf 52240007) (lf 219451) (lf 52240007) (lf 52240007)) (node (lf 61699755) (lf 12530062748716) (lf 61699755) (lf 61699755)) (node (lf 100933) (lf 12250336224264) (lf 100933) (lf 100933)) (node (lf 61197991) (lf 6908253586874404) (lf 61197991) (lf 61197991))) (node (node (lf 6581132809) (lf 211321) (lf 6581132809) (lf 6581132809)) (node (lf 16378902432910) (lf 8950049647657018) (lf 16378902432910) (lf 16378902432910)) (node (lf 105037) (lf 6274519346467852) (lf 105037) (lf 105037)) (node (lf 28627537) (lf 12254899627050) (lf 28627537) (lf 28627537))) (node (node (lf 48049799) (lf 13770118172736) (lf 48049799) (lf 48049799)) (node (lf 5588619561984091174) (lf 14521860114452) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 124627) (lf 8387368662370318) (lf 124627) (lf 124627)) (node (lf 17144231350488) (lf 8390122273298482) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 85667) (lf 6767239608948760) (lf 85667) (lf 85667)) (node (lf 16794286651) (lf 16248990390376) (lf 16794286651) (lf 16794286651)) (node (lf 24422989) (lf 16789606033444) (lf 24422989) (lf 24422989)) (lf 206095)))) (node (node (node (node (lf 99973) (lf 218399) (lf 99973) (lf 99973)) (node (lf 85639) (lf 14039206893592) (lf 85639) (lf 85639)) (node (lf 8471211551) (lf 9776435043336) (lf 8471211551) (lf 8471211551)) (node (lf 120549) (lf 16241460828208) (lf 120549) (lf 120549))) (node (node (lf 11278859) (lf 213321) (lf 11278859) (lf 11278859)) (node (lf 14645746213) (lf 13219120837684) (lf 14645746213) (lf 14645746213)) (node (lf 60661447) (lf 8316999112361992) (lf 60661447) (lf 60661447)) (node (lf 28628523) (lf 16789594470436) (lf 28628523) (lf 28628523))) (node (node (lf 28093784713) (lf 17476662393872) (lf 28093784713) (lf 28093784713)) (node (lf 15450532403) (lf 8739906291539008) (lf 15450532403) (lf 15450532403)) (node (lf 16245767640260) (lf 13487825778700) (lf 16245767640260) (lf 16245767640260)) (node (lf 16808995413) (lf 8390121199556650) (lf 16808995413) (lf 16808995413))) (node (node (lf 79387) (lf 17482438736974) (lf 79387) (lf 79387)) (node (lf 8739122741) (lf 14526159816742) (lf 8739122741) (lf 8739122741)) (node (lf 36375) (lf 8596276678510612) (lf 36375) (lf 36375)) (node (lf 6849877879488034876) (lf 16243326221372) (lf 6849877879488034876) (lf 6849877879488034876)))) (node (node (node (lf 5511685) (lf 203051) (lf 5511685) (lf 5511685)) (node (lf 48587429) (lf 6767927609027614) (lf 48587429) (lf 48587429)) (node (lf 66944695) (lf 16239307053064) (lf 66944695) (lf 66944695)) (node (lf 28627557) (lf 32791128124) (lf 28627557) (lf 28627557))) (node (node (lf 9434636550935556) (lf 218453) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 12117892221068) (lf 27681397812) (lf 12117892221068) (lf 12117892221068)) (node (lf 28104298181) (lf 8313288797461516) (lf 28104298181) (lf 28104298181)) (node (lf 16805829165) (lf 12116923801638) (lf 16805829165) (lf 16805829165))) (node (node (lf 7400970914441363) (lf 26213939230) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 7664330277) (lf 17482160601164) (lf 7664330277) (lf 7664330277)) (node (lf 16383207118022) (lf 8601223407130636) (lf 16383207118022) (lf 16383207118022)) (node (lf 33354359) (lf 16791205083184) (lf 33354359) (lf 33354359))) (node (node (lf 42022028) (lf 11839091005456) (lf 42022028) (lf 42022028)) (node (lf 48590489) (lf 14525357128752) (lf 48590489) (lf 48590489)) (node (lf 31765077) (lf 6697282644239380) (lf 31765077) (lf 31765077)) (node (lf 65145) (lf 16799258171452) (lf 65145) (lf 65145)))) (node (node (node (lf 6907426824589445) (lf 214325) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 87595) (lf 8740314044999710) (lf 87595) (lf 87595)) (node (lf 25954185889) (lf 7330049980126216) (lf 25954185889) (lf 25954185889)) (node (lf 64342725) (lf 6204153822991396) (lf 64342725) (lf 64342725))) (node (node (lf 38084231) (lf 207209) (lf 38084231) (lf 38084231)) (node (lf 50157223) (lf 14043233425462) (lf 50157223) (lf 50157223)) (node (lf 8177644761352328) (lf 6485213263710220) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 17486886587598) (lf 8317003138893862) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 14588969297028) (lf 13218609922102) (lf 14588969297028) (lf 14588969297028)) (node (lf 15719492133) (lf 14522126453772) (lf 15719492133) (lf 15719492133)) (node (lf 28105874121) (lf 8174888038719502) (lf 28105874121) (lf 28105874121)) (node (lf 31780457) (lf 12668290232370) (lf 31780457) (lf 31780457))) (node (node (lf 82591) (lf 8950044010512400) (lf 82591) (lf 82591)) (node (lf 33738815155) (lf 28374507580) (lf 33738815155) (lf 33738815155)) (node (lf 47691) (lf 8319474624155668) (lf 47691) (lf 47691)) (node (lf 209815) (lf 8600957656027216) (lf 209815) (lf 209815)))) (node (node (node (lf 9802355205) (lf 197951) (lf 9802355205) (lf 9802355205)) (node (lf 8200149547) (lf 7190829151060012) (lf 8200149547) (lf 8200149547)) (node (lf 5840189336398889988) (lf 7331012052807688) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 8671741968485542) (lf 8597103459721252) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 10876099081) (lf 199555) (lf 10876099081) (lf 10876099081)) (node (lf 90673) (lf 14181209250874) (lf 90673) (lf 90673)) (node (lf 14649952781) (lf 7330050516997132) (lf 14649952781) (lf 14649952781)) (node (lf 28615217) (lf 8316179042037802) (lf 28615217) (lf 28615217))) (node (node (lf 9855475836790792) (lf 14182435036224) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 24878343847) (lf 16246155302932) (lf 24878343847) (lf 24878343847)) (node (lf 6128983214411523140) (lf 8319473818849294) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 17144228196536) (lf 14318368225336) (lf 17144228196536) (lf 17144228196536))) (node (node (lf 10277415978025988) (lf 14588952209432) (lf 10277415978025988) (lf 10277415978025988)) (node (lf 8740170285) (lf 16799283079276) (lf 8740170285) (lf 8740170285)) (node (lf 65119) (lf 14315973287974) (lf 65119) (lf 65119)) (lf 216337))))) (node (node (node (node (node (lf 5637) (lf 206101) (lf 5637) (lf 5637)) (node (lf 45435525) (lf 8738251655375896) (lf 45435525) (lf 45435525)) (node (lf 5696917197384345644) (lf 6483563459385352) (lf 5696917197384345644) (lf 5696917197384345644)) (node (lf 110752) (lf 13491876431914) (lf 110752) (lf 110752))) (node (node (lf 9293625257364484) (lf 213313) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 14641550885) (lf 8950047768608812) (lf 14641550885) (lf 14641550885)) (node (lf 8036632798268098) (lf 13074970474504) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 33481412297) (lf 8597240898675748) (lf 33481412297) (lf 33481412297))) (node (node (lf 9575653213215752) (lf 211867) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 20899323729936) (lf 8953897938382906) (lf 20899323729936) (lf 20899323729936)) (node (lf 5984586550283110412) (lf 6697144131543052) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 124531) (lf 15965762910250) (lf 124531) (lf 124531))) (node (node (lf 9857679021582344) (lf 17480559688768) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 33201943223) (lf 31730778220) (lf 33201943223) (lf 33201943223)) (node (lf 32940337813) (lf 12665897381908) (lf 32940337813) (lf 32940337813)) (node (lf 32298555) (lf 7331430812122168) (lf 32298555) (lf 32298555)))) (node (node (node (lf 75403) (lf 204069) (lf 75403) (lf 75403)) (node (lf 48057991) (lf 17475181279256) (lf 48057991) (lf 48057991)) (node (lf 25954186935) (lf 8383657005292552) (lf 25954186935) (lf 25954186935)) (node (lf 124647) (lf 16791485081650) (lf 124647) (lf 124647))) (node (node (lf 44898955) (lf 216397) (lf 44898955) (lf 44898955)) (node (lf 5408123594653059084) (lf 13769684058164) (lf 5408123594653059084) (lf 5408123594653059084)) (node (lf 14112034373) (lf 8319473013542920) (lf 14112034373) (lf 14112034373)) (node (lf 62248619) (lf 8317002870458404) (lf 62248619) (lf 62248619))) (node (node (lf 7330463521249416) (lf 17062862816792) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 5516420680164066322) (lf 8951424842508352) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 106063) (lf 16786373244940) (lf 106063) (lf 106063)) (node (lf 6705727163172169780) (lf 6697698719199280) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 95899) (lf 17488075881592) (lf 95899) (lf 95899)) (node (lf 16255315481) (lf 14524550246442) (lf 16255315481) (lf 16255315481)) (node (lf 126681) (lf 6485626654315540) (lf 126681) (lf 126681)) (node (lf 34291445439) (lf 16244131530812) (lf 34291445439) (lf 34291445439)))) (node (node (node (lf 18106885) (lf 215341) (lf 18106885) (lf 18106885)) (node (lf 61164169) (lf 7471889933956126) (lf 61164169) (lf 61164169)) (node (lf 8740698673) (lf 11288263542792) (lf 8740698673) (lf 8740698673)) (node (lf 28625445) (lf 16245755795536) (lf 28625445) (lf 28625445))) (node (node (lf 53811851) (lf 218455) (lf 53811851) (lf 53811851)) (node (lf 16241464264844) (lf 17488066179124) (lf 16241464264844) (lf 16241464264844)) (node (lf 29180138181) (lf 11703822603276) (lf 29180138181) (lf 29180138181)) (node (lf 31871060140) (lf 12666679619622) (lf 31871060140) (lf 31871060140))) (node (node (lf 11422413333) (lf 14044990838828) (lf 11422413333) (lf 11422413333)) (node (lf 15719492147) (lf 17483234342996) (lf 15719492147) (lf 15719492147)) (node (lf 107089) (lf 5992632319232014) (lf 107089) (lf 107089)) (node (lf 65400563) (lf 8317004481071152) (lf 65400563) (lf 65400563))) (node (node (lf 10069198377858062) (lf 13213483690000) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 65368729) (lf 16383601597488) (lf 65368729) (lf 65368729)) (node (lf 111317) (lf 7331013663420436) (lf 111317) (lf 111317)) (node (lf 64065) (lf 8177093504442430) (lf 64065) (lf 64065)))) (node (node (node (lf 18632199) (lf 219447) (lf 18632199) (lf 18632199)) (node (lf 5372024290913567754) (lf 13217241786412) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 13288408703136) (lf 12112897269768) (lf 13288408703136) (lf 13288408703136)) (node (lf 29151847) (lf 7330053738222628) (lf 29151847) (lf 29151847))) (node (node (lf 54337159) (lf 218023) (lf 54337159) (lf 54337159)) (node (lf 62740111) (lf 17479207811126) (lf 62740111) (lf 62740111)) (node (lf 28088907) (lf 8174063136557068) (lf 28088907) (lf 28088907)) (node (lf 56937) (lf 12117460672554) (lf 56937) (lf 56937))) (node (node (lf 40185491) (lf 14182433463354) (lf 40185491) (lf 40185491)) (node (lf 5552520258781464596) (lf 28356671500) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 28105347729) (lf 14312731080718) (lf 28105347729) (lf 28105347729)) (node (lf 6777679273082794040) (lf 14317562918962) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 98977) (lf 8740312165951504) (lf 98977) (lf 98977)) (node (lf 13081846043802) (lf 16246166313022) (lf 13081846043802) (lf 13081846043802)) (node (lf 108235) (lf 12254120535076) (lf 108235) (lf 108235)) (lf 206089)))) (node (node (node (node (lf 34311) (lf 217369) (lf 34311) (lf 34311)) (node (lf 85543) (lf 12802256303128) (lf 85543) (lf 85543)) (node (lf 97855) (lf 7327988395808776) (lf 97855) (lf 97855)) (node (lf 54887) (lf 16378094476330) (lf 54887) (lf 54887))) (node (node (lf 52761221) (lf 198981) (lf 52761221) (lf 52761221)) (node (lf 8200149541) (lf 8953896059334700) (lf 8200149541) (lf 8200149541)) (node (lf 8036632797480068) (lf 16236078462984) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 65393381) (lf 8597653215539236) (lf 65393381) (lf 65393381))) (node (node (lf 28097979023) (lf 13216054804496) (lf 28097979023) (lf 28097979023)) (node (lf 50684561) (lf 13769697693760) (lf 50684561) (lf 50684561)) (node (lf 31863445189) (lf 8315625259687948) (lf 31863445189) (lf 31863445189)) (node (lf 64349875) (lf 8175853869497386) (lf 64349875) (lf 64349875))) (node (node (lf 24872563349) (lf 17481633430600) (lf 24872563349) (lf 24872563349)) (node (lf 6697699689188502) (lf 22033496100) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 16796599297172) (lf 16789066016788) (lf 16796599297172) (lf 16796599297172)) (node (lf 65922747) (lf 8317830188539960) (lf 65922747) (lf 65922747)))) (node (node (node (lf 99987) (lf 200999) (lf 99987) (lf 99987)) (node (lf 43862665) (lf 12528165349406) (lf 43862665) (lf 43862665)) (node (lf 66945727) (lf 7328538151626760) (lf 66945727) (lf 66945727)) (node (lf 120515) (lf 16242534570040) (lf 120515) (lf 120515))) (node (node (lf 44906123) (lf 213327) (lf 44906123) (lf 44906123)) (node (lf 23264578189) (lf 17068231524404) (lf 23264578189) (lf 23264578189)) (node (lf 10890807817) (lf 11014211902476) (lf 10890807817) (lf 10890807817)) (node (lf 65918635) (lf 8599302482993188) (lf 65918635) (lf 65918635))) (node (node (lf 6040083) (lf 17476664491032) (lf 6040083) (lf 6040083)) (node (lf 32664020627) (lf 7262026287585352) (lf 32664020627) (lf 32664020627)) (node (lf 6020685853485732878) (lf 8177086793555980) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 17075377129684) (lf 8597654826151984) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 49100435) (lf 6765864145661968) (lf 49100435) (lf 49100435)) (node (lf 16257413657) (lf 14527771484202) (lf 16257413657) (lf 16257413657)) (node (lf 108183) (lf 6274932737073172) (lf 108183) (lf 108183)) (node (lf 34291182782) (lf 16245742149692) (lf 34291182782) (lf 34291182782)))) (node (node (node (lf 51712645) (lf 203057) (lf 51712645) (lf 51712645)) (node (lf 61174409) (lf 7050089782607902) (lf 61174409) (lf 61174409)) (node (lf 17071665) (lf 6203875186985992) (lf 17071665) (lf 17071665)) (node (lf 62247653) (lf 16386415975528) (lf 62247653) (lf 62247653))) (node (node (lf 45423237) (lf 220075) (lf 45423237) (lf 45423237)) (node (lf 62743211) (lf 12806282834998) (lf 62743211) (lf 62743211)) (node (lf 29178038921) (lf 13490529011724) (lf 29178038921) (lf 29178038921)) (node (lf 31869474988) (lf 14315952306214) (lf 31869474988) (lf 31869474988))) (node (node (lf 9716666117399556) (lf 25007256628) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 8202250789) (lf 14524541333512) (lf 8202250789) (lf 8202250789)) (node (lf 21274185) (lf 11426507803662) (lf 21274185) (lf 21274185)) (node (lf 66973427) (lf 8388197859500080) (lf 66973427) (lf 66973427))) (node (node (lf 11016497343630) (lf 6768200607888400) (lf 11016497343630) (lf 11016497343630)) (node (lf 8471737899) (lf 16795918985266) (lf 8471737899) (lf 8471737899)) (node (lf 111305) (lf 13488899520532) (lf 111305) (lf 111305)) (node (lf 199939) (lf 8390123883911230) (lf 199939) (lf 199939)))) (node (node (node (lf 52236935) (lf 210235) (lf 52236935) (lf 52236935)) (node (lf 61692587) (lf 23117981740) (lf 61692587) (lf 61692587)) (node (lf 101059) (lf 8174887233413128) (lf 101059) (lf 101059)) (node (lf 62771943) (lf 6486041118662692) (lf 62771943) (lf 62771943))) (node (node (lf 2285640201) (lf 205173) (lf 2285640201) (lf 2285640201)) (node (lf 62750351) (lf 7472306008916026) (lf 62750351) (lf 62750351)) (node (lf 54367883) (lf 7329775639088140) (lf 54367883) (lf 54367883)) (node (lf 56881) (lf 8315629286219818) (lf 56881) (lf 56881))) (node (node (lf 48049811) (lf 17479754382394) (lf 48049811) (lf 48049811)) (node (lf 8470687271) (lf 16795909023756) (lf 8470687271) (lf 8470687271)) (node (lf 43603) (lf 7331425174977550) (lf 43603) (lf 43603)) (node (lf 33484559033) (lf 8316592432643122) (lf 33484559033) (lf 33484559033))) (node (node (lf 22051) (lf 6766277536267288) (lf 22051) (lf 22051)) (node (lf 17205014647962) (lf 16795923703876) (lf 17205014647962) (lf 17205014647962)) (node (lf 104091) (lf 14315704852516) (lf 104091) (lf 104091)) (lf 203021)))) (node (node (node (node (lf 71301) (lf 213279) (lf 71301) (lf 71301)) (node (lf 10351222038742022) (lf 8950045084254232) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 8740695583) (lf 5991119685426184) (lf 8740695583) (lf 8740695583)) (node (lf 54851) (lf 13492681738288) (lf 54851) (lf 54851))) (node (node (lf 7047339141565572) (lf 206149) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 14645748269) (lf 14043220831284) (lf 14645748269) (lf 14645748269)) (node (lf 54366919) (lf 7331424369671176) (lf 54366919) (lf 54366919)) (node (lf 120427) (lf 15964957603876) (lf 120427) (lf 120427))) (node (node (lf 23798817421) (lf 17068640497680) (lf 23798817421) (lf 23798817421)) (node (lf 91699) (lf 14044575602752) (lf 91699) (lf 91699)) (node (lf 28105345677) (lf 7331012589678604) (lf 28105345677) (lf 28105345677)) (node (lf 8813030826419378) (lf 8177090820087850) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 7612489329617032) (lf 14596229081166) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 8668436978551958) (lf 16246159497252) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 45591) (lf 11289874155540) (lf 45591) (lf 45591)) (node (lf 32823869) (lf 13494536666172) (lf 32823869) (lf 32823869)))) (node (node (node (lf 5509637) (lf 208167) (lf 5509637) (lf 5509637)) (node (lf 61170343) (lf 14589757515806) (lf 61170343) (lf 61170343)) (node (lf 50165407) (lf 12665894236168) (lf 50165407) (lf 50165407)) (node (lf 100003) (lf 31180509244) (lf 100003) (lf 100003))) (node (node (lf 6044260875) (lf 211285) (lf 6044260875) (lf 6044260875)) (node (lf 31856089765) (lf 17069305270324) (lf 31856089765) (lf 31856089765)) (node (lf 5912387943877872708) (lf 9776971914252) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 32823885) (lf 6274522836128806) (lf 32823885) (lf 32823885))) (node (node (lf 47000211) (lf 13426109218846) (lf 47000211) (lf 47000211)) (node (lf 16655124874386) (lf 8740320219015244) (lf 16655124874386) (lf 16655124874386)) (node (lf 32132931271) (lf 8319473550413836) (lf 32132931271) (lf 32132931271)) (node (lf 32946899156) (lf 15966568216624) (lf 32946899156) (lf 32946899156))) (node (node (lf 40708749) (lf 6766276462525456) (lf 40708749) (lf 40708749)) (node (lf 10985779033828376) (lf 16795916888106) (lf 10985779033828376) (lf 10985779033828376)) (node (lf 16934037458070) (lf 8315626333429780) (lf 16934037458070) (lf 16934037458070)) (node (lf 33356409) (lf 16386402865212) (lf 33356409) (lf 33356409)))) (node (node (node (lf 43330181) (lf 205107) (lf 43330181) (lf 43330181)) (node (lf 15967658264712) (lf 13215378472990) (lf 15967658264712) (lf 15967658264712)) (node (lf 17068593) (lf 6204150064894984) (lf 17068593) (lf 17068593)) (node (lf 64346853) (lf 11429460593700) (lf 64346853) (lf 64346853))) (node (node (lf 73231) (lf 209251) (lf 73231) (lf 73231)) (node (lf 50160271) (lf 13218599698486) (lf 50160271) (lf 50160271)) (node (lf 8177645701663940) (lf 5992632050796556) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 66969319) (lf 16789862905894) (lf 66969319) (lf 66969319))) (node (node (lf 40184453) (lf 42793012) (lf 40184453) (lf 40184453)) (node (lf 15718443557) (lf 16246152157192) (lf 15718443557) (lf 15718443557)) (node (lf 10891858449) (lf 6697144399978510) (lf 10891858449) (lf 10891858449)) (node (lf 64868023) (lf 8600953361059888) (lf 64868023) (lf 64868023))) (node (node (lf 13078081645710) (lf 7472300371771408) (lf 13078081645710) (lf 13078081645710)) (node (lf 5660817894048293930) (lf 14526164535352) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 56988313) (lf 16375128553492) (lf 56988313) (lf 56988313)) (node (lf 205711) (lf 8390124689217604) (lf 205711) (lf 205711)))) (node (node (node (lf 43855495) (lf 198973) (lf 43855495) (lf 43855495)) (node (lf 8245948021818506) (lf 6768204365984812) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 11428729413) (lf 7330599735944200) (lf 11428729413) (lf 11428729413)) (node (lf 64872167) (lf 7330466055086116) (lf 64872167) (lf 64872167))) (node (node (lf 10876100105) (lf 213369) (lf 10876100105) (lf 10876100105)) (node (lf 16380783056014) (lf 7472855764734010) (lf 16380783056014) (lf 16380783056014)) (node (lf 14651005509) (lf 6485625580573708) (lf 14651005509) (lf 14651005509)) (node (lf 28627505) (lf 8315766725174314) (lf 28627505) (lf 28627505))) (node (node (lf 6414433838244998) (lf 14044585826368) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 5588619561984091158) (lf 14522665423892) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 108179) (lf 8177087061991438) (lf 108179) (lf 108179)) (node (lf 17144231350456) (lf 8601228507404338) (lf 17144231350456) (lf 17144231350456))) (node (node (lf 87715) (lf 11840183621656) (lf 87715) (lf 87715)) (node (lf 8202775085) (lf 16386429344872) (lf 8202775085) (lf 8202775085)) (node (lf 32815701) (lf 11704633152550) (lf 32815701) (lf 32815701)) (lf 211217)))) (node (node (node (node (lf 71303) (lf 220447) (lf 71303) (lf 71303)) (node (lf 118439) (lf 14176645848088) (lf 118439) (lf 118439)) (node (lf 17062196791) (lf 6694807132445704) (lf 17062196791) (lf 17062196791)) (node (lf 124645) (lf 16378899782704) (lf 124645) (lf 124645))) (node (node (lf 11279883) (lf 214345) (lf 11279883) (lf 11279883)) (node (lf 14641547789) (lf 13768878748724) (lf 14641547789) (lf 14641547789)) (node (lf 54365831) (lf 8177086256685064) (lf 54365831) (lf 54365831)) (node (lf 29152811) (lf 7331428127767588) (lf 29152811) (lf 29152811))) (node (node (lf 28097979017) (lf 13425302336536) (lf 28097979017) (lf 28097979017)) (node (lf 15450533427) (lf 14182014557248) (lf 15450533427) (lf 15450533427)) (node (lf 14321218848908) (lf 14312462645260) (lf 14321218848908) (lf 14321218848908)) (node (lf 16808995381) (lf 6486180168229936) (lf 16808995381) (lf 16808995381))) (node (node (lf 15482395) (lf 17482447125582) (lf 15482395) (lf 15482395)) (node (lf 7664855577) (lf 14527770435622) (lf 7664855577) (lf 7664855577)) (node (lf 60951) (lf 11427313110036) (lf 60951) (lf 60951)) (node (lf 130687) (lf 16380765699132) (lf 130687) (lf 130687)))) (node (node (node (lf 9705989) (lf 204075) (lf 9705989) (lf 9705989)) (node (lf 46484105) (lf 8738252460682270) (lf 46484105) (lf 46484105)) (node (lf 66944671) (lf 16789062871048) (lf 66944671) (lf 66944671)) (node (lf 30724709) (lf 14319194513470) (lf 30724709) (lf 30724709))) (node (node (lf 4830535838627795972) (lf 221525) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 16241464267940) (lf 17070915889204) (lf 16241464267940) (lf 16241464267940)) (node (lf 31325523653) (lf 11015017211916) (lf 31325523653) (lf 31325523653)) (node (lf 6561611424266754092) (lf 7330466323521574) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 76309) (lf 17476666063902) (lf 76309) (lf 76309)) (node (lf 7664330261) (lf 17070111649870) (lf 7664330261) (lf 7664330261)) (node (lf 14321487285390) (lf 10189557213198) (lf 14321487285390) (lf 14321487285390)) (node (lf 31780407) (lf 7331429738380336) (lf 31780407) (lf 31780407))) (node (node (lf 40446092) (lf 6767238535206928) (lf 40446092) (lf 40446092)) (node (lf 65368759) (lf 14526162438192) (lf 65368759) (lf 65368759)) (node (lf 23374361) (lf 7330601346556948) (lf 23374361) (lf 23374361)) (node (lf 33354305) (lf 16799526607932) (lf 33354305) (lf 33354305)))) (node (node (node (lf 69127) (lf 219445) (lf 69127) (lf 69127)) (node (lf 14376785419) (lf 14589768017950) (lf 14376785419) (lf 14376785419)) (node (lf 25954181793) (lf 8174474916549640) (lf 25954181793) (lf 25954181793)) (node (lf 64342693) (lf 6274522567693348) (lf 64342693) (lf 64342693))) (node (node (lf 54338191) (lf 209257) (lf 54338191) (lf 54338191)) (node (lf 44912271) (lf 8740317266225206) (lf 44912271) (lf 44912271)) (node (lf 8177645701663880) (lf 11288800413708) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 29153897) (lf 8317827772620838) (lf 29153897) (lf 29153897))) (node (node (lf 77335) (lf 17479217511478) (lf 77335) (lf 77335)) (node (lf 15719492117) (lf 14522663326732) (lf 15719492117) (lf 15719492117)) (node (lf 54894285) (lf 8315625528123406) (lf 54894285) (lf 54894285)) (node (lf 31779433) (lf 8316180115779634) (lf 31779433) (lf 31779433))) (node (node (lf 42283665) (lf 7191375148781584) (lf 42283665) (lf 42283665)) (node (lf 25684694683) (lf 31193878588) (lf 25684694683) (lf 25684694683)) (node (lf 47643) (lf 8390118246766612) (lf 47643) (lf 47643)) (node (lf 215971) (lf 8390126299830352) (lf 215971) (lf 215971)))) (node (node (node (lf 9804456457) (lf 201023) (lf 9804456457) (lf 9804456457)) (node (lf 6588487181) (lf 7261197895761964) (lf 6588487181) (lf 6588487181)) (node (lf 5840189336935760900) (lf 8175436989231112) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 119401) (lf 6486178557617188) (lf 119401) (lf 119401))) (node (node (lf 10884489741) (lf 201607) (lf 10884489741) (lf 10884489741)) (node (lf 8737020433) (lf 8951011720338490) (lf 8737020433) (lf 8737020433)) (node (lf 5984586550283113540) (lf 8174475453420556) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 53841) (lf 8597654020845610) (lf 53841) (lf 53841))) (node (node (lf 9857674860046344) (lf 17068242825280) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 24878343831) (lf 28364587050) (lf 24878343831) (lf 24878343831)) (node (lf 6128138514200037396) (lf 8389842563551246) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 17143959761080) (lf 15967641958456) (lf 17143959761080) (lf 17143959761080))) (node (node (lf 10280715588487714) (lf 17062862809112) (lf 10280715588487714) (lf 10280715588487714)) (node (lf 16794286645) (lf 5005819820644360) (lf 16794286645) (lf 16794286645)) (node (lf 48671) (lf 16240118650918) (lf 48671) (lf 48671)) (lf 220433))))) (node (node (node (node (node (lf 9733) (lf 211225) (lf 9733) (lf 9733)) (node (lf 60119717) (lf 12527378394136) (lf 60119717) (lf 60119717)) (node (lf 11126791401141300) (lf 9638996088840) (lf 11126791401141300) (lf 11126791401141300)) (node (lf 106656) (lf 14316510158890) (lf 106656) (lf 106656))) (node (node (lf 38081159) (lf 215361) (lf 38081159) (lf 38081159)) (node (lf 8199099917) (lf 14179330202668) (lf 8199099917) (lf 8199099917)) (node (lf 7473132551373956) (lf 13487288907784) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 65393383) (lf 12666411184164) (lf 65393383) (lf 65393383))) (node (node (lf 9575653213214728) (lf 221567) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 90797) (lf 17479744682042) (lf 90797) (lf 90797)) (node (lf 28105348805) (lf 6908250365648908) (lf 28105348805) (lf 28105348805)) (node (lf 30729779) (lf 16240641865770) (lf 30729779) (lf 30729779))) (node (node (lf 21649239701) (lf 17480969944128) (lf 21649239701) (lf 21649239701)) (node (lf 25683650215) (lf 14522669618212) (lf 25683650215) (lf 25683650215)) (node (lf 32939281045) (lf 21513664532) (lf 32939281045) (lf 32939281045)) (node (lf 66975475) (lf 7331843128985656) (lf 66975475) (lf 66975475)))) (node (node (node (lf 83595) (lf 207141) (lf 83595) (lf 83595)) (node (lf 60649127) (lf 11840970053662) (lf 60649127) (lf 60649127)) (node (lf 50691771) (lf 6273006981097480) (lf 50691771) (lf 50691771)) (node (lf 118467) (lf 24738035768) (lf 118467) (lf 118467))) (node (node (lf 53287563) (lf 218445) (lf 53287563) (lf 53287563)) (node (lf 23801976485) (lf 14044563013684) (lf 23801976485) (lf 23801976485)) (node (lf 9816541705) (lf 8389841758244872) (lf 9816541705) (lf 9816541705)) (node (lf 65920747) (lf 8177090014781476) (lf 65920747) (lf 65920747))) (node (node (lf 7330465535302792) (lf 17068642594840) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 5516420955041973266) (lf 17068232601664) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 14919441935) (lf 7331424906542092) (lf 14919441935) (lf 14919441935)) (node (lf 6705727369733253172) (lf 7331017421516848) (lf 6705727369733253172) (lf 6705727369733253172))) (node (node (lf 41760403) (lf 17488084270200) (lf 41760403) (lf 41760403)) (node (lf 8739121689) (lf 28364535850) (lf 8739121689) (lf 8739121689)) (node (lf 111255) (lf 11702191019028) (lf 111255) (lf 111255)) (node (lf 34291441343) (lf 16381571008572) (lf 34291441343) (lf 34291441343)))) (node (node (node (lf 37032581) (lf 219437) (lf 37032581) (lf 37032581)) (node (lf 48587401) (lf 8738527338591262) (lf 48587401) (lf 48587401)) (node (lf 17071677) (lf 6907425195051016) (lf 17071677) (lf 17071677)) (node (lf 30722629) (lf 16383194750032) (lf 30722629) (lf 30722629))) (node (node (lf 45425293) (lf 212315) (lf 45425293) (lf 45425293)) (node (lf 46487207) (lf 34124396596) (lf 46487207) (lf 46487207)) (node (lf 31327621829) (lf 12116139466764) (lf 31327621829) (lf 31327621829)) (node (lf 16317982808236) (lf 8316178505166886) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 11422411269) (lf 23128242220) (lf 11422411269) (lf 11422411269)) (node (lf 7126927893) (lf 17488066181240) (lf 7126927893) (lf 7126927893)) (node (lf 10892384841) (lf 11289068849166) (lf 10892384841) (lf 10892384841)) (node (lf 66974455) (lf 8387373225773104) (lf 66974455) (lf 66974455))) (node (node (lf 10069198377856014) (lf 14587878467600) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 17068248624280) (lf 28366633010) (lf 17068248624280) (lf 17068248624280)) (node (lf 56994505) (lf 8316176089247764) (lf 56994505) (lf 56994505)) (node (lf 62017) (lf 8317830993846334) (lf 62017) (lf 62017)))) (node (node (node (lf 37556871) (lf 198969) (lf 37556871) (lf 37556871)) (node (lf 10492234942923786) (lf 13766999697452) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 25952346272) (lf 6697143594672136) (lf 25952346272) (lf 25952346272)) (node (lf 27577895) (lf 8174478674646052) (lf 27577895) (lf 27577895))) (node (node (lf 54345359) (lf 199029) (lf 54345359) (lf 54345359)) (node (lf 50155151) (lf 7050093540704314) (lf 50155151) (lf 50155151)) (node (lf 54368971) (lf 8314800625960972) (lf 54368971) (lf 54368971)) (node (lf 29151825) (lf 6908254392180778) (lf 29151825) (lf 29151825))) (node (node (lf 40185479) (lf 17068651507770) (lf 40185479) (lf 40185479)) (node (lf 93751) (lf 14526153000972) (lf 93751) (lf 93751)) (node (lf 54893201) (lf 15962004813838) (lf 54893201) (lf 54893201)) (node (lf 33485089513) (lf 15966836652082) (lf 33485089513) (lf 33485089513))) (node (node (lf 25946305169) (lf 14587888969744) (lf 25946305169) (lf 25946305169)) (node (lf 17205419664554) (lf 16383605267518) (lf 17205419664554) (lf 17205419664554)) (node (lf 128723) (lf 12666437398564) (lf 128723) (lf 128723)) (lf 208137)))) (node (node (node (node (lf 9739) (lf 218393) (lf 9739) (lf 9739)) (node (lf 20210784158726) (lf 7261195211407384) (lf 20210784158726) (lf 20210784158726)) (node (lf 8740697655) (lf 8172413332232200) (lf 8740697655) (lf 8740697655)) (node (lf 58983) (lf 16790411339818) (lf 58983) (lf 58983))) (node (node (lf 40182409) (lf 200005) (lf 40182409) (lf 40182409)) (node (lf 6588484109) (lf 17477865633836) (lf 6588484109) (lf 6588484109)) (node (lf 101959) (lf 16373517940744) (lf 101959) (lf 101959)) (node (lf 61197001) (lf 13078728570916) (lf 61197001) (lf 61197001))) (node (node (lf 21647137417) (lf 13213484482576) (lf 21647137417) (lf 21647137417)) (node (lf 50684589) (lf 8950600208781376) (lf 50684589) (lf 50684589)) (node (lf 27567950477) (lf 8385994004389900) (lf 27567950477) (lf 27567950477)) (node (lf 65924851) (lf 8316591358901290) (lf 65924851) (lf 65924851))) (node (node (lf 24870464137) (lf 17069861826636) (lf 24870464137) (lf 24870464137)) (node (lf 8668436978558118) (lf 28362962980) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 16796195850388) (lf 5992633124538388) (lf 16796195850388) (lf 16796195850388)) (node (lf 65918651) (lf 8319479455993912) (lf 65918651) (lf 65918651)))) (node (node (node (lf 6836920372497540) (lf 202023) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 61165221) (lf 12803044304926) (lf 61165221) (lf 61165221)) (node (lf 34276212383) (lf 8313700577454088) (lf 34276212383) (lf 34276212383)) (node (lf 120483) (lf 16792290388024) (lf 120483) (lf 120483))) (node (node (lf 53302923) (lf 215375) (lf 53302923) (lf 53302923)) (node (lf 31855040165) (lf 25802342452) (lf 31855040165) (lf 31855040165)) (node (lf 11964549641) (lf 5780013988191244) (lf 11964549641) (lf 11964549641)) (node (lf 61707947) (lf 8319476771639332) (lf 61707947) (lf 61707947))) (node (node (lf 13380115) (lf 12803741611038) (lf 13380115) (lf 13380115)) (node (lf 12806297306258) (lf 8740319682144328) (lf 12806297306258) (lf 12806297306258)) (node (lf 6020685853485730830) (lf 8317824282959884) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 33350345956) (lf 13080339183664) (lf 33350345956) (lf 33350345956))) (node (node (lf 49100427) (lf 8736188997316624) (lf 49100427) (lf 49100427)) (node (lf 10981929802819608) (lf 15971283161130) (lf 10981929802819608) (lf 10981929802819608)) (node (lf 126663) (lf 6486038971179028) (lf 126663) (lf 126663)) (node (lf 34291178686) (lf 16383181627452) (lf 34291178686) (lf 34291178686)))) (node (node (node (lf 39131781) (lf 197939) (lf 39131781) (lf 39131781)) (node (lf 12668049639560) (lf 7190827272011806) (lf 12668049639560) (lf 12668049639560)) (node (lf 8740172337) (lf 11425702497288) (lf 8740172337) (lf 8740172337)) (node (lf 64344805) (lf 16798732839016) (lf 64344805) (lf 64344805))) (node (node (lf 53811845) (lf 200035) (lf 53811845) (lf 53811845)) (node (lf 50160295) (lf 8949636793922614) (lf 50160295) (lf 50160295)) (node (lf 31325522569) (lf 14315162738700) (lf 31325522569) (lf 31325522569)) (node (lf 122479) (lf 15965226039334) (lf 122479) (lf 122479))) (node (node (lf 9716666118187524) (lf 25812566068) (lf 9716666118187524) (lf 9716666118187524)) (node (lf 8202250773) (lf 28355622920) (lf 8202250773) (lf 8202250773)) (node (lf 10892382737) (lf 11701385712654) (lf 10892382737) (lf 10892382737)) (node (lf 64874167) (lf 8599304093605936) (lf 64874167) (lf 64874167))) (node (node (lf 13078217176214) (lf 12801182561296) (lf 13078217176214) (lf 13078217176214)) (node (lf 8202774059) (lf 16791473536562) (lf 8202774059) (lf 8202774059)) (node (lf 127705) (lf 14313536387092) (lf 127705) (lf 127705)) (node (lf 201607) (lf 8317831799152708) (lf 201607) (lf 201607)))) (node (node (node (lf 39657095) (lf 212283) (lf 39657095) (lf 39657095)) (node (lf 31590275755) (lf 17477865596972) (lf 31590275755) (lf 31590275755)) (node (lf 102083) (lf 8315624722817032) (lf 102083) (lf 102083)) (node (lf 64869095) (lf 12116655366180) (lf 64869095) (lf 64869095))) (node (node (lf 6581132813) (lf 207221) (lf 6581132813) (lf 6581132813)) (node (lf 13080367549582) (lf 8738943413551162) (lf 13080367549582) (lf 13080367549582)) (node (lf 61707915) (lf 8174200575511564) (lf 61707915) (lf 61707915)) (node (lf 29139505) (lf 8385998030921770) (lf 29139505) (lf 29139505))) (node (node (lf 41758343) (lf 17480968371258) (lf 41758343) (lf 41758343)) (node (lf 8470160935) (lf 14522663851022) (lf 8470160935) (lf 8470160935)) (node (lf 109267) (lf 7331837491841038) (lf 109267) (lf 109267)) (node (lf 33484550841) (lf 8598067411450930) (lf 33484550841) (lf 33484550841))) (node (node (lf 26147) (lf 8736602387921944) (lf 26147) (lf 26147)) (node (lf 8740173365) (lf 16246171031632) (lf 8740173365) (lf 8740173365)) (node (lf 128667) (lf 15964972306468) (lf 128667) (lf 128667)) (lf 206093)))) (node (node (node (node (lf 75397) (lf 215327) (lf 75397) (lf 75397)) (node (lf 10351222038742022) (lf 7472851201331224) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 17062723127) (lf 6202225919532040) (lf 17062723127) (lf 17062723127)) (node (lf 6381115388755739682) (lf 14317315465264) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 71179) (lf 209221) (lf 71179) (lf 71179)) (node (lf 14642600461) (lf 17066889342004) (lf 14642600461) (lf 14642600461)) (node (lf 60658375) (lf 8175849306094600) (lf 60658375) (lf 60658375)) (node (lf 29153899) (lf 16239836559396) (lf 29153899) (lf 29153899))) (node (node (lf 28093784717) (lf 19359893008) (lf 28093784717) (lf 28093784717)) (node (lf 7933291059) (lf 8950875086690368) (lf 7933291059) (lf 7933291059)) (node (lf 31864494733) (lf 8316175015505932) (lf 31864494733) (lf 31864494733)) (node (lf 125557) (lf 8317828309491754) (lf 125557) (lf 125557))) (node (node (lf 7612490269928584) (lf 17070130262094) (lf 7612490269928584) (lf 7612490269928584)) (node (lf 8668436843023510) (lf 14522670142502) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 42567) (lf 6696320571557908) (lf 42567) (lf 42567)) (node (lf 32815677) (lf 14319173532732) (lf 32815677) (lf 32815677)))) (node (node (node (lf 9703941) (lf 197931) (lf 9703941) (lf 9703941)) (node (lf 61174439) (lf 21238933534) (lf 61174439) (lf 61174439)) (node (lf 66944699) (lf 21510518792) (lf 66944699) (lf 66944699)) (node (lf 8530729332999330) (lf 31717382204) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 10346570253) (lf 212309) (lf 10346570253) (lf 10346570253)) (node (lf 31856089741) (lf 26876088372) (lf 31856089741) (lf 31856089741)) (node (lf 5912387943877872648) (lf 6694807669316620) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 32823853) (lf 11704606938150) (lf 32823853) (lf 32823853))) (node (node (lf 47001235) (lf 17068644167710) (lf 47001235) (lf 47001235)) (node (lf 8527424342803602) (lf 14595942033484) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 28105870991) (lf 8389842295115788) (lf 28105870991) (lf 28105870991)) (node (lf 33350338772) (lf 16241447172144) (lf 33350338772) (lf 33350338772))) (node (node (lf 42281613) (lf 7047751441333264) (lf 42281613) (lf 42281613)) (node (lf 10985779033827352) (lf 14524551819312) (lf 10985779033827352) (lf 10985779033827352)) (node (lf 111193) (lf 6486176410133524) (lf 111193) (lf 111193)) (node (lf 65149) (lf 16798721298492) (lf 65149) (lf 65149)))) (node (node (node (lf 51718789) (lf 211253) (lf 51718789) (lf 51718789)) (node (lf 15967660887176) (lf 8950045889560606) (lf 15967660887176) (lf 15967660887176)) (node (lf 11263474171670576) (lf 6485625043702792) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 62245573) (lf 7329778860313636) (lf 62245573) (lf 62245573))) (node (node (lf 10611335695) (lf 199017) (lf 10611335695) (lf 10611335695)) (node (lf 62750385) (lf 8950049110786102) (lf 62750385) (lf 62750385)) (node (lf 7614145052117128) (lf 6203738284902412) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62770895) (lf 8316590822030374) (lf 62770895) (lf 62770895))) (node (node (lf 55915157) (lf 34134096948) (lf 55915157) (lf 55915157)) (node (lf 15718443541) (lf 16795907975176) (lf 15718443541) (lf 15718443541)) (node (lf 21273105) (lf 6908250634084366) (lf 21273105) (lf 21273105)) (node (lf 8953906156129462) (lf 8390122004863024) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 42286737) (lf 8738937776406544) (lf 42286737) (lf 42286737)) (node (lf 5660817894048293914) (lf 16246164740152) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 65385113) (lf 16787446986772) (lf 65385113) (lf 65385113)) (node (lf 206083) (lf 8319482677219408) (lf 206083) (lf 206083)))) (node (node (node (lf 6977933276680327) (lf 203069) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 88621) (lf 12804940657708) (lf 88621) (lf 88621)) (node (lf 13578312261) (lf 12662653087752) (lf 13578312261) (lf 13578312261)) (node (lf 62770887) (lf 8174890991509540) (lf 62770887) (lf 62770887))) (node (node (lf 10884489743) (lf 215971) (lf 10884489743) (lf 10884489743)) (node (lf 16380783053966) (lf 13768892387386) (lf 16380783053966) (lf 16380783053966)) (node (lf 10891856397) (lf 11701117277196) (lf 10891856397) (lf 10891856397)) (node (lf 55889) (lf 8597241703982122) (lf 55889) (lf 55889))) (node (node (lf 78361) (lf 14044996081728) (lf 78361) (lf 78361)) (node (lf 5588619561984085014) (lf 14523739169812) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 109141) (lf 8317824551395342) (lf 109141) (lf 109141)) (node (lf 17144231342264) (lf 13081412925496) (lf 17144231342264) (lf 17144231342264))) (node (node (lf 91811) (lf 12527360043032) (lf 91811) (lf 91811)) (node (lf 16793237045) (lf 16798746208360) (lf 16793237045) (lf 16793237045)) (node (lf 32815693) (lf 12116950016038) (lf 32815693) (lf 32815693)) (lf 213265)))) (node (node (node (node (lf 75399) (lf 198949) (lf 75399) (lf 75399)) (node (lf 48057991) (lf 8740313239693336) (lf 48057991) (lf 48057991)) (node (lf 17062196767) (lf 7328125834763272) (lf 17062196767) (lf 17062196767)) (node (lf 117443) (lf 23932729394) (lf 117443) (lf 117443))) (node (node (lf 19668491) (lf 216393) (lf 19668491) (lf 19668491)) (node (lf 14645746189) (lf 14181197182004) (lf 14645746189) (lf 14645746189)) (node (lf 60657287) (lf 8317823746088968) (lf 60657287) (lf 60657287)) (node (lf 62773995) (lf 8316590553594916) (lf 62773995) (lf 62773995))) (node (node (lf 28097987217) (lf 13216056901656) (lf 28097987217) (lf 28097987217)) (node (lf 15450531347) (lf 8951012525644864) (lf 15450531347) (lf 15450531347)) (node (lf 16245767640204) (lf 15961736378380) (lf 16245767640204) (lf 16245767640204)) (node (lf 16271059509) (lf 12255704933424) (lf 16271059509) (lf 16271059509))) (node (node (lf 81563) (lf 17070935568468) (lf 81563) (lf 81563)) (node (lf 16255315509) (lf 16246160021542) (lf 16255315509) (lf 16255315509)) (node (lf 6165082517612825622) (lf 8314939138657300) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 33349183) (lf 16793084132412) (lf 33349183) (lf 33349183)))) (node (node (node (lf 18094597) (lf 207147) (lf 18094597) (lf 18094597)) (node (lf 61170341) (lf 12528183700510) (lf 61170341) (lf 61170341)) (node (lf 8950050334534814) (lf 5992631513925640) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 27576901) (lf 16244145182788) (lf 27576901) (lf 27576901))) (node (node (lf 9434640309031940) (lf 210263) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 8315629705185420) (lf 28486707252) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 27030030985) (lf 10189288777740) (lf 27030030985) (lf 27030030985)) (node (lf 31871310509) (lf 8174891259944998) (lf 31871310509) (lf 31871310509))) (node (node (lf 11415071251) (lf 17480961031198) (lf 11415071251) (lf 11415071251)) (node (lf 15718443571) (lf 17482429036622) (lf 15718443571) (lf 15718443571)) (node (lf 16383207117966) (lf 12116139991054) (lf 16383207117966) (lf 16383207117966)) (node (lf 31254071) (lf 8316592164207664) (lf 31254071) (lf 31254071))) (node (node (lf 42018956) (lf 11839109879824) (lf 42018956) (lf 42018956)) (node (lf 33468804761) (lf 14527773057072) (lf 33468804761) (lf 33468804761)) (node (lf 31765065) (lf 8315763772384276) (lf 31765065) (lf 31765065)) (node (lf 65089) (lf 7331843934292030) (lf 65089) (lf 65089)))) (node (node (node (lf 3936775) (lf 220469) (lf 3936775) (lf 3936775)) (node (lf 10488934528992266) (lf 17063669198878) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 25952608929) (lf 8315212405953544) (lf 25952608929) (lf 25952608929)) (node (lf 60132005) (lf 6485628801799204) (lf 60132005) (lf 60132005))) (node (node (lf 41754251) (lf 203117) (lf 41754251) (lf 41754251)) (node (lf 62740135) (lf 8951423500331062) (lf 62740135) (lf 62740135)) (node (lf 8177645701662856) (lf 6696319497816076) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 56941) (lf 8319477040074790) (lf 56941) (lf 56941))) (node (node (lf 8139287) (lf 13219146793018) (lf 8139287) (lf 8139287)) (node (lf 15717386773) (lf 14523468636172) (lf 15717386773) (lf 15717386773)) (node (lf 54894281) (lf 12251141530638) (lf 54894281) (lf 54894281)) (node (lf 31779385) (lf 8597655094587442) (lf 31779385) (lf 31779385))) (node (node (lf 50676377) (lf 7261743893483536) (lf 50676377) (lf 50676377)) (node (lf 33738815147) (lf 31730751548) (lf 33738815147) (lf 33738815147)) (node (lf 38427) (lf 8601224480872468) (lf 38427) (lf 38427)) (node (lf 222127) (lf 8601232533936208) (lf 222127) (lf 222127)))) (node (node (node (lf 9290325648739332) (lf 203071) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 14642600491) (lf 7472304129867820) (lf 14642600491) (lf 14642600491)) (node (lf 28642218693) (lf 8316174478635016) (lf 28642218693) (lf 28642218693)) (node (lf 27576905) (lf 12254094320676) (lf 27576905) (lf 27576905))) (node (node (lf 10884489737) (lf 211325) (lf 10884489737) (lf 10884489737)) (node (lf 17064493) (lf 8740317803096122) (lf 17064493) (lf 17064493)) (node (lf 5984022775292528652) (lf 8315212942824460) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 53809) (lf 13079533877290) (lf 53809) (lf 53809))) (node (node (lf 9857679021583380) (lf 17068653080640) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 33200369331) (lf 28366159920) (lf 33200369331) (lf 33200369331)) (node (lf 6128983214411523092) (lf 8390117441460238) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 128635) (lf 16242520913976) (lf 128635) (lf 128635))) (node (node (lf 10280714512909316) (lf 20433627160) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 16794286637) (lf 11013942417416) (lf 16794286637) (lf 16794286637)) (node (lf 56992417) (lf 12117486886954) (lf 56992417) (lf 56992417)) (lf 198933))))) (node (node (node (node (node (lf 5639) (lf 213273) (lf 5639) (lf 5639)) (node (lf 60115589) (lf 6768201681630232) (lf 60115589) (lf 60115589)) (node (lf 11126790997698604) (lf 6694669693491208) (lf 11126790997698604) (lf 11126790997698604)) (node (lf 52837) (lf 15965777612842) (lf 52837) (lf 52837))) (node (node (lf 40178311) (lf 219457) (lf 40178311) (lf 40178311)) (node (lf 14645746219) (lf 14591647066156) (lf 14645746219) (lf 14645746219)) (node (lf 8036082504795268) (lf 14311925774344) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 61198025) (lf 7331015810904100) (lf 61198025) (lf 61198025))) (node (node (lf 28089589389) (lf 19341002256) (lf 28089589389) (lf 28089589389)) (node (lf 98993) (lf 7261750335934528) (lf 98993) (lf 98993)) (node (lf 31864494795) (lf 7330462833860620) (lf 31864494795) (lf 31864494795)) (node (lf 64875251) (lf 16378081343530) (lf 64875251) (lf 64875251))) (node (node (lf 24870465173) (lf 17069324955720) (lf 24870465173) (lf 24870465173)) (node (lf 25683650199) (lf 14523474927652) (lf 25683650199) (lf 25683650199)) (node (lf 16796599297220) (lf 14315164835860) (lf 16796599297220) (lf 16796599297220)) (node (lf 66975467) (lf 8317005554812984) (lf 66975467) (lf 66975467)))) (node (node (node (lf 99979) (lf 208165) (lf 99979) (lf 99979)) (node (lf 46485157) (lf 6767240414255134) (lf 46485157) (lf 46485157)) (node (lf 34276212411) (lf 6484113215203336) (lf 34276212411) (lf 34276212411)) (node (lf 118435) (lf 14318389207096) (lf 118435) (lf 118435))) (node (node (lf 40705675) (lf 221517) (lf 40705675) (lf 40705675)) (node (lf 23801976461) (lf 14182002491444) (lf 23801976461) (lf 23801976461)) (node (lf 14112034313) (lf 8600947992350728) (lf 14112034313) (lf 14112034313)) (node (lf 62772939) (lf 8317827504185380) (lf 62772939) (lf 62772939))) (node (node (lf 7330465535301768) (lf 21917399064) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 25146779283) (lf 8953898743689280) (lf 25146779283) (lf 25146779283)) (node (lf 6020685853485732934) (lf 8316587332369420) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 33484564181) (lf 8175442357940272) (lf 33484564181) (lf 33484564181))) (node (node (lf 41760395) (lf 34134097020) (lf 41760395) (lf 41760395)) (node (lf 16257413685) (lf 14525355555882) (lf 16257413685) (lf 16257413685)) (node (lf 108231) (lf 8315214016566292) (lf 108231) (lf 108231)) (node (lf 34290392767) (lf 16793889441852) (lf 34290392767) (lf 34290392767)))) (node (node (node (lf 39129733) (lf 198961) (lf 39129733) (lf 39129733)) (node (lf 61174449) (lf 12803061609502) (lf 61174449) (lf 61174449)) (node (lf 8740696625) (lf 7329637663262728) (lf 8740696625) (lf 8740696625)) (node (lf 30722597) (lf 16795511613520) (lf 30722597) (lf 30722597))) (node (node (lf 53813901) (lf 218459) (lf 53813901) (lf 53813901)) (node (lf 50160299) (lf 6768205708162102) (lf 50160299) (lf 50160299)) (node (lf 28104297097) (lf 12665895284748) (lf 28104297097) (lf 28104297097)) (node (lf 31871047852) (lf 13078997006374) (lf 31871047852) (lf 31871047852))) (node (node (lf 9714463336047620) (lf 26217609260) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 15717393957) (lf 14522662278152) (lf 15717393957) (lf 15717393957)) (node (lf 21274189) (lf 7329638468569102) (lf 21274189) (lf 21274189)) (node (lf 65400551) (lf 8177091625394224) (lf 65400551) (lf 65400551))) (node (node (lf 5155429569463331854) (lf 19359885328) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 95803) (lf 14526162962482) (lf 95803) (lf 95803)) (node (lf 65385173) (lf 8597651068055572) (lf 65385173) (lf 65385173)) (node (lf 197891) (lf 8388199738548286) (lf 197891) (lf 197891)))) (node (node (node (lf 39654023) (lf 201017) (lf 39654023) (lf 39654023)) (node (lf 49109675) (lf 14041878652972) (lf 49109675) (lf 49109675)) (node (lf 35395) (lf 6908249828777992) (lf 35395) (lf 35395)) (node (lf 29150759) (lf 8315216164049956) (lf 29150759) (lf 29150759))) (node (node (lf 7258857692533894) (lf 200053) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 62750375) (lf 7190831030108218) (lf 62750375) (lf 62750375)) (node (lf 61709003) (lf 8385169370662924) (lf 61709003) (lf 61709003)) (node (lf 29151793) (lf 7330466860392490) (lf 29151793) (lf 29151793))) (node (node (lf 48050839) (lf 25007290426) (lf 48050839) (lf 48050839)) (node (lf 8470687283) (lf 14527763619852) (lf 8470687283) (lf 8470687283)) (node (lf 54891153) (lf 16236883769358) (lf 54891153) (lf 54891153)) (node (lf 33485089465) (lf 16241715607602) (lf 33485089465) (lf 33485089465))) (node (node (lf 18979) (lf 17061790150672) (lf 18979) (lf 18979)) (node (lf 17205419664538) (lf 14527778299972) (lf 17205419664538) (lf 17205419664538)) (node (lf 108187) (lf 22053681188) (lf 108187) (lf 108187)) (lf 198925)))) (node (node (node (node (lf 4650039322884967428) (lf 220441) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 20217230544418) (lf 8738938850148376) (lf 20217230544418) (lf 20217230544418)) (node (lf 8740697631) (lf 8313150821636104) (lf 8740697631) (lf 8740697631)) (node (lf 52803) (lf 23664293936) (lf 52803) (lf 52803))) (node (node (lf 52765321) (lf 202053) (lf 52765321) (lf 52765321)) (node (lf 14642600485) (lf 12806265531444) (lf 14642600485) (lf 14642600485)) (node (lf 20746823) (lf 16785836374024) (lf 20746823) (lf 20746823)) (node (lf 65393353) (lf 13491047004196) (lf 65393353) (lf 65393353))) (node (node (lf 23794621065) (lf 13426105548816) (lf 23794621065) (lf 23794621065)) (node (lf 46488209) (lf 7473131447949376) (lf 46488209) (lf 46488209)) (node (lf 31863445133) (lf 12250873095180) (lf 31863445133) (lf 31863445133)) (node (lf 64874163) (lf 7331841249937450) (lf 64874163) (lf 64874163))) (node (node (lf 24872563337) (lf 27431598156) (lf 24872563337) (lf 24872563337)) (node (lf 8668436978558102) (lf 22036641828) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 48729) (lf 6274108103346196) (lf 48729) (lf 48729)) (node (lf 17488499299514) (lf 8390123078604856) (lf 17488499299514) (lf 17488499299514)))) (node (node (node (lf 68101) (lf 204071) (lf 68101) (lf 68101)) (node (lf 48587431) (lf 13215362738206) (lf 48587431) (lf 48587431)) (node (lf 50165431) (lf 11703821554696) (lf 50165431) (lf 50165431)) (node (lf 124611) (lf 26348652604) (lf 124611) (lf 124611))) (node (node (lf 7118946179815563) (lf 216399) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 31855040141) (lf 17480549957684) (lf 31855040141) (lf 31855040141)) (node (lf 14112033289) (lf 5991120222297100) (lf 14112033289) (lf 14112033289)) (node (lf 8812479994762410) (lf 8390120394250276) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 39660179) (lf 13425303909406) (lf 39660179) (lf 39660179)) (node (lf 16655125669538) (lf 17069306343496) (lf 16655125669538) (lf 16655125669538)) (node (lf 32132931275) (lf 8388193027661836) (lf 32132931275) (lf 32132931275)) (node (lf 33350345940) (lf 13492657616944) (lf 33350345940) (lf 33350345940))) (node (node (lf 42284693) (lf 10464720334864) (lf 42284693) (lf 42284693)) (node (lf 10985779033828404) (lf 16246161070122) (lf 10985779033828404) (lf 10985779033828404)) (node (lf 102039) (lf 12114507882516) (lf 102039) (lf 102039)) (node (lf 34290130110) (lf 16795500060732) (lf 34290130110) (lf 34290130110)))) (node (node (node (lf 43326085) (lf 199987) (lf 43326085) (lf 43326085)) (node (lf 15967660887204) (lf 7472302250819614) (lf 15967660887204) (lf 15967660887204)) (node (lf 17070649) (lf 7329775102217224) (lf 17070649) (lf 17070649)) (node (lf 61196997) (lf 16386952846444) (lf 61196997) (lf 61196997))) (node (node (lf 53828237) (lf 202083) (lf 53828237) (lf 53828237)) (node (lf 46485135) (lf 7261199237939254) (lf 46485135) (lf 46485135)) (node (lf 31329723081) (lf 15964430192652) (lf 31329723081) (lf 31329723081)) (node (lf 33349199) (lf 16240104994854) (lf 33349199) (lf 33349199))) (node (node (lf 40184467) (lf 27700010036) (lf 40184467) (lf 40184467)) (node (lf 15719494197) (lf 14527762571272) (lf 15719494197) (lf 15719494197)) (node (lf 21274129) (lf 8315213211259918) (lf 21274129) (lf 21274129)) (node (lf 66973415) (lf 8319478382252080) (lf 66973415) (lf 66973415))) (node (node (lf 13078217176206) (lf 8949631693648912) (lf 13078217176206) (lf 13078217176206)) (node (lf 8471209515) (lf 28368205880) (lf 8471209515) (lf 8471209515)) (node (lf 111257) (lf 15962810120212) (lf 111257) (lf 111257)) (node (lf 201987) (lf 8599306777960516) (lf 201987) (lf 201987)))) (node (node (node (lf 43851399) (lf 215355) (lf 43851399) (lf 43851399)) (node (lf 49108619) (lf 6767929488075820) (lf 49108619) (lf 49108619)) (node (lf 104131) (lf 8385993467518984) (lf 104131) (lf 104131)) (node (lf 61198023) (lf 6697147352768548) (lf 61198023) (lf 61198023))) (node (node (lf 10876100109) (lf 203659) (lf 10876100109) (lf 10876100109)) (node (lf 16380783056038) (lf 13219136569402) (lf 16380783056038) (lf 16380783056038)) (node (lf 8247326714725514) (lf 6204150601765900) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 55913) (lf 6486179362923562) (lf 55913) (lf 55913))) (node (node (lf 48053911) (lf 13769707917376) (lf 48053911) (lf 48053911)) (node (lf 5586648824694721558) (lf 16246153730062) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 108227) (lf 8316999917668366) (lf 108227) (lf 108227)) (node (lf 33481405113) (lf 7331842323679282) (lf 33481405113) (lf 33481405113))) (node (node (lf 84643) (lf 10878110940184) (lf 84643) (lf 84643)) (node (lf 8740173357) (lf 16383609986128) (lf 8740173357) (lf 8740173357)) (node (lf 33609585818) (lf 16239850215460) (lf 33609585818) (lf 33609585818)) (lf 208141)))) (node (node (node (node (lf 83589) (lf 217375) (lf 83589) (lf 83589)) (node (lf 93863) (lf 13764328984600) (lf 93863) (lf 93863)) (node (lf 17062723103) (lf 6483700898339848) (lf 17062723103) (lf 17062723103)) (node (lf 118501) (lf 15966582919216) (lf 118501) (lf 118501))) (node (node (lf 3938827) (lf 206151) (lf 3938827) (lf 3938827)) (node (lf 8199096845) (lf 24460160052) (lf 8199096845) (lf 8199096845)) (node (lf 52792967) (lf 7331836686534664) (lf 52792967) (lf 52792967)) (node (lf 28628555) (lf 16377276037156) (lf 28628555) (lf 28628555))) (node (node (lf 28097979021) (lf 26210269200) (lf 28097979021) (lf 28097979021)) (node (lf 15449483827) (lf 7473268886903872) (lf 15449483827) (lf 15449483827)) (node (lf 31863442061) (lf 13075507345420) (lf 31863442061) (lf 31863442061)) (node (lf 16271074901) (lf 8319477576945706) (lf 16271074901) (lf 16271074901))) (node (node (lf 7612490269927560) (lf 27700033614) (lf 7612490269927560) (lf 7612490269927560)) (node (lf 94777) (lf 28363487270) (lf 94777) (lf 94777)) (node (lf 60999) (lf 7329639273875476) (lf 60999) (lf 60999)) (node (lf 16807942717) (lf 15968447265852) (lf 16807942717) (lf 16807942717)))) (node (node (node (lf 18092549) (lf 199979) (lf 18092549) (lf 18092549)) (node (lf 61165193) (lf 6556821374921758) (lf 61165193) (lf 61165193)) (node (lf 50163359) (lf 14315161690120) (lf 50163359) (lf 50163359)) (node (lf 117349) (lf 31985818684) (lf 117349) (lf 117349))) (node (node (lf 9432437527680004) (lf 217429) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 31855037069) (lf 27412961332) (lf 31855037069) (lf 31855037069)) (node (lf 5912387943877871624) (lf 7328126371634188) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 28613165) (lf 8315216432485414) (lf 28613165) (lf 28613165))) (node (node (lf 47003283) (lf 21918971934) (lf 47003283) (lf 47003283)) (node (lf 8202250803) (lf 17069843214412) (lf 8202250803) (lf 8202250803)) (node (lf 32132931215) (lf 8390117173024780) (lf 32132931215) (lf 32132931215)) (node (lf 31780467) (lf 16378886649904) (lf 31780467) (lf 31780467))) (node (node (lf 42022036) (lf 10877037198352) (lf 42022036) (lf 42022036)) (node (lf 50688695) (lf 28366108720) (lf 50688695) (lf 50688695)) (node (lf 23374409) (lf 12251946837012) (lf 23374409) (lf 23374409)) (node (lf 33356353) (lf 16386939738172) (lf 33356353) (lf 33356353)))) (node (node (node (lf 51726981) (lf 212277) (lf 51726981) (lf 51726981)) (node (lf 15967660886152) (lf 14040012199966) (lf 15967660886152) (lf 15967660886152)) (node (lf 25954185905) (lf 11700580406280) (lf 25954185905) (lf 25954185905)) (node (lf 62245541) (lf 8314941286140964) (lf 62245541) (lf 62245541))) (node (node (lf 9505142734590982) (lf 201065) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 62743183) (lf 13768355516470) (lf 62743183) (lf 62743183)) (node (lf 8177095005538440) (lf 6274107029604364) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 66969295) (lf 7331840713066534) (lf 66969295) (lf 66969295))) (node (node (lf 55913093) (lf 12806293058614) (lf 55913093) (lf 55913093)) (node (lf 8201194005) (lf 14521858017292) (lf 8201194005) (lf 8201194005)) (node (lf 21271057) (lf 7330463102296078) (lf 21271057) (lf 21271057)) (node (lf 127609) (lf 8601228238968880) (lf 127609) (lf 127609))) (node (node (lf 50676383) (lf 13213499424784) (lf 50676383) (lf 50676383)) (node (lf 25684698795) (lf 28371355708) (lf 25684698795) (lf 25684698795)) (node (lf 48733) (lf 8317000722974740) (lf 48733) (lf 48733)) (node (lf 207763) (lf 8389851421921360) (lf 207763) (lf 207763)))) (node (node (node (lf 70153) (lf 205117) (lf 70153) (lf 70153)) (node (lf 6588487205) (lf 7050091661656108) (lf 6588487205) (lf 6588487205)) (node (lf 5840188786643076100) (lf 6908799584595976) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 62770855) (lf 8315628480913444) (lf 62770855) (lf 62770855))) (node (node (lf 6581131785) (lf 221561) (lf 6581131785) (lf 6581131785)) (node (lf 16380781481102) (lf 14043770296378) (lf 16380781481102) (lf 16380781481102)) (node (lf 14651005453) (lf 6696731814679564) (lf 14651005453) (lf 14651005453)) (node (lf 55857) (lf 12667216490538) (lf 55857) (lf 55857))) (node (node (lf 7656974857) (lf 14182024780864) (lf 7656974857) (lf 7656974857)) (node (lf 25684176563) (lf 28358768660) (lf 25684176563) (lf 25684176563)) (node (lf 15725791765) (lf 8388193296097294) (lf 15725791765) (lf 15725791765)) (node (lf 8777846451450040) (lf 13493731358776) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 84517) (lf 13214557431832) (lf 84517) (lf 84517)) (node (lf 16793237037) (lf 16386966215788) (lf 16793237037) (lf 16793237037)) (node (lf 48719) (lf 22322116646) (lf 48719) (lf 48719)) (lf 215313)))) (node (node (node (node (lf 83591) (lf 199973) (lf 83591) (lf 83591)) (node (lf 60649127) (lf 17062863892504) (lf 60649127) (lf 60649127)) (node (lf 17062194719) (lf 8172550771186696) (lf 17062194719) (lf 17062194719)) (node (lf 117411) (lf 14317583900722) (lf 117411) (lf 117411))) (node (node (lf 37558923) (lf 211277) (lf 37558923) (lf 37558923)) (node (lf 5406433919755634700) (lf 14593515615284) (lf 5406433919755634700) (lf 5406433919755634700)) (node (lf 8106588688450694) (lf 8388192490790920) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 65919723) (lf 8598065532402724) (lf 65919723) (lf 65919723))) (node (node (lf 6203464102779016) (lf 13426107645976) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 5514450355327091730) (lf 8740318608402496) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 16245364197516) (lf 16236615333900) (lf 16245364197516) (lf 16245364197516)) (node (lf 16807930421) (lf 8315767530480688) (lf 16807930421) (lf 16807930421))) (node (node (lf 79507) (lf 33328789624) (lf 79507) (lf 79507)) (node (lf 8739122713) (lf 14523476500522) (lf 8739122713) (lf 8739122713)) (node (lf 111315) (lf 6204151675507732) (lf 111315) (lf 111315)) (node (lf 6885977045520137278) (lf 14319978842172) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 9710085) (lf 208171) (lf 9710085) (lf 9710085)) (node (lf 48581257) (lf 8949358694788126) (lf 48581257) (lf 48581257)) (node (lf 98881) (lf 6203737748031496) (lf 98881) (lf 98881)) (node (lf 27576869) (lf 16793901000772) (lf 27576869) (lf 27576869))) (node (node (lf 9434640309819908) (lf 214359) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 16241464267916) (lf 17483234322484) (lf 16241464267916) (lf 16241464267916)) (node (lf 31327621831) (lf 11291505739788) (lf 31327621831) (lf 31327621831)) (node (lf 31869737645) (lf 8315628749348902) (lf 31869737645) (lf 31869737645))) (node (node (lf 11422411283) (lf 23103039532) (lf 11422411283) (lf 11422411283)) (node (lf 8201201189) (lf 17070916956244) (lf 8201201189) (lf 8201201189)) (node (lf 16383207115918) (lf 21512091662) (lf 16383207115918) (lf 16383207115918)) (node (lf 33353271) (lf 7331842055243824) (lf 33353271) (lf 33353271))) (node (node (lf 10069194215795726) (lf 12526286301200) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 50688665) (lf 15971284734000) (lf 50688665) (lf 50688665)) (node (lf 23368217) (lf 8597238751192084) (lf 23368217) (lf 23368217)) (node (lf 64121) (lf 8176268870715454) (lf 64121) (lf 64121)))) (node (node (node (lf 10228231) (lf 210231) (lf 10228231) (lf 10228231)) (node (lf 10492234943190562) (lf 17475986585630) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 25953923248) (lf 6274931126460424) (lf 25953923248) (lf 25953923248)) (node (lf 8601235784829092) (lf 11704338502692) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 54337163) (lf 209261) (lf 54337163) (lf 54337163)) (node (lf 50157199) (lf 17066890424374) (lf 50157199) (lf 50157199)) (node (lf 104011) (lf 6907425731921932) (lf 104011) (lf 104011)) (node (lf 29153873) (lf 8390120662685734) (lf 29153873) (lf 29153873))) (node (node (lf 14430743) (lf 13426116558906) (lf 14430743) (lf 14430743)) (node (lf 5552520258781471780) (lf 14523737072652) (lf 5552520258781471780) (lf 5552520258781471780)) (node (lf 54894225) (lf 12663458394126) (lf 54894225) (lf 54894225)) (node (lf 16271069753) (lf 13080607619122) (lf 16271069753) (lf 16271069753))) (node (node (lf 82585) (lf 13763255242768) (lf 82585) (lf 82585)) (node (lf 25145726619) (lf 32804497468) (lf 25145726619) (lf 25145726619)) (node (lf 63003) (lf 11704364717092) (lf 63003) (lf 63003)) (node (lf 198921) (lf 8390129521055848) (lf 198921) (lf 198921)))) (node (node (node (lf 4758336132710927364) (lf 209815) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 8199099941) (lf 8738941534502956) (lf 8199099941) (lf 8199099941)) (node (lf 30789702341) (lf 8386543223336968) (lf 30789702341) (lf 30789702341)) (node (lf 31773257) (lf 6697284791723044) (lf 31773257) (lf 31773257))) (node (node (lf 9575649051678728) (lf 213919) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 12868113) (lf 14593526114362) (lf 12868113) (lf 12868113)) (node (lf 5984585725245949964) (lf 8385581687526412) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 27566641) (lf 13491852310570) (lf 27566641) (lf 27566641))) (node (node (lf 5047131659050690568) (lf 25812596800) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 25684176551) (lf 55394364) (lf 25684176551) (lf 25684176551)) (node (lf 6128982939130169364) (lf 11291507836948) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 32831035) (lf 16379960391736) (lf 32831035) (lf 32831035))) (node (node (lf 10280715586651140) (lf 6556820569615384) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 16793233965) (lf 5779876012365832) (lf 16793233965) (lf 16793233965)) (node (lf 110800) (lf 12667242704938) (lf 110800) (lf 110800)) (lf 199957))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4158422005800e00090723e8919e41a8f923f3a052639a05e18b8406102840e15b990e60586821a19856650a10664ba0022788179841cfce31e8c2a349a10305e89e236060ef81498e683b80a6615a0ff1a0990d83be05263983de1048cb66508686643608b3e890594a0c3de1048cba64b8cae64e880a634981629089f24a0507f8388d3241f91a730a8fb2469440f20298d20f784ea103a08a62c440f13a880a63483de103841232ba0ee64e440f13a880a634809e103981614a993a83ecd4636160f713a880a63483de0098146104981632b852a64e60670f7867619e9856819994183cc66e64360670298cb6104605320298d20f7a06661580a681484123288cae813993583bc52664360e334c84bd814c80a634a05263c8482835cdfa64d605381998560f7a0527f18e168156053814a0d662c840a13aa0666158266029880a634969e1b28652816906a3e48fce432a0e215b990e605869e22681326508e5a3ab87660ba82b22c2834664b807a05e89e283acd82839cd3e3508bdd838d93a837c80a37b98d1836c8f264b605b13a880a81698d1814e0d6819985609983de81f865a65086ca817a05263c605f62c84ea202a05e63460d78199856099880a63483de156990e64e84ce81f865a650869e3cb98f21db86ee649888657760d341491f242360cb0b88725830c69a82cd8f21208de664d60ab82a8cb665086b664360ab0f78412009802a82a866631484e582ac3de104809e09d87be0dd608b13d84fa605993a027a0a981dc3de32d8e16104802a198606781998f212099362028dfa634605f11484826279936332841e4158f9a41ba05b47384be6058d3215b9939473c13213d84b9202c3de182a05a20250fb4158e4b47d906d202c44e6438e4a649880a6508cb618283de43e878e1e4a05e63950fb6278e4a64991ce62c847263c88821b583d2165859264f983a33380c210a905a3e890fa3ce8841474c3461f351cf182847263c8e4a6498882627880a6508cb60f483de1e58fa6439c132142880212ea0b643951cb0f78411392d90e39291ca16398b1472c80a6508cb618283de1428fa7605809e1044e4b11ca03281d860a531480b62791ca202847a64d480b6438f2211c98f23af8c76822985633291ce34089428308e4a4758fa644891d23e890ea82c98e6202a0c9833c8d602b8cba24360cb182a0ca3779939832ccae3628d3a371993d202e08a61589e2202992e233808223d480b18284720f78cba377993a202a0c73148d85830caea2bb992e82fc8d602b8cba24451cf182847263c8ebe31da08a61583de46b8f9a473a0be392480b64386ca28b981680c880a204878e142866a62c804635184e5472e08a615860a0f791ca82fcaee82f51cb627860a0f791ca82fd92e02b8cba10451cb8229856020847a64d8cca182847263c8ebe0f491ca3e4a0bb414841d472c8ce31d911647288f639289e23598d8e64e4faf3eb900582dd1f241a60b311c98f21b483d2382a08a615825a191909e3e6905611e9936332841d822c60a0f780a6822a0af64ea0ab32b8411829d056828d1f6427609f089986d822e08a826d816825c36a61b608b822853a64360930048645822c0a6182847263c83de1048cb6650a08a643608f2d28725822cf2e1a794d5821dffa0dd4fdb4648fd9820cb8a2c5511f3f591de447607f385866581ec132144817981dc8b661b6073477904181bcc8601f840181acd5a05684e5816e05a615a06611c98f1819c69a643606332da05f385866600a8411816c0a6104847232d98f2815d942814c69e64352834a0841232ba04f3799939812c65a197802a30d8411365cb863004d8f3638c3236560470f580c210860433f9a03f481902180ecf7e3dc8f8a59460372ce902a47a917d595ce1639853bb623990e1ab98554edd3ba2ab8aa24ed53bb59593b62a393b9595caaa2a796557c1e0367c1888a7bc6037224889e7ca6033643889e63c53c30fa833e0d186654edd3c22a593b580bc0be332842180ac4aa1268ca234860270568bdd44ed1c644e60232e58ace300601f2b68b862d9601b2e68c05805cab62728a750e5c33a0e55ca30f483ce0f59ca1804c99225d8b65793de4e37f8df27c65e4f7938de2794600f7ff8db1802cb662f78e1a31a8f0e3aa60071f589bb3c68f1631a434f0d3805926bc9ba2d089ad800c8d62c28cb22455fff3538d4a2f75ffb0cf83420164ba72e983297fdd1fe45a49fb27089f97fccb962ae8bfd7fbc9262ae8a757facf123d65fe72b08bfd1f2cf1238886651ded02248190090cbc77a2ea83290c8c32e2d283211f1c7ca2f687c57f8cc9a3485fdf1cc881a7f6c62a1b94baf3728dbe7d84b1f2b58b1e2eb8af90e6c33a0e653f74fd9fda568873655553f750794061cc93f57f6c74a1cf95297f5d93e64e8dc26344143050814a2f75fd33168c327f3c0a61045fcb0f5879612f5fc70998661622c3ce0fe5813622807601a9811622d9be01898897f0cc823249d5d) (ReplayFast.packedGroup 6 0x99985663c840e63484c234c993a15b990e60580722268ffa1818fd205b4ffb20298d2076a0ad02dc016483989e62c906e3e69056811a0ad005c80a63c989e6348c16333993e00586d66498c1e41a8f9242380b6226990d3e8c01e01c9855307d20e62c83d610384c204da0ad02dd8f262780161b599268248cce64f880a10398d218185d660e81da02d4017824880a48398b2634801604c80b7605856e37b9939005e092101989e333993e3308c1e3058c0e63c8016483880a62c83d6103862e63483de3e884c2639906a41b8f923e690ca4459056106800202d80c260e85d6649888e3fe875e1d698563ab82ea09982b280a805a2ba8942235a0d93fed89e483880a62c83d61038c16130906e3e690561068012000906a3e490ca3fe8fa263984aa32898f218b98d2223875e3ae8eae6508e1683b8e61824d89e333993e3308c1e3058c0e20284aa32898f248398b20f5840e18b98d2824805e02780ae02998164dc992e61581321758fa21309926639906a22386d63e490ca445875e3aba02a25088f22ba8aee5959941824c80a12a8ca2472519f3dc875d005e126824919e63980160118026483989e62c83d60f7848264d84123328c3610786ca198612700983de005880a12a8ca210460df64fa0af1759839824c01604a802648398b20f5840e0f7a091467c01604a802648398b20f5840e0f7919e824d0563e6906e1308d3282b519f04a8fa2483880a4674fa3483989e62c83d6103862e3058c1a33284c264d906e41c84823e68fa263c9056428a091005d20e62798b20f5862e00598e643d906e41c8f9a3e89056428a0de3068cca64d848263ca0931b4a09210660df483880a00598e643d906e3e69056467d89e62c83d6634841e81186d21b6983a63c992612085d6845993543dd20e62c83d6815a059005c12a483880a62798b20f5840e43d801664e857e34c813e130983a053d072822a045005d0f6643840a04a8046483989e62c83d610383de5a7856e6059282107842281186ca005983a1968662053878e3c587d23148e0638584ba175994241c993e3e88d364678c2a322992e4768d814a0d20e62c83d6103880a63483de41490563e48f9a423906e81684c21e3879634d865a649993e1bb85d663c983a226928143dd90e04a920e202989e62c83d610398d23058cc23338cca130993e64d906a41b84823e48f9a63c908e43d889a181a0de64e856e34e9816076983a06f85d636c99263cd87961b58841846cd3664f4f8f3e3801d201cf2220152830768605483d20e20283de4a08ca2104809e4dc85c683e9fd54dcd816103862e20298d260e824607693714a0d28220298d264d84aa841c5ba84553830f486d2190520f202855a48385c67f5520f20298d24a098f2643889a1559816156840e18b983a09181da48386064238f92414938262785ba7f5538383f80c2649a1061085283103880a6348452120989e64d83d2332a11a4a08556643981617085c6649983a22180c2076842241491f242386054a0e11a35493821e3848264d840e0f784e600981464a061233e5801d847ce1665053834e0a11b120993620298d2845cdce64f5383120993620298d235485c64e08de664ea11332b8d854e0d83a18b880a6348556133981609181da4e0610f6508f2e203610b0f4841e10886da030992616f9839841ccce170993d83fc3d21b5841e1068cce030993e171983983dc8d683cca2e24560ef2ba8295830c8ce3228aee23d5fcf0f79fcd476ca162f7501f47c90993eecfba4074faf3eb91d9819ce46278a06582cc5ce64960672ba8aee245992d818c0e22d9605f235891546fc8ce23d8e46448907f47091d53f4cfd218cd1f6424462f41f862e1e383de46f863263ca0666399fd265086aa8175fd30f7a06118cd1be41f862e1e383de18c8cb6104802a029a07e615a0fe6394633120993646f907e18b83de6508632639990e83086b662c9fd26154633120993631d84526278cca46f907e18b83de18c862a1a49856029841232b8cba64e992e2339fd262c8d321078c2a41591f64665fd37f480a641f862e1e383de139814683d9281817d85602982661048c36199604b0f7a04946fd07e18b83de46f98b281798e682c98f2643a0c31e3879664986ee197865a385826665086b661560b381798e641f862e1e383de643869a1a79856650a0ab099a07d817d07e46f862e62ca0571e6990d46fc80a634855a64e990e81598e683ca0b13eccfb246f605720298d281582668309855815d07e18b878e20298d20f7a07e650869e82c605347c905141fc3de0f483d60f6989e62c98e611498f241f990e1a6869e615994209984ce81f507f0f4989e11498f20f698e60f598b20f7a0aa61580a61048cb6815462f81498e618ba0f263c462f20298d2120993683b862e156a04d18be0ee103848264d84526278cca81498e662ca05e816862e41b8f9a4158422005a10664e8c7241f6107114989e1209936332a0ee62ca05a41b8f9a)) (q (ReplayFast.packedGroup 6 0x40e91f249f51d7005988e0f383f647583f949fc01662383ce82e520f123832d475c3ea005988e01f9856099a07e64386b265050f7005988e0fa832e43d98b213f990d43dd90e005988e14b853243d9815473c52e13f853260598b243dd93a0518d463ed50e70308429423c79612f84ba305800e10a4ffb34c8d753f4ccda31a4fb715384e53e9ce06005988e0f38c8e01f840241191c24758f2239044132338aee23c432f63484123e998b20cb990d3e9d8d210485ba3e8cdd664f462f04d862d0cbc01662384ee0cb903a47c906a18b813660e85d2172993e6498f9b34d9fc918bc01662385160f384c23b98d361e5a0b264f4413634841247c903a643832f0fa801662383ce14588066508e1618b8f9a64e8c860fd83fa4ee805e02180767f1826664b981632c8b0a0ac8e620da832d3e6c3ea385862e005988e0f3969e3298c1e0fc83fa4ee8c9231f9fc664b99361be88d602a8b0a8048911307cca6005988e017808601f807664b985660588d62c2a0f1201c3ce32386b20fd441362798d2104906a414801662383ce1b28c1e1068c16333800e030993e60e8f9a13088053e6c01662384ee201c5c662c441362798d20fa80166238412196866238599423e580166238c8e1e383ce3e498b21eb992664388861ac83f641091de43a88053e4d06a41484be12e8c160038421104d06a63483ea005988e0f3804600a8056094826e099985601f84123e4865e30d8c523818e22385994232386ba0ff904241191de47091ba40091d63e6990e005988e1ae8c8e3e8993a3cba06635d4fa3005988e1ae807e5a782962ba8aee64b891747689153e6c01662384ea13b84e662c4f93005988e3e48f97145990d3e4c78e005988e615807e0f384be62c87ae649990e4ee88863bd83f1104c0166238266615807e41a905262798d20f38c12305842200380c260e84121e38ee662c87ae649990e4ee851622183fe3bdd04247790ea2004ee70f384ee12e4413099985601198d20fa865e30d8e166508ee664e801662386ba005988e01f83ce30483fe41091de3f58d263bd98b234d84ee64f84ba17584126494ef7005988e01f84e615784ea84098153b9cd3234a98b2171993d307c01662383ce1b286f2107989d189c132005988e01d83ce40e86261308c12622462f1bd826a1984627189989e41b8f9a415903a005988e01d992618b993a3219889214cc9a214462f005988e0f3862e6508ca66228c0e31f841e64d86da1b598e663c88533858ed6396462f005988e3239889189d03a005988e01d862664d862e639885262280166238c6e3238c92650992e3858e5a3998ed62c298f21a89855214c016623880b0f383f118bd03a005988e01d83ce0fc862664d8016623867211a98f1189d03a005988e01d84b731f9889103c0aa800401720298d2005845a835435b3b98b463bd435734e8d8502dc35a0d5805901cc84a1f1401748398b20f5840e18b880a63496a262780161cb848264d8cca01c862602d990e12d888664986ee21494c2812878e219886a12f944a536906e0b08e7e3e686e641590c28118fb640a8389214c80a005848264d98d2214856e813485320298d2005848264da11662780161209936332920e62c880a0f5840e02d981604c84c241b8f9a415a04660e98d264384b62218c1d12dd90e103920e62c989e2028016120993633280b605b8f9242398d21818dce379993e64e885215b981607684b660e8c1f1759925214c016120993620298d2373993e379993a34ea11102dc80a103862e634885202d992630788965314c1f18b801601c8852103848264d87821db94d281d8eb6650485348398b234d993e34c993a30980726278016120993633283d615b990e605813212d9926175983a030a04641592823e682520998f963e844b7483880a62c83d618b98d21e588864394073639989e48398b20f5880a005848264d8cca01c906e3e6905610786da649a04660e98d2175a11501cd89e005848264d8cca48398b2103862e815807102dd20e62c83de34c8d3664e993e32b84b501cc3d612f84ba308800e00684228298649005d20e202989e62c83d663c84aa328801601c98e61b4841e4158f9a41b909e43d920e62c83d6103862e0f79fce615825a1918c2213081323e9407300598f2483989e62c83d601c99261b5841e4158f9a41b80b681684131e5990d02dd8f2627807264986d618b880a634888e48398b20f5801610790523e490ca1d78eae10390563e6906e44584aa32883de49f8412177805e02780ae0298cd6605992e615a02a04c91ce25084c21e38c127f488f22bb994101cc80a12a8ca20f7807202d84b710485d6027937105bc3d6414906a108800e130407301c80b764f880a37598d101cc01620298f2483989e62c83d6103862e63480721b2841e4158f9a41b85d660e81361308d3264e856e6439816091889a07688524e1407348398b20f580b6816807212d8c1d01cc3de483880a62c83d602da05a1e3865a) (ReplayFast.packedGroup 6 0x333832d0fcc00663c801662386960fc4d771e3800663c8016623826e63483ce1eb98b264384ee1a583f240e91f241a94da00198f2005988e09b98d2643869662c84ee0fc903a47c83ce1738f9262746270558bdd09bc3ea189826e473990d09bc26e16398b2643862643b83f240e91f241a826e16aa11a005988e0f385a6130813660e462709b800663c8016623878e1eb98b2643869613f83f240e91f241a96a109bd1d648393726058016623969e0d1990e14c84fe64e98b21f08916827920e4dc9816189800663c801662383ce051990e068869601780a264b8c9235d826d483c60e4835283162877262c527f0fc990d483d926189800663c8016623990e1a5888253151d7649862600198f20fa90ee643888247383f240e91f2414860e539879609b98b1473c016473988d46ecbaa3a28eed432c3ce43290d247c91c24149046107841a30380020ff50ef00198f2005988e1a886a6615994243ac3ea82a416f34d816d3e6d93e60e880734d880d193c3ea1964627201989e167983a19398b204d8806627800663c8016623990e1a5859a18943f3005988e0f383f1189c4ea005988e0f399261e584ba41c906a47791f241086260fd9816321856a64e480719398b213a800663c80166238806169983a30486966434c1303083ce30484223038c160fd920e2034c130f3905241591f247d903a41b83f6304880d201c01662384ea0f399261b5990e1a58f9a47c903a0fcc3f620183f232199423079939423c0da2d9481347090ed203c136130416f333816d193c54e605990e13a855264e8f26005988e0f38c8601d800663c990e1a5840241091de43aa032204432f0f3841d09bc58a163989e83f9925001c32e49f80061bc989e1bb99261b2832e005988e0f3826e61593ba01f864e62c880e165859264f983a33380c23e9c42a35dd05247c903a0ff480f005988e31f91d5193c016623985601f990e0f384fe3e691f240e908d09bd90e00186f262786ee64986ca0cb801662383ce09b864e13a855215a98b26058f9a47c8625193c26e6438fa6005988e5a7864e64b8d7662c84fe5a7832e3e9826e193992e35d98b200186f262786ee649990e1b2801662383ce3e691f240e880e423d4d2475480f005880e6234d7732a87be1f08d464768d91193d90e00186f262786ee64986ca005988e0f38c92021864e62c84fe35d903a47c8f9b414906a4234d77005988a6234773005988e13f83ce3e6928212e464f00186f262786ca0cb864e4dca099193c016623808632483ce165859264f983a33380c210a905247c903a0fe426f64380061bc989e1bb99263e9864e1b2832e005988e0f3993a321853209b903a41091f2477905241a91ba825908e60598b280a877264b8a4227c94f253385961fd993e34a8d751dcc0aa81287720ac604b6438016623993a14c8b0a65086b2812602b005988e0f380061b2990e64e853209b903a47c906a1bc989e1bb9926414908e62c84ce3e9544b3058429203c076826426f6438016623853232183ce825981601d83f9001c016623880e64e800614c990d001d90e005988e001981601d880e64e826e80499423238fa61e383ce80a8f2e5124007203993a005988e09ba0126508c8e3e9878e0f3990e80a8f2e512880e64e832e813854e62c8d3209ba012650990e80a80166238c8e3e9878e0f38006131907247790420fd604f203993a09ba012650990e80aa04b3cb94d5483e0b640e480f3e9920e0d1880d804c3ea3858661483c26e401c3ea3888661203c32e005988e5a7880e27891da245992e6058c9202190064dc920d449d1924495373005988e14b990d483c01662383ce05e93723f5500704c812e62c859260e480f09b8fa61e3832e005988e0f3900613a855215a990e62c981601d813248384c6349a00264d94d241091de43aa012203a02b0fa801662386b28478661804cd823298f2265060033258d81483c016623807641c91de41094d248399357f2e05240e56a3005988e0f385aa536e11a12f54d300584b6623544b100904247790ea203500709b83ea198829730d8c52364426f09b829664384ea3e98016623969e14b84fe14c981662c993a1f08d8e245ca1e2f7429700582666158fa6195826e094805600a878e0cb83ea64393ba512993a24599423298016623807e0f38e5a3998ed62ba99360a58c7e40184024649049245c016623807e0f38c8e100904241191de47090ea40082960a388022ba8aee24582ea21f992e34f878a32a891231a8ba2123892a26d544b09980164ee990e6158fa61e3988e0f3a06e41091de43aa10e09980164ee9856094832e51294d20ba860e1e254d3005988e0f3a06e41191c2400807e0a3544b3b58dde64d537347790420fe528304d993e16b9839245d69e2ba8aee64b8caa245527f22e986d3e9c32e3e991d7123993543dcc9a3964fa764390f60fa8016475865e1968e16099994261593ba3ad8fa5475c0166238c7e43d86ca1bc989e33291d6))) (q (q (ReplayFast.packedGroup 6 0x467c08a06850bf48190bd45ecb9e301516b3689131457d20645e8b3944cce963a78c69443cb962ff50f3471915d43bc0f60c050e739d873a7f64f9326e885e1f387d21948f91433cb320bd50c303d82f540dd11240d50a77129c721a99bcd428d1ea430501347a9011427ce8e3a18c69216c85a0e6509b3c38f0a31a50972b88f0a3894b172b68b1541dcc963614b0f2b68b0d41bc3c230145cf34e85cd196c266196506b1de82f9416c2ba308505333d872e3bc50433688da631a502318a9ebd406c7361b94fa71d28fa5223cb762b5888d403d1964434fa72b58b760ae82860be900a403920647f902245a83822ed8af9218cb9a2184fa30aa836d3e5c3021a682f53e4c4e231a4ef71128729218c3c6301400b21880093b9c3363bf8bf60b0862a20c87aa43691fe40983810a7c2a60a78059308cbf620783360e046c318a86c1307c96e276d16a225d1fe44c488f2be82fa210d16a47f900d1dcccd63d4464b06a820518fcada3949ffe31a462f465903112fd022481910110ac9da2f743fb2e38ee90fcc0860fe426f2e28b1105bc8fa2c4401b040905247c8fbd002cf123a88f55001c016623800a6348f9610a800a6348006639801662383ce0fc826e18b989e49f903a47c906a426816e192801a0968ee618f985505bc26e00298d2005988e05b993649f903a47c906a18b989e10a83ce30884be84198b118fd8b216d983a076a09918cd196406416f09b842a00298d205b992600198e618c98f21b3888e49f903a40f91f247d90f2433919e210463309b862e11a989d09bc006639801609b988d0fcc00a634816e64988960fc462f005988e00198e605b99261b6842a0f3927e40e91f2414909a106801218f43f300298d205b992600198e6005988e18b983a0fc989e1748fa10fcc6da18190964778fa60fc462f00298d205b992600198e6005988e0f3862e62786da0308606834841918bc42a00298d2005988e375993e16e98b204d8ee641b91f6424800a18198d1173cc96362442b05b840364980063e498e5002c16e6498006639801662383ce10099421a38c8e38285ce1e798b2164858a165983a627993e03086da333842a414905647c91f640e909e191800a0ff45cf00198e610099423828016623868e05b99260f3863262c85ce627859e18b983a04d84ca41c91de42886421b38c1d173c63262c800663984026508e0a005988e1a3816e64983ce1b6864242991c241790761dc983a16b993e34d8cce173477304d80c251284c918cc00663984026508e0a005988e1a3816e64983ce164858a165983a627993e1b680c233386428298429100c01662386321008c6e321993a1dc855283e477318c840205b992600198e6005988e62c8ef660e859e62787721b690724778fa51dcc16e6498006639879e1dc990d3e9cc0e0f3905a1074ef705b8ef6005988e18c840231f9936069846617b4ef718c8402303816e6498006639801662383ce16585a216b98b2627983a1e786da030813610a90fa132463305b992600198e6005988e0f38d26305862e62786da3bd993e16585ae18c98b260e993a1e780c204d8ca610a905647d906e12e8f9b13a8d853bdc006639816e6498ef63e4c7926434ef7005988e0f3862e6278c1600198e605b99261b68d3662c859260e80c210a905647d909e308826e190462f16285a284698b1100c16e6498006639840218b86da1b3989e307c45e63c462f05b992600198e6005988e0f3862e64f859616885ae62c989e60e879e03081361329072477905a106462f3338cc6627846664d4403100993a18c862e64f463305b992600198e6005988e0f3859616885ae62c989e60e86321b680c241ca08a10a46330f3879e141a0e118bc40236e9939100cc1e05b992600198e6005988e0f3990e19f840213f98b2164858a60e989e03086da3e9440300198e6005988e19f816e64987920f3840240e91f2414906a12f928262c989e16486da4399839173c42a00384c905bc006639801662383ce05b989e16685b217385ca63498b264f983a13b880641c91de410927e1a2868e19c985665098f218b8c6e3248c7e64b99362c28ed639a462f00198e6005988e49f868e65083ce0fe8c1e7f5416f05b990d0fcc3ce410905a0fe8002106416f0fc98b200198e6005988e19f84fe0fc816e62c43f300198e6005988e16385c2634993e333a10a41491f240e8f9600198e6005988e49f826f19f990d05bd27e40e91f2005988e05b8c128374007001801609b849a18b99260fc90ee18c927e40e91f241a801662383ce16c85ce1728f9a62c463309b98d20058f96623462f00198f209b98d222383f20fa862e62c85b616e983a18c981635d9fd518cc3f243b8016623826e18c98d135dcd46051855e139462f09b98d20fc90ee005988e13b927e40e91f241a8d76174983a18b990d35dcfa2634463314681da49f860618c903d0fcc00663c8016623826e634878e35d9926223990e1a585163bd83f10cbc6d6) (ReplayFast.packedGroup 6 0x3dc958955fd57655f8f6655e5957655982207b9a79838c346838612f24082ae09b4f970af8e3e3e56057815877a53e612b0548059844cd4684461278298a593e5c73622342f70bd8f960c086761ea61230be86e642f9009847c8de2f749472518ec5846e03e53e61173359099843cf563d7927e3bc8f0e3c28cd63268c69842d09a3d4610732ba10302791c9346cd0e3468c6983fc43212660fb329a0f334e8c6983bc60e22f60e33c487cd2eec1aa2ee8a55837cd1e3bc60db13887d1835c1aa0df54f30cd94f1834d12a41349db2768b9e30183be27660c33d48f5636688168308a59832caf27f98a0527ecbe227e9fe62bc60c345890360e154ff53f837d82eda261a999c182ccc4639660af3848e5981bcf123d85fdb2498a71389ce863894a4f0288909070c91e29341bb06e81c2016588f3a28f51046c11a0ca56a31948e25541cd1631a550332ea05d53fcb3229454fb20c83360e04bbb2ee837d53dcd3a3624c1f2398be23078af553cc83a44d54ef2e18c05463d01246354e704f81a1276d50227694fd47cc91e06a91f246349db276a01947cd03225a50cf0a191f25314d2f25b896a2bb90cd30acd2e30a54df2e58c05531cbe60a18e3e2be544f2f48a3d512ce923bc53e302581254ddcd1e345890d276d50253f83b227651a33c48f55276d3e2623937653794ee03d950281b8bfa51382ba51294f62ad94f23638d662fa8f6a5418e8a27694fa2b694c65a894e61fa9916468812624d80ce2d956a30d18f127f649db53c93e253b8b7e623937603da06e2fe8a862ba88e65a88cf634589da2418e2a64c84963ba544b4f882ba53794ee2df988e4dd80f6540a06e2fe8a8624781aa463944a40c901225a90520c054df54094fe0ec8d1e81b8aba53d8ac253c89c25408bea3598d8e2fe8a8662393764f8944e0ae81aa5128ef23b896a21dd94fa39394de3da95063c4a0a9537d4c65379502539865e18a87ea7b360ab3d58f522058d9a0e28a56829d0f240b56a34f896a23bc609f0a1888d826c0960228a41825c8420bc609313787d1451c1420684b3b27e91462ce60831f08bdd81fc08e049606f540a03253fcf7e53f606b0228a35276c96e2768af1274c186274518f40a915a463606702281a200d8125816c2be1cd8301274c9d228d60570af87460c0604f3298d85812c9ce2f751970b8919580ccb9a2ff602b2398af627d9fe7451916d7f6cf522978bdd4eecbe223993ba2bd588f7f5988d225c96622589f57f5cb9a41b5fc70b48059470cba234791c226c569f32c890d39ac9ca29c4e5f39a8c3639754d30f08c09481cbba29451ff0b4827130acfaa30a49232488c2947dcc9e24351f321082f547ac43a83251df2e18bfd471c0ae32e91c9293c9c229351c32d68eed46fcb5a3bc51b72838bdd468c08e0258b11466c0d62d951970b58059464ca8e35989f62938b2644f463f393863d463cbee5a7518b32291bd3e9cbf63e951131ad94d10fccc920fc4fb70f98fb5203c3d220343872fd8385106c3d210646470f68645190c3da19044230f48421107c3d210744c30f584c112ec3d612e44c70f584c5132c3d613248ef23388ed23cc8ce23c48f723388f52bfcad62bf43f70f383f5294cbee2944afb2b58af92bccad62bc438f2fd838d0dfcbf60df438b2fd83893cfcbf23cf4a5b2fb8a59293cbee2934a572fb8a550ffc3ce0ff50bb44490b92f0d1962f04f9f4658f9d007d1de007518347d9181461d1f6848511b47d91193ffd1f63ff503f47d903d451d1c64514ff34718ff144bd1ea44b50b347a90b145fd1fe45f50af47f90ad420d1fe42050d748190d543fd0fe46d512b43f9129248d1922484fe34648fe13f1d1923f150d347090d1400d1c24004f8f47c8f8d30ad1a230a51834668c292f0d18e2f0517f4628bc12ced1822ce512f45f8b393e7d1862ce492344b8921007cf9e007594333284270f484250e0c2c22fd838164fce1609a86f6198485b0eb8859196c3ea196426f2b6826d64ec08283048070f5880564dccb6595592f0faa07d1f2c3ea1f249072358905244c8d62444e272b88e2509ccae609c4b1b2b68b192c4cada2c449df23789dd242c8d6242490f235890d24fc8da24f44e70f984e5199c3ea199466b0fa8669198c3ea198465f0fa865d480c3ea7f150972e592013a5ce964254d770f98d75639c3e681a589f2e59fe5623d4fe3df9501615c09628d56a33b88e2a1cb888e0a194c55a7c37e2ee8a51536c03a0ac47733a78771534c6aa1ae9d09512ce8a3da9505480cac2300514b4659149450d152480489722591414eec9da259537327292832ad8a3144dcbf60ae838140cd1ea44d500f40c900e22a4af72b58af549fce8a3ba4fab00791923ea513b44e901545ccaae7a3515346591713fdd1123fd4fef4048fed2c9d20645443073358db10bcc3062c982f1442d012442416f2b6816d483cb4a2d88ee9475ce8a3d5471b2728bdd1c5c7162d88719473cada82050db47f90d9)) (q (ReplayFast.packedGroup 6 0x68f9d2a1409e09438d0e2142852e73350e367e84fe67250df43790e274e852674650e3145851e7cc50df7379e7a14c9e59435d0d61e7879278150d77cb879a78550c72ad8bfd42fd98613f997d42edd2268d851a79850b314d9cbd41accda3aa4e9f3d68f5e3a790993e7c0a602b8b113e5c3460dd4ee73b98d6a35994cd3b9d56e35b94d52e0c3c639e496f2e08cfe03d830244e896d3b1cdae7fa4e7f2e082f939ed4ee0314e770d1837139ccca63964d2f1978e223878f55334ce5a32c8b1130ac43633c49d7275805905bcb8a05b4bf335089dd2f0c2720164b3b02680a22c449fb0ce8371271cc96128434f0b483a20e782da0d3496744c8f5d248c09e84e48eb42688d33d5916a3d6488f2f48a31216cc5239846eb1fa8ee51b9e0d223b434b0d291fd0b4c2d20e646c33f191b11afc9c229540c70f180c518dc286216462f0af82ba51546230b69fc50bfc67e6dc428b40c8eb6259413b2b28c09031c7821cb877e0bf94da3e5813a18886be0a2862e3978c0a2a194de2788b720db837a0cc816229380c651a863651840c70588c0a2a194de39d8bf60b080c62af888e2f88b722b588e61b08e3255c891e2ce46c323993fe7d389fa3c9957118dc8e638c9f4e3c993fd031c8320b08bf62f88b722b58e7653e902640a9ff640c9012428912e1b986ea0318cd20f686361b088e62bc8e323ad93fa4e380f634b46c32348be22b5956a38c8efe71f917e23a89c2271892118bc6be2dc8ad639d94da30294de18b8bf60b086c238c956e55a8ab655c94fa247a0351b0c6c2537888f3df95691b0cb7239d872e84691e233f8ec518bcf7e51a428b1db877e1e082fe3e5813a18886be5108e3a18a862e0a18e5e0a2462f38e86be2dc94da3978bc22f886c22398af245990be18b93de0b0888d18bc62a510862d2f0cc0a18a8e3a2dc8ad653694422f0862e39d93de50c8bf60b088322ad90e650d90c62478f9d2f0d4de3df942d1b0c62a38e9442537862e50b46bf5108e5e1af8e3a3df86c12dac28684f46c342e94151afcf7e55046233e5813a0bf94421e0876e18886be39786c23df95791b0d44218a836e0de833e062818e19386c2363950e59a87e635b9ecd188c13a3e582fe53694421e0876e1889466521862a39794b61b0ce3618bc7ea0db9ed20cf864d188cf960b0813a39d82fe510872e537862e5798622558462f3018b6a04e8f960bf94421df862e4e2953e4fc80f6815462f04e82fe510862e1afcf7e57f462f3e582c204e8e761cb862318a833620c86e6431862e0e0413b3e582fe53694421e0877e04e957657e943a52c94de301965a2da86224f194fa03d902a404a059188c78204e872e1df82fe5368f9655d944257e86be18896811afd4b220c833618a943a8558e7e1b990c618b913504ec77e1e082fe3e5813a5608f6a2fc958504ed4da510872e397813a0a18b761af8e3e5808e7252e46bf1cb944253690ba04e428b6df864e0cf836d04ecad6855924649094124f6943e18a833620c8bf62f98e3e3bf87ea1ea90de43890d642c90a218b8bc247e86c21af86de1b9838e3cc828a09f8e7a3a0813a0308c8630a4f971db878241a95b61df940654a82860bf94da1cb8f9541ac76e0bf906a3018b460db8bda55f885656e557f1db8f5656e54db0ce836d41ac2fe510876e41a8f7e54b54430d1836d4ffcbe2239a0c941ace3a0bf87821df876e397906a42e940941ace3a1df876e41a93fe42ec2866c5506b38e87ea71c42ff0f182fd223c832439485b2f9888d188c6222164e730cd88320b0906a0e042ff0bf8bf3183885b21588c1196d5c21b043af0eb94da21642ff85082761e0877e1db872e0bf865a580968a59f95be50f958218a88362dd8e7e0afa121196cf6a09d872e56196825108e3e42e42ff3df877e0f18c062e58b6a1db8782850827655f8e5e196872e39c8bf23dc968651195c656296620af862a5e682fd2fcce72565960a50595ea57f82be2fc82fd39cce7639c95c5536cb4a30151e7479a02a5369dc614b99dd80ac4ee146851667a54db13f850268051e74799cda66a850a72c51e747999a61489cbd4eec4ee147851678251ef13f850679a51e713d84f266d517700894d93eec0a6253ccb6472494700980460ac42ff2b5894645991767fd915e3ee91e60bf894e3b14b1f02aa05d2bfcbe227093ba377a029251cad62c78afe85682fe4028fba45791ee251615b252895e45791e23b161570b082be4f66153267897e2d961373378cda2d95c4732d8e6156ecf7256e5bc7711a1361a19bc584eccae15b91c9711dc7284e9c453e5d40656d8f9656f614f2398af5850c3c6850614b3879201851ce164806143212860e2304f972f98e3e3e5888e0ae947584fcbe63e544bb04d84b984ec67e6f85bc71ac9bc584ddc3a1a39bcd84cc4ce1f444db1368c69581c09a0ac55c345490b542ecb76531917642e95c21b08f6a58146c31fa86c1570cf6a570557f55f8e3a38d8f725a1557f55f8e32) (ReplayFast.packedGroup 6 0x2ef443b10e80e9892c3ea0f8872951fc82e51f62470fa83e61f1624321a9fe988fccaa3298b0d0dfd16240d837d88eccaa36162373108d85615cbd66159ff988ccc5a361508f038908d88bc0ca016540b0ae82c2502622b01a83fd87bd5ea87b95ed889ca2629361df8778385888cea221c8f55887c1422774af32398af2070ca8a07061d7410a1d5886c42e3a888721c955b745da07d45bc19e0dc47570ae86351d3ca662d947431d0874e1d593e92dcc83e56d4af345b8b722f88af1809e0262f7620b06a89c28826217155a165884c4ea451620f32a8905832c85e8324a5327081aa2944fd78228fd5878c42e128514f2aa816a453a1e1882c38a8298a51809cf1280987d2881cd5a2774a532a48a51880cb523d461ff2e18b152a9caa6082514f0808ff645361fb1d4874654861f780a80a226a61f33f982015a7cb862ce969d87bc8e657f61eb0609195879cefa3d661e32aa816a35b8a01877e04208061db18289d92cacbf62ca61d73a88f512cac9c206a8a92848837e2ca917e40961d33258d21873d67e02f8019872c43212861c72f5837545bd0f245b61c32f6837582ccc2e82c61bf7c086ae74554135049d0a7ac868a6e061bb30e8c5e3965de33178c562379de186dcc3a3128d2186cded60a7550302b950186bc0a685a61ab0998665869df727ab8516758569f2e18b165a79ff5868c3662f7614f35b85fe05a9a152eccd461394a070f783e615c49ff27f8bb22815e37790868278d484f213a14e30151f726291f57f3ccba7f3619f0d18f121f4619b3518d81865c0a60ac61933848f1d863c92e04489b1862cc323148e5939ce16e39c61877159b120bb98711c5c56636342d71c587260b58665111c4461c96183153a16585fccb285ec0a2817616385ba1611c4c2ba835470f1c4870e2d961773a88f5d15ac56a363617363981462f78f0e139616f30d8c52360616b32b91c9859c146068443f10f84a984cd1ce84c61633298e55857c4ce1774cd33348b1582ac1aa82a615b0718059855ccba840539f2d1a08d0e7d39e06a95f50b6c33a0e6839e04f82d9853cb464684b1f32a8b1d850ccb639660273c4a0261f4613f1fb9f3184ee0ae39686521f361338338b19566cb462d29b1551fc826207959951bd46e51f9491848c9c206a837e8298a51846c6661ca42af0a882ae016610f1f687e21f794d5581c36e581837183ddcee47b9dd538dc86a3c4a0c938ce0f638d8e3255460f75568e3a59060d35e097e237397ed832c34684c5a9f6b39a9213f9a9d7b5c3420608371779dde67869ed61e69f31779e0ca782879277960cb1e787967b3605b1398c3247251ff2368ade2d94b93168859a3d842ab47f8b925a782a90b1c2c609c60577979ce214c9e8580dcb522b886661c8602f7979e722bb9b5d51fc81e51f602b26d89aa327a05d307caa233f8c1d808c4de13381a10aac2aa2c5485b30c8859793cbe285342db0b6825e016547f206882251f5247793924518dce3e18d50cf2dd90cd307cb6e3075c973519c9555dc82a55d538319e93811b8c6aa1b851ef13b91ed2efccb22ef527f2e6927d531cb7653143f30f383f17fdcb862c449d70ef917924dca7e29e89362755fc70f0a021464c9c22fa91917ebde2a7a484f27d55fab7ea9fae1a786b27445faf7be9f721a99d294a1d2864a38d6e4c75fab7c89d621a59f7179ec36642c52873598d6a4a1528323588de4a05e4b2e18b0d06dc8de2368abe06d8a75778cf1e2f75cdf7ea9e8e3709fad439d13a4395cb70fb90b214c90e11edc7b62f751ff2e491fd2eacb8e2c442cf2ea8ade2368e920b38b65725c5523625c7f36187ee35a9e093edc1463ed5c735018d8234f8f516dccabe5345b1710b885e1c94bbf2c289111e9c86a46847a31e98bbe1e855073429505352ccd63528c69678cb9a3a2a10d66bc02200d81a15e6c0a232aa0f55a0c3ea0f987d559fc3d280b565b7f283fd57ec3e61398c5601655c357083fd579d04a3f180f9570cfc641255bb03480ca178556355894a956dc83a563558702e810155fc1d602e80f955edfca5334e433238e0a390546f20b882a208946d55dc83e20d948155bc0be52d556320c95e154fce0a190552b1b5841d543c0be10954cf03094b7333842152ccd7a31a548704f81cd519c0c2518ccca108545703281cd2cdc07620246e31a686a274c46df1b88b361b7543b263a0cd50bd12a3f254135049b6a1ab9cf5504c68219f9b21501cd3a36053ff2668c9e02589114fccc963298ee14f6c19e0dd538b6809cda14d9e694e0ce0a4e052477c59e4a3799f11490dc9e70d8de672551ff0aa8b1147ec94234851e34789e0674984ee79951e347884f21459cc9478dcea13f9dd145ad16a7499a3a1469e6545ad16a6848516671516b14b852273a5167459916a778852e678516b13f8502687516772d9cfa14299ad44ed13a748850268d513b14284fe67050e778099f214b9cc542cd0e642c99ea14199b542cc51242c50e7)))) (q (q (q (ReplayFast.packedGroup 6 0x358a2566ef9982663847211e9c0e700985e2579bfe5439c1a1a78ebe0d69565665cca28405983660998f6fe8526700598389584766ef512364e80822bb91210aac98e0aa812565dc0120a3550f13a8fba32d894e840805e02b809265da35e8e2847a11384726609c126c49c7a8dc9c928619bf60f581322338cca02f81063efa0523e3950e09686ca81d9c41660c5126c09c067039bfe6f9895e31c82ee02f912a3f2810565dd9768d699a266597fa11e844e11c8c826679982663895e02f82ee0418fc24468d6e23b5c537149992661850e66863936ef9bde1439bcd473c0a224391ce817638f8e3a25714ca2558e3dc1213f9c698e2d872144985d8e1cb5a3b863838e09bbe14b9c018e0c50a1409bcd1b0cd021b081058dfcfbe8dee05259f637711c83598dcdc922579c79726dc0e1429c65714dc52704850a71a5c5314e85127004eb73ad9c5a3b09c993adceba3ad9c518dbc4f6700636b66484f2661512344882998d9c94204963633888665462caee0208e0a1a491898d7e35e14a85126fe635f70484f670c635b66299a213e9985442d10a22a42ab0aa8909837cba23a4877683763572478a9a29657e73708de65f963533a291a1820c7be820634f3938e5241044bf22a84be4164d4f03d8fae2298205277cd4e27748c721883c66e3947e2315b8f0f194ed6bdcc2e3358e663b85ae32d2a30d305cc7a6e3400f3338d36003480f814a0b68118c16203583b60e9ae5611daf66b8895e611583b60e895e6b658b3787895e62c581301b98118d2c8760728f622f48bda2a08b5e0e94ba70488ba5189d8e635186261395593209881e56463471f887da560545b8d0946a1f894598d0c7da1fd948d8cfcd32053633b2b88665447d98a075986103fd12a3f280fd05ed11e05e63378878bdd8ccc51272c623730ba2358cbce32592963e38f95558cac982035893d88acc8e88a5b236c8a1bf2eb9f5236d9f556c8df5a7d98de27db51ef6c893ba47b9dc56c8dcda74a84fa72f51136c8911286f5cf71ac9cf58c9c6860c863238c8867a1a99cf98c8dd0a1a39eb189ac06631d895e2bb88f289a8d018c6c06a5439fca62253cb4f29d4e3209d414f2cc923219f994f1c3c230042db02682d94e9d3c68c688624e953c74f18f7e4f2631f0f188c58c6cf864f263178128c6929ecab629e63132e6a30f0ec8c058c2cc4639963070b783990c2c30a09782b141ec3360e04fab3ea90798c0cb9a3a28ee10e0c73240383818bfcc960d6414f053880d8bece8a3d762f732789118bcc9e625588ed8bbc98a241617b3258f99362c4ea3625d07327a179131cd32131557b55e83fd6dfca822b450e374190e28bb86b219f9b7d741e2f27419d321a49cf9741c6821ad9d058bcdb1e6c986866cc62ef4389b6e1a39ba9438c6ba1ab868a7b450b342c90e214e850e66962eb8ba807e0219b958badb260209d1d8b9cc8e1ae807e0ff62e304d880606b8fe241e61f331f83fd003c42200384c1825cbda0e950ef0b083893ebcb7e43b4bbb06a8bba87c4e478259e4d0a4c25a2bb8e0a0a48fae39162df0a4912223d62db096828d8b5c3ba0a962d30138032068404b012802e0684ecb3268eca396542f50b88ed8b3ca2215f62cb385865d8b1c3c253b42db0da82d98a4c0ba01881d6040627b31e967e809c8ee44690554e2d38a8a45ebb3c4a025745cd5613943230c89d067b486967ae43230c89d3219c9f010c8c66e19f9d150a9c3220ca82a62d582ca89e62c30cea11d8afce921dd9b158aece662ea8e594e2e2ba4e285161469a3d4e2e2ba685852e4e262bb14c85361479a018a4e2ba8a499aa14e93898a4c5268a462bb73b99ca1489d291d0c87e1d093f58adcb2680f94fd8accada2b88e650e6c3b20e662af314866531cc06231c89f26e3c95e23b5b236e09b8e1ac9b218aacea236b88723d761d7426a1d5899cd12341909957dd5f620e881e58e55f7574882e57d623b36795e12eecb2680fa2650e1c1aa80f8b260e188163d78d9a2ee547f031878951bd47e51b56a33a696a1793cb6e793496f2ab896d2bfca962bf608f8238ef17e3e23a28d4f3f2cb8f3d7e2ce1639951bf2d091bd295df8e7e28db67e1437f06a837e29562a70d193d98a8c3762898b118a7c74a1cd95a58a6ce8a1e9606f21aa06d8a5ccb6399629314a99b58a3ce8e3bc628b01580320ac6287099a1952cccb0a2cc62833298e6589fcf163c6950626e8e8e3bb596f65b81ee6ab52072b98ae21984b338138a3d0e1cb2680f81aa0e283862cc920587ec2ba0e2473b87e93ee1ce9401885c09e885611f2b7a11d89edffa2f747e71f995dd89dcc3a3178e6129ec9ca29e51234009121856c43612741bf06fa15989ccbd60d88a3d89bcb5a03a626b44691ad899c1aa2eecbba2cc8a59615d8560dd626303d800553fc1aa53f60938718a3502dc0b682480593bdc85e3bd625f10b8499896ccaa81756830d19681895c506700625301a8c860ff624f32183f52efc0aa) (ReplayFast.packedGroup 6 0x4afc95e23c528301ba2792bfc91e2bf4f770218f7549ec06255f5273320a2f1390c68e390524b2b99249490cc92490526b156a11141dcd3a41d526703b9811104cc8a1044ecb3838ec906dc1b60b3415b056a205497d2820b3514f17f914d2bfcb6e2bf524b2d5a0353bdcea63bd4b7320b8b71490c08623d4f0730b8c463a38f05112c44a1c952373c596a1489d38a487c5860e052130bb8105464c13205e4f7732486e60fc4eb763e8dba63f4e3b126849e0458d21312de3e73b868a6d94a5b4908a5a3708dce7244a5b70c8db670b49db32195791d6d0ca1d648d7250893d0ebcdae8d242cf23589d60b38eae4b183ae0f189d9235c3ae0b38a5a4c088d64bc4a5b0eb82ce4bc8f123dd43af0eb82ce3df92d1235cf121dfcf664c2411b1df81190b3c8d62188a5a0eb82ce4978c4a49e92663db92710b3c2ce38e91923ad8c4a4c251930b38eb6442cf6a4c04eb721888d538ec2ce23583ae21892bd0b3c8d60eb8e3a4428f7a3ad92da0b392362e6919241b9211464ce9206a8a9e18083863f9820603da0de4b0510b29688d60eb8eb644292d23db92d9442cb9a3a289d64424eb7235a29a4c44c4b3c492f12a5d1c270c4a5b8c488d70eb92ca23583c64b189d6276c3460159605235c3ae4b292f23c4934a4d08f6e4be43af275921e0f18eb62968e3a00c804e010924a23590964c389da0eb926a04e922604981ce03d81aa60849db38e8a5a3ad921e0f188d6425930e2a5878e3158c5e2b78c4a4d28db23c79de2367a2c20cc926a0ae9c8a2768aca48948d72968eb648792c64ce83c64d08e3a3158c3a4c68d8235988d6537a1b64c391922398dc67e853233d993213add21e2968c5e30e83c64b194de86d8e562e08eb54c9de027738516731521f4878a5a3e192eb3e293414b8c876494dae20e64f773dd8f824d4523f7fd8fba792521f29692fa3df9301482c3360aea12143cc3361c450b30e09cb642c4d4f0c88d4e73da321353c3221a7a321296c9d63538a5a218a3124994a5b3538e3a29688624c0833648f8efe2fa8b2a7f5921d2cac2ba2ca4a5b0cd8d4e38e925206a920a218923e0ae8a9e835902e43c8ff26278a59494d20a2e688624c9921d482c8624ba4a5b4b8891e03d8a5a37582053cfd036482902e43c8d9e20e8f3e2964d4f3538f8627592514c9caca2ff53133de8f864d44d4f8c48f8649c905a40b8ff240a901238e8f7a0ba8b9a80c906e2a1935248b8e8a353910a8379311353c2ba06a8d4d4bcc3468474e3b38e92f23e1932d4a7c34621e4e3b4cb8e3a218932a0f1884e4c94e3b38e929d4c9cf664cd4e3b38e932621892c786e88d67924e3b2ba805631786664b1932e1fa94fa38e89d68a24e3b2188aea89d932a38e9f026ea86767b454fb2ba80c547fcb9a47f54eb8e3a391538cbca2d948b30ae88b1535e0e641d547f1a9a229464c91e2399191514ccb67e253e7726999d4dec1da5fe51a70f48cce469486f21ba3054a3c0f64a351f32f78a12451501b2f58a312dec2be18a90191dbcb8e2c543831db83822de8f7e5464b7b3dc876d1e8c0f62de82ba47c8ec2463476f1db87a1276c91e36781aa849a0d51dbc76e2188f7a276528f1d287a9430cb7e43047a30e095163da95110e0c3822768f361db87a1463c1aa2a6891e0ae918e3eb528b53e877a3eb43831838382215a31d22ccb7e03d91f11dbc86222c89da2e6a30e1db8f86514476f0e0927e2e68e8a3bc8c9a276906e4a28f864a3937a3be860220587a621c94d653a876e538528b3e1928922cc86222c89d9305e0ba698428b0a291590f2c06e305411b0f28119442c04201582e647f465b38f82865318736196507b1cf910a3eb50233a28ba28998ef13c1ce662e38d0a3bc4efb3a2a2fa8458f55391c08e0ac47ab0a18e451dbc7da41e43830e0876e1dd87a90e0c9d60e046df20690210e0c3823a087821b748b33e195191b7cb9a276a30e22c8f861b748b32768e8a4688d2e3e194e251494d653a882622c4e831e29b8e51f48b384390210e0c3821df87861eac9da1e8cf863e295110e0c72e22c87821dd89da3e193e60e086df3de95190e0d4e20af94d6276881621d886a3a2945253a94fa843833618a902640a902e0e090da42890f21ea87a27f786de3be8f062cb8e823d4814e3668dae3808a5a54248b322c95122e08f8a27648b36f980c622c94ed6f9c9da1e28f6e3e088725455b1334ea04d470cd6289591c28e4598328991f50b5e1763a885a20b551c366091c21438d6213a9c528559c5d6c0c2ee019810503fc0ba01b8c82255a2f207980fd665ce168ae42932bb8c820a44d7313a99950a4c25a0a48d728b7598347084fa143a256358a392707847611e844e61a9c666fb950f257806e35ba279470e2566ef91c26ff9c0214984726fe51c38959bbe358950e8959bbe70085266fe847a7039b0211d99821cb9c1a470869e3cb8ebe560441302084116c0e2566ef998f13a91c5660e2566ef84ea66091c67015983)) (q (ReplayFast.packedGroup 6 0x15e8fba5b98066113847211e972a5d1975a02f8cca174975225792123efa05210986ca1b4a0765d045d300091c65c2457b00480025c28b522cf976615e844e11c847a5ca97465d68eee31d8ebe7f3975a332968e02f8b4e2cf975226c806e2578d0246a91b28148fc610981061cd956515ec0025c2857a11c974515ec0125a396e601980025c28ada0bb844e11e972a5d680be3328c763afa26a5d4a0be25086c1004c00211d9709000c0025d68b9237e973d000c01200084965d14413412912664e43f71ae9579004d68e01a83ee2e4973e185904a3f18c0e0fd975a0048b365b684a21748dce5d8401300483ee15a881215e43f75cf806a185903a81480025d183f6323806a185904a3f18b365b68c0e449801213a80025d18a6e11a972a02f810207481ee5bd96b60da96e610494fa2788a263dd9751104c0025d1898a5d4841205d97650fdc9420fd4c8f32397610fdc06a185904641f80025d18ada39197623358f3a0fda1d203183ea3ab8ed65d097661a38e423e192993cec0120fb8575391c06a185903a81480025d18c8f55b846a5ca4c0f2cf8bfd2e4c60a00448132b689422579752288a20d185c01213a80025d1988a3238c7e5d981765d6460733583f515acada30344af0c68e450e7c95e4a040135d283820048b3e4d2852e5ad8bfe28a8569086c5aa3d541772b88ada3268ed639840135cf974a1458381000c0025ca974a0e7973e226851605d801240f909208686050fdcae22b78c9683c421b5cf821a5b685d23759761086c1e211b968d004c39e5cf974a145801220283f60868c865d741770e7973e5d285160fb817615d838105dc21a05d96f5086cada02180765d4979a5ad4177000972a12b968e034839e5cf80125d285165d68c7e0fd904a3f683e22b78ada2b9821a0258812263a25a5e6805a5d589e25ad812a07d8175086c4ae5a3839e5cf974a145975a0fb9752086841715c8381086c0025ca80d20e7973e004974a1458c7e0fd9046434808a086836a5b9861625081260ba8415185c39e5cf80125d2851631f83f64129126000972a0f88ae22b78dce10497625d98cee83e44af0e7872e0fb80ee12b439f000972a2f38bca2f18b4e2d48b561688b92167859a5d88a825b6974e0e987d2407861649e839e41394910e7cf3a0e7527b2f38bca000972a16687d25d3974a2b88ae61e486665d0504f000972a16897621668f3a5d3501f5d280025ca859a5d388822f38bca1f48b5616783a65b68b4e2f185a22a097622d48b92407904e3ce94a9413d5f620e96f629281aa5d5823a4ec501f88e95d1374d74e220872e2d48b565d0871e1e486ce5634c0f250895e258975288997552cdc0ba0788101204c0962b6891232a8de65d7480315e8381105cec22298769000c002004c6965d240030008ada105904a3f180123248c863238c7e5d4975e5d9975a5e693fe5ad968e01d80be191810203e89420bb8bbe5b94013000801216984162cd86d25d08ae21b28ae619a974a1e390462048801004c4162cd86d25d08ae21b28ae619a974a1e390462048012200d73e2268516200401310580125d480865b6957a5d885aa0004b37105903a8148002107841a33380c25d885d65b6417f0238ade2b68ae64a482b25308312043a1b1004d04a3f18fda00083ee2b680125ad80762cd974a14b8c0e5a380be1918102250890a278817d303cada4ff975a3038df65d54c0f2b6898e2428a221608381191c1d61914b37000809602a968e5b980be0bb932e49e864707b96da169973d004d04e43f904a3f18ada0288b365d586465d693fe8bd968e250806a02f921200496e52cdc0a22b69982289975a85f890a33297662508ebe34046472b6979a378975d105cc0e31b8c8e8ac9765000c4161cb8ada2d48b561c98646000905640f901e3248c8631f97525d7975a5e696b62cd84ea363907628897623749755407c002415903e2d4872e2d584161c98646303c3fe01f80765b996b6004c36a5bd40032d4872e2d584161c986465d386d62b68012407903a0009942109975a30383fe021806a5d493fe5a340032b6800202f83fe87c968e324975a4ff9751306c0c2106464719c92065d040135d386d6107974e1b58c1a5449742191801210655132d4872e2d584161c99205542c08a2b78ae604fa22d53ecad24ed97554d4d34a5c9850e5c2534b14c84fe5d7533b5bb82ee5a653372cf8bdd4cbc06a1a882ee57983fd3f8ca4a06bd4ce4188fe206b532b13c9a3d4c3d30e4ca99de1439a014cac53a1449dc54c3da16775850a79a52f34bc851a14a84f673352f34bc99ca13b99f94bcc4fa14799a54b6c9f25f349ef27b97d1444cada2f750fb3de8f865a24d4f44490fa1b89b261a99ba90c8cd4e8c883214b4d2d25608f8655552d33e28f7e5564d4f8c98d4d43ed1121b886961a79b31190d05682886413f4ccce8c644c334d956e43e84c11edc7ba1ed4e9b3a68fd14b2c77619752c34b09ea23779ea94b0cdba3719e9d) (ReplayFast.packedGroup 6 0x182c60a0e0561f7668dde767481b523881a51e46bf2a386bd581c7a62d18bfd456c2ca0ca502f3799c8107fd02e3fc81fd40cce8a4fc9c713fdc35a3a18e65081caae2df80f606a820622c496b06a891e2a6a0c1081cdc62ab891e8d5915a45890323fd896a37e820557dccd63bc55e77be851e74255933729e65560cbd228d557f2a082cd559cd7a135857d161ca26161552f0ec8c09548d522587966a2188f7e59947a32a687a1548cf8659a551f5479522749853a671552314c853668e551f6999d5a14b9f61546c15a1ed55177579f6e19f9ee101cc3e60fa8071544dff6530ca2647754930fa83de43853274c994c213f9491530d4c27484eab3838ea953eddd2684850a79954cb13d852278154c34c984f2739549378084ee798548b522949213f85166fe54936f084f26ef548b6f39c0213b9c1d51dc8da2378a720b353bb0e091ef47b93ba51d84f21499ccd51ddcee1439cb14eed1ee4ee853283d530f4c383814fac146139537f2d0a3854d2cc9255e532b4d2932a6d6534b78d932b4ca869a19d9e394cadb5e19b9b554c3d30e4d2937e13d93294dfd34a782852267e534b149852a13e99e90d3cc463a9a11906ec1ba0d34aa32a888e627f52f34709c11424d2f2424532f4cb9b4677d8692777532f4cb9b5219d9de94cbc6aa19e9b414b6ca6e23a509342492da14da3314b6d9aa14199dd4a4ccb6840528317c81fa078996d49edc9271e895272144cf1338381492d4de2b4521353b920f27582b1401c7c640187d1479d1e67129bce1a89b09479d1e66f286ae6c151e71a5869a6bf50a742991e61ac869e6f251e771686966f851ab2f48f4a2a050d72e690c5424d2f273b9dd61409a1541fd59251d881a522504f36f8dda70c501f2d49ffe4274fdb320807a23b4f773dd81ea07e98213ddd8620799a793cec50214297193c9c0628734e7f8ac8ee1391cb8e2d94e431c08b6523ac2ce23a8db1374d90662b879e63849673c28f0e4108965323c3e20f985dd31dcf7e5884c732e38c723948ee118ac73618a4adf2d28ade4834c733278c9a2c34c0f2f68b8e0fe8ef2335863d2e4c75239f4b373a28b9a49f8adf3268ef127bcb8633449c74359ec9226c81e209959515cc572221d1e60e0484732b89c5204df8e363471f2b9a3391bfc872678462b18a9eb10eec3ba4b697d91b3cc9e8bb461718597e1191d6f25fc8aee5f446175fc8ebe5ea45d3156838115ecf2e5fa456b1d790d241743bb27a89ed0c5cae22b7a0f9046cbca88040133cb9699000d74a000970a2f38bca2b88ada2b98b562cf811a1f487d619886ee21180120c583ba02982b20ef83290eecbce2b68ae602482b20c483710c5d74a2b98ae22f28bce04687d619887d21bb88460dd8013004973e000970a248975e17480025c2809e004973e5d1889a2b68ae65a3817e0ac96e60bb869a4fb417f2d58b3e0c9836a0ca411b5d280125cf8ae22b98b522d586665d0811a5d388861e4817e20483165d1871e19b86ce54743175a380025c28ada120975a2cd856a03195c905fc11a2b88ae6199974a000970a2f38ada1b080a60ac83720ee83163749745046cae22b9866604686ca05f86165d186fe5ca96b6004973e000970a120847e5d6968e07b806215e46175ad97425d280025c28b522d5872e19b872219184565a3417f5d0974a000970a2d48b56204817e5d1872219b845a2e4417f000970a248975e004973e120817d046cae22b986665d0974a000970a2b6811a5ad809e303866e1a086865d196e61859765303cae22b986665d0811a5ad8812000970a5d28c0e5d184822e44c0f5d28812000970a248975e2e4845a5ca86d23c9952d2e4d68e004973e000970a248975e149975a15a8b36532840a8ac956a3cb97652cdcada2d38b3e26c89b62899501204c0125cf80025c289225d785d3121817f3799759046cae22b986665d0974a000970a046968e115847e5ca97461b4866e00481625cf974a1488bce05f8375046cae22b986665d0974a000970a046972a174845219146c32f38375191c0125cf81ee03b81625d280025c28bce5d1889a0dd83de2f28bc62b78ada2b98b562cf80a60ac832a8b583b64e145d3000970a19b84525d1411b01880125cf81ee5d285220588ae22b986665d0811a1b485d25d146170ac878671145d300480ee000970a2b68b4e2cf85d2185950282f91c68b389b5185d75a33280be5d4895e0408fbe8148421174c0021209709046c0025c2857a5d6811a120974515ec0be000970a2b699424188fc60408942257a0be5d4411b004973e000970a2b68ae62d58b3e226866e530937e548840604682b24fa82ee5b94013000970a2b88ae6004968e15e85625ad974a1138472186861e5ca974617486664929742374866e1b486464df45d3004968e000970a113972a02f847a5d6857a15896b601885665d78bce2f28ae22b68ae61f487d619186621b2994241590624468fc631c81025d4894282f457b004968e000970a))) (q (q (ReplayFast.packedGroup 6 0xb3420317f816a06a89c2080914e3f98bb68ad561b1228ef1531cd1e8c053af4eb961512fc81e12f53af4eba17650841c32398b6e24781c13b1c86a3b153d33da9559457cf6a59049f7270891e2a2915e44f89f54ecc0665d851434f493b13cccf3245094c52a9c0f62a9546f5868f6a58553d33de8f864f453cf3e293cd511cf86511518f21c88d141ed07a3df8f6a593507b81a9651414d18e41488b1209c2ba20990792dcd46e2dc617759296361e894a5855dc1a50961535078f7e508606b3dc96494f8d3e281a6127035a015810d0f2810864930acdaa30a612303380d680746e71b983fd192ca9e1924b2b2fa83362ca611f556a29e5085577509955e1cd95a94fdc1aa51c473b1ce93f5558c1ee07e9a4953fd3664e993564e187564eb4b732dc956256a4f3f53f965120fd4a620f95a50e3c3363cf838d53fd4fe5294b732dc957651c547b2aba261390c82a20b94791c1c7063904a032f88a01841d862709895e70b57f707a81f65fd596307c99610e6c3b20e68b4a3005df777da1052f0c1827fe836a2f0611b0d187d16a6da9a1409a8983ee0fa60252bf01b92bd845e0ba599418b0638189844c6a27bc5c4736b82ce0f99c45843ccae360610b09a864d841df52643895e7cf60fb62b850262160f76749a3a602839e68c60f3781850274960df13d9a35835cb8e3938ee14a7c33a4a74e9f0f985be3a7455b351855a32b8d91467c14646760c75c6976e14696c5680da0207c9e61062c18a3635a7b44c9a790c9cb560c960c300b80520ac4f3b0008f3a5b160bb329a2fd77edd2668e85027815a2f7469dfa1409a2d704e38266457eb383a1414c3d7ea70498c50a4d30e0a460772d8a26d818dace13e9a99704dc12798599f6679c1d466c0ce466406302f8061086ce8a086988d812dffe3398f4236c603762b99161449809809d72e5e786d25e2533b4ce979d7f7df627f3cdba7d95f8f3718dde7db5ee32ea8e657b4ddee7be85067425ec71a99f5d78dc78e8b25e0f74b85067835df777d9f42258990977dc952255991177ac5961605cb372c9f61778d886645850662b5ddf6db9cfa19d9b256dbc6721a89b6d0c3c25e0c382b1716dc5a7d55cf777e9d1a1419f3173bdace65985366a25cb714d9a2d714dc527675cb3749850678150b36a285066a64e472b68e45160c58242c5c9b7d59d2214d9a35716de021419d21714dca66f9c50675a5b0b3289be5067e01a027819e6c28f4a6788482253a301711c5c22345c430d89ffe6d15c1b3da8f7a508417b27c81792c6c26e7f88b190a4c2926805c130799aa16ffced22d95be736b82ce0f985c23be5be353b8e656bdcc463399af56ead3aa3df93ad6e3c18a0e05b5b29788bd6d5dec6748868a6e653b34ec8f6a4eb5b533c183594e4d3ae4e193922da935522fc36a8aca2ba38497d91e0c78222f462318883950e9c6220e95b4788797d96d0c1fa07b9a356ccce1a2d95abb6a29aba1a29a755fad7ea64381ea60c599f6679a7d6c2c09e067836247c5b0738487ba455544b1dd944905cc12e05c5aff0eb8b4243159cb07399ca818413b0f081396b8c4364264063018810169eccf284244d71358381685dda67648aee6cd59fb540898a477530f67e980a076983115fc57e4c359fb07881ee65959df0cf82b1672c0da07359ab21ca175669d7be5eb8aee5bb400f82d800d667c1e261a59831479f61655c9422b459430da94ed622ccc63339d99608c19e0e0581316d9d9d5fec94224357eb07e81e26b157db0d88bdd5d9c3e626e9d155d8c2ee8b6575f6e8836a71a417301881d605c4fd7324808602f895680994b505cd4ce3f581715d6c98a8335757203903a0fc417b01e817a23b575302283755d3c4ea068549b5268d66529574b2708bf553fc83a20b95dd45fcc3683151573558f1d2fdcbf645f902645594fd5d1d1c271a57431469bcd5cfda22742850277b54b371a94b26f3444b3a9844950ccd6a35b94315cadd2a19c9ecd56fcd6a35b962555fdd2e690850278346bf36786bd136c9ba1364af33599621102c40a0e0429363181d66a8408302082910a2c4ea13b84f66f3a10666441c32bc828a0704d238548d2151dcd6215051a746990654decc920ff44db13687d124dd47624d52bf31e92bd12dc06a12d4fdb27c8fd92b7cb622b7527301b9271482c0a266042d700282d502de24602d4f3f3c08f3d2a6ca9248248c727588c522cca9a22c511f655911e0789379471c1aa8774967471923d1cfd43e1cf95bd187c61e0e048df23688de55f48d325988d15c2cf7a562513744d874a40356f72e38ee1571c82657156e735b83815b6c9ba8c556b73a3909e26ea0495a8cada88fa0e95a3c3e20f985d95a2e0e6361566b3a48b9a3ba54b314d99914eeccea80343af2ad8e690e8cf864f342d335f94b106ec8760e882d20b381b90e8c8760eb81ca2d883a1424ca122f748a72299c4915dc5764ee48034248801229c8a6707504336b82ce4105667426988d) (ReplayFast.packedGroup 5 0x31683e60f78c3e36191ed01cc07221592aa3dc88624a8407301c92960a0838231683e60f78c3e0fa877e21287961e79cfa1418d86779484b01c92960a083823168c3e4a98d8635aa13d1dfc0724a592a60a0838231683e630f9c7d1c4ded60e041ff06a81fe1c441bb0ec80560b3809a06e43af21f92d10b3c3b253641b738d8381013c0320f9a129010c52e732403300c80424b1403300c8f8600c80424ba403300c93020a0804e3158c3a212404f00c81b648b804e4c082820e08c5e0108c3a3958c56364931e8b4816a4a19a71013c2ce6dc803248b93020a0838201093423158c3a361925e4a1931e8b4816a237a14e3ae847268a403300c80420eb804e3df93190ebcc5630e83ae1df8282212cd86497477f01093224c643af010877e4be403301080323df92f900ccc3a2788c5636081b60a089e230e80328b48849015c33a0ec8371013c2ce3178c662368c3a41083ad010c04e80683b20b3804227580563a291fe8aa82e5013c04e4c4910a4c24a972549929013c60e013484b47288dd1e0ca965d1404f013884a1e0404f4e282820e08032015804e30e804257e91ca47b538b0a08c5630e8d85237c38216088de4e260db39990e1700c5561f155cf28a8bfd470d5d657288e6573428b4709c6a700828a7075fb7273a0e628c52371dd92357aac776897576321aa0e1566c78a12a523748d959a5d84f93217844a3e45bdf17c9bde7375b536d49e8e7a78dbe7a85b536d48de23729ea96d4db527a45cdf7378dda37c9fbd6f7cdce37f9fb56a4cdd637b9fbd6a1c50e6a1597365c995a14e9a9165cc53214b997165fd97e14c852e668597f65f853a6f752f32738a392a5ca9613c92f1835e0d6145853270c60d76f085266f75c136629992145997d579d5e679050bf8e090be70448df1658592237443f342843d6dbd4126db869a19b9b1d57dce8e57d417b3208179430c19687a46bf1de90c1186c1aa1af42830f18619007c28209e801d456cde27994ff7342a28d2e0cff63bc410f0439159210c842430461b1868b822324b7724a89322b4458728885852becb762be606b746868a7af5e9734e8db16d4cdb67a541c32a281c1080ca8e08042ab02582a939fcd0a6d447432d48e7d020c692020473b1d087396dbc6966db59fb67ea0cd10ec2e210e4e873a1a0d55adcb525ad4e7f2cf8e7d464c51246442d721c82d51b7c7da1b74f073c1a0b15d8d5063bb518f3c6a0d9453db667a18aee7ab4bb7463a2aa)) (q (ReplayFast.packedGroup 4 0x14802e0c892611b7c0724a6805200b83c28b1879648494910b0c2c21b780723da92fd1dfc88650447333188c3e399a0c252446df3de82c10b7c74a1f684bd0b0c2de1df805200b88220c892b601c93064aa83ea0b092d621e86dd0b0d2b649d82c24aa80724c1873217c83e60f780520fa834640196822f4934e16987f63e093462e6882a48c88aa440a03e0e2882649583be3e887966f1482b0f093c608b8e75209c82606a93167fb9331208c0724aa82de1df882249d882a4b5885e891482b4c185f21f6833644d89d64954823014802e0c842df01c83e60fa88161f182de4aa93064b586de20792b68c192750b7c3e60fa88161f1807220892ba20d883a4ac92620b7a24a3a48f724bd48230f983ea20587c620b882a208925a21b92ad22bc36a212477f01c83e60f7857621288ae0da88b6524877e4a648b73188c5a30fa2ba28b8d811dfd4921df92a922bc0723188c3e3018b9e2e18b9a399a0c2524929a4a98f824a848870f783ea21fdb6e777484b0f983de28188851e5cc6230f8e651dfcf6e4a943230b383b2484407331883de014802e30f83ea01c877e0c888ba53b9212836432383b807231883de30f83ea1df88b622b9be20c8477f0a08382) (ReplayFast.packedGroup 3 0xf783ea1cc8b868c3803e3c48072438a1c222d805215d40730b0803e3c489d61cc94ee2e1a30e00b88ae014c5f20148f8649382de4b340533e1926d00fc9d61cc8b868c391de53b83e60f7803e0d7836a444858228396a100fc7324778c62014803e27b9ff63a291d6623807280783221c082e50c8c3de0fa877d01ccc4e00f8a6625c893d00bc0721b792160b089d648e802e0c88e8a80ca01a2a1879600b89d601c929a1cc92fe4b98c5a0f983de30f8d823598582058836a5a79ff67fc88e24bb89fe0e1913d1e5cb9a2b08ab64b790524bb432301c92f63df92fd00bc072))))) (ReplayFast.packedGroup 1 0xb0cd6e35a95b1068c71e0689146011a36101ccd6e35a95ed014d7222f7403f35b94ad00bc02e00f8f864a9403f0b089d600b83e6))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(1,27952979976),(2,66942647),(3,13706939178440231),(4,7433265167522312),(5,14315832778760),(6,10384339718376452),(7,3663212247013032989702),(11,163),(12,195),(15,7188486255041054),(16,2142890537688967173133),(18,14041901506701),(19,11770663865476),(20,4510931880151392292),(21,81548),(24,9293627272469001),(28,14043766354989),(32,2111524470667882517),(45,4510438477393366148),(49,55673529),(63,3840672102620681),(67,14868145058439),(70,66968787),(78,105105),(80,33609554571),(83,3736558744915471),(86,27702433451),(91,28642218644),(92,3910693220522505),(93,32944531129),(94,3840053632571914),(95,14524545833608),(98,62202509),(103,316277885662209824451516244109),(104,3681493913052453508),(107,2002345297786442758),(109,66942508),(110,66929823),(111,7296518382493316),(112,4264879594445385),(127,739293992936232196104),(128,5439185239569),(129,5438644695569),(134,34291184305),(155,28641167508),(156,12252775786643),(160,98989),(162,12117486893101),(164,6202226479495185),(165,32677140652),(167,6836921314907270),(169,1182587514824305204605576),(170,7367579018531462),(171,7507624615810182),(176,14043229482029),(177,12252776573075),(179,81556),(180,4367838968524921506),(181,17555995586225),(182,6838846670842509),(183,2291045761039897),(188,19248976242696),(189,389390747736080220227266423816),(191,1755652461492973095444),(193,17486886589134),(194,14590177782404),(195,14593399007876),(197,8636626986706594),(201,7614348917024904),(203,10351841726713381),(210,23932512403),(211,4168023892815326354),(213,32140282028),(214,33484296376),(223,1016014860589587770385),(224,88108),(226,19662099983374),(227,1172812184395244645390),(229,21516594318),(230,54623391),(231,7225763712521),(232,17061789073936),(233,1792762621682010100868),(235,65045044),(238,8318039591262733),(242,22279223282185),(252,39209687077),(253,1081137647668801314308),(254,17144231340728),(255,20079522630148),(256,7331424369669640),(258,60115500),(259,32936921749),(260,20150530116117),(261,12117487982636),(262,39474187782),(263,39486778407),(264,39486770694),(265,20217230544390),(266,17211465479307),(270,13631055532167),(271,8776807593369736),(273,8668436978543751),(274,15899748822678),(299,14593398482057),(301,20080191621641),(302,20486200251919),(303,1173051027419577881),(304,3908494740427785),(305,10492441101620746),(306,20492646372874),(307,49108524),(309,61691436),(310,1144938178544640932005018),(313,16105367230090),(342,31863166629),(346,10387644708318260),(348,23666968716),(349,31721608356),(350,4403690527253647421),(351,31721608332),(352,31720032396),(353,7367647746415268),(371,16455825725612),(372,31854512684),(385,16455825729186),(386,90668),(389,4403832719413408364),(390,11760318274616849),(391,46473772),(392,3500504195612087428),(393,8812407772764331),(394,3320916275078392345),(395,12528164811287),(396,219929),(397,4403895196725782),(399,2301041589710710457498),(400,10387231585364019),(401,4403831274281687125),(402,9575584497410568),(403,25012299410),(406,4403895599917593),(407,32529542323),(408,32528492178),(409,32529540754),(410,16655125669522),(431,10102934672517137),(432,55388300),(435,16040147130565),(440,16789579000341),(441,1804118820303948292),(442,8597867883039),(447,8989152118927010),(449,7614282086576823),(451,7614282086575795),(452,42014252),(453,31863169701),(454,17208109275802),(455,55407795),(462,17068247822393),(463,4473984848106652217),(464,33481148627),(467,4439965969909390998),(469,4403895196728857),(470,1154930731657218584),(475,33484286612),(476,34291176167),(478,147225),(480,16241463476269),(488,4262747667444241),(489,66972859),(490,1533938094008709640),(493,14458252261035),(497,25550480554),(498,34291410578),(505,3465317336850131501),(512,16241463478412),(513,20493313791503),(514,20073078082052),(515,26737793322511),(516,8354804512938124),(518,3357092552821210654),(527,3465178944296222783),(528,12002890765314065),(529,16317298068616),(530,46220940),(531,34276210336),(532,32944517811),(534,33350342356),(536,127681),(543,6486178581738037),(547,17280318675652),(549,261619953289292855430646852),(550,6556816813358623),(553,12668048015932),(556,3664613341934097),(559,8635866365903501),(561,25953922224),(564,17554119163042),(565,15833180736585),(570,4313690222970371234),(571,11406618723912196),(572,11406619797654020),(573,11406619798702596),(577,15696548434117),(578,14595962014340),(579,15695473642116),(580,15696547383940),(581,8812407777735821),(584,62212749),(589,4294759441364491396),(591,15833181032070),(593,28494080651),(595,32928516740),(601,55924901),(602,2356472129819516875793),(603,2182315359256980497),(619,15970888681608),(622,8847113526539938),(625,4186037739807864891),(628,27971127435),(629,153),(630,2003436909767171588),(631,16451657373322),(635,33349544596),(637,146338497365299407103660951574),(638,42024588),(640,5984586069246776332),(659,14595962014349),(660,11757019469463057),(661,4295746327955415102),(662,16386971754656),(670,31998188174),(677,2143249838917807275016),(678,1425851497190273553),(680,11688644665709068),(681,4902630614200754700),(695,33480339607),(700,4474761653205916224),(701,11969020535539732),(702,11970670339830292),(703,5851778945556),(707,32805857988),(708,29046966420),(709,32805857940),(710,8741766842124436),(711,16315023723157),(713,211791),(714,1155122046089725489681),(716,2263949026666543655564),(717,34290911928),(718,29046938245),(730,8601357543961),(732,8950049662385215),(733,15902304210576),(734,5588619562386745881),(736,8776882227095736),(740,9859946361662484),(745,13837352907414),(746,33476151444),(747,16248964162108),(748,16311525660298),(749,34285383330),(750,1984404021099373068),(751,32935873173),(752,917783980101165745769604),(764,16314218419850),(765,576978741138353678988305),(771,2319560638287537860770),(772,1832616787200527),(773,2254256257095807560204),(774,39474187791),(775,4263160532183048),(776,19662509981206),(778,16936190451398),(786,2179928567371789265456),(796,33484819157),(797,8739768853895232),(803,31993716899),(820,17074967653012),(838,8530729728574626),(840,2291836020968150114966),(843,17549016788147),(850,4530145099213014178),(851,16792291452981),(860,31316056621),(861,31858448013),(866,16317982808109),(867,62232748),(869,55943328),(884,3429010235613804040),(905,17213353486002),(908,14594330651200),(910,2291547611502051149957),(912,6414430475682367),(913,17144223206550),(914,201515),(919,65137364),(922,16383207119558),(924,33350343372),(925,49102988),(926,50688672),(927,65392312),(928,33334586520),(929,33484034261),(933,34289608370),(934,4457805617201508002),(935,8988400770700943),(938,8953906156915894),(941,8390123085393928),(945,66952891),(946,64875241),(953,27425561140),(957,15899345904790),(958,4602448570858699938),(961,64343736),(969,3699312110344713),(972,591423155223674835986969),(974,7435606870226989),(975,4582425423911092287),(989,6203463698522641),(995,7009925527627107332),(996,2106430209860297110678),(997,49096844),(998,31871060013),(999,29046950533),(1001,2092665373828857369),(1002,5388629661773728772),(1003,9856648229432337),(1004,208749),(1005,16105368540813),(1006,32928516757),(1009,207625),(1012,2003120388528949769),(1013,2002453400643193353),(1014,22279759104525),(1016,2002450850902709254),(1019,144145),(1020,217873),(1021,33480880312),(1022,6561611423455139883),(1023,201493),(1024,204565),(1025,6697905711297682),(1027,10102389892739120),(1028,215833),(1030,16245767637147),(1031,4494292223374476442),(1032,4602520035490623650),(1035,8177089479221297),(1036,17556949020876),(1037,221983),(1039,201509),(1040,17556010027170),(1043,16241460829777),(1044,2301058784473187627537),(1046,19662509981209),(1050,8953906156130998),(1051,110737),(1053,32140284588),(1054,34156412992),(1055,4474127651742712383),(1056,213805),(1059,16934037429895),(1060,8810552217646221),(1061,53842592),(1062,8989294401258658),(1063,8777913827689634),(1064,215863),(1065,16792291459125),(1067,213813),(1068,3068227756445686286),(1070,3753198628265556013),(1071,11704364767277),(1072,6838367111687821),(1073,56729293),(1074,21516457627173),(1075,4403894786731016),(1076,204601),(1077,65380045),(1078,213819),(1079,8316592178887725),(1080,16791486146613),(1081,7330053753970733),(1082,32932193941),(1083,19662106279438),(1084,10068167183053329),(1085,33350345961),(1086,34156376129),(1087,208745),(1091,106697),(1092,33610372250),(1094,201541),(1095,6203463699599377),(1096,4121803489292309),(1097,207685),(1098,208709),(1099,7588219999861902358),(1100,8989020060222626),(1102,7329638200138283),(1104,34141708304),(1105,4511002387405675140),(1106,219981),(1107,2254761083292252940848),(1108,219989),(1109,17488499274923),(1110,8174883603511344),(1111,14594332207168),(1113,6274522591290413),(1114,8174891000975405),(1115,27560067226),(1116,4186670912200007697),(1117,28494080647),(1118,82073),(1119,63822508),(1120,7083676930625537058),(1121,7081983121665035268),(1122,4370912536454677),(1123,31591069338),(1124,11442421563660804),(1125,6838365632402564),(1126,16934037426823),(1127,7189454645172873),(1128,34290105531),(1129,5318266220830557223),(1130,8989291306385038),(1133,8812407778810522),(1134,8989158842396825),(1135,33481133752),(1136,1959036859202686713914),(1137,739295085164403106316),(1138,30646815364),(1139,8600682262505613),(1140,33604335282),(1141,34291184318),(1142,8812407777757850),(1143,109264),(1144,8174891812573229),(1145,12666437445685),(1146,16930540973703),(1148,2309633398274909084292),(1149,16039743163012),(1150,17073763371081),(1152,32528492181),(1153,55405747),(1154,31327619725),(1155,28493292676),(1156,21513970820),(1159,16241461893164),(1161,31721605260),(1165,2301059780303406329506),(1167,28639844517),(1168,22276404709925),(1169,8319482697179192),(1170,14390073049232),(1172,97439),(1177,13491065852421),(1178,62215845),(1180,22279761463817),(1182,4259575142562191433),(1183,34290919608),(1184,7328126363509257),(1186,674370982311033580561),(1187,1533938095216669201),(1188,32928516749),(1191,17480567057563),(1199,22279225379337),(1200,16386971754544),(1202,17143679251123),(1204,65110068),(1206,2208609394161232725135),(1208,130719),(1212,16249392306828),(1219,7330463116982289),(1225,7330466882428973),(1226,6486180192348720),(1227,4401999415700646442),(1229,33611420826),(1230,7436566794369049),(1234,2002029534883618308),(1236,8318034482592301),(1244,31729752772),(1245,17142476016260),(1246,20075361880580),(1247,33484296391),(1248,10774465837557287),(1252,3465178534250840080),(1255,14937676148390),(1257,28491950096),(1259,1173050512037243550496832),(1260,9714810699393545),(1261,14183645126737),(1262,8953282705329818),(1264,63530651),(1266,8317831813843536),(1267,17061790122512),(1268,25803128884),(1270,27560064148),(1272,984146665660279490415749),(1273,8174478147244077),(1274,16105367230093),(1276,17144229513944),(1277,1774171616173075472911),(1279,31328406153),(1281,32140282060),(1282,12527378382359),(1284,6486178581737525),(1291,9330740770671108),(1292,14039202945560),(1294,14389802781321),(1296,49102996),(1297,17475181249048),(1298,33481142455),(1299,17280317884556),(1300,32939009701),(1301,7258857692533897),(1302,12803046144542),(1304,39487557126),(1305,39487557135),(1307,17481641005120),(1309,5412662378652521484),(1310,14311923921425),(1311,20081805642249),(1313,7258857692535430),(1314,12117487992877),(1318,7190827280662558),(1324,8314803318716461),(1325,39489129990),(1328,28642216589),(1329,34290919625),(1330,8174470607165965),(1331,39489129999),(1332,106641),(1333,16317843855514),(1335,103072),(1336,17281662946454),(1337,7189451021032068),(1338,16240656597037),(1339,109216),(1340,19670831480345),(1341,16455824414892),(1342,4185544604816269357),(1343,1958819205922527670288),(1344,28507736741),(1345,8777570231616674),(1346,14521590422153),(1347,3842321375579657),(1348,28642191501),(1349,4295742611177134133),(1350,7402901781444267),(1351,8319476780027949),(1352,28507678796),(1354,20217232912935),(1355,106655),(1359,10774465836771379),(1368,3753689549730226697),(1369,16176637893260),(1371,39489129993),(1373,4582425148228403257),(1374,2003120250418372100),(1375,4293419477325346861),(1376,17276559788172),(1377,9293624185197060),(1380,8174883871946800),(1382,2291582373524235956360),(1389,7472851218407561),(1390,16378902418055),(1391,14044571664429),(1392,18224096758276),(1393,4582069452442730015),(1395,31866329741),(1401,4257884089357463597),(1405,17143288410296),(1409,66953403),(1414,8777844836622985),(1415,16248978569254),(1429,17075373451443),(1430,20285681060356),(1433,4602448914733434018),(1434,33484271799),(1439,39487557129),(1442,16317172766874),(1443,25547589262),(1448,16315562956954),(1453,2301077229759097554074),(1462,1144938179108622620771482),(1465,45144653),(1469,17144231350485),(1474,34123842100),(1482,4257672150975017525),(1487,3320641957800210477),(1488,5781240204777997),(1489,16240655497261),(1490,576978741138354081641489),(1491,7187526471714861),(1492,20708397701),(1493,2430751112710671),(1494,16039743163045),(1495,16236749551636),(1496,66942642),(1497,4529722125584520842),(1510,31865277069),(1526,17208107942541),(1529,16386429344305),(1530,33350871717),(1533,2562979757172204040),(1534,15695472822345),(1540,8315282064963622),(1544,53811756),(1550,2143576213353649967630),(1553,2199348791139014054414),(1557,1922161172280878633606),(1570,15965227896380),(1571,34291184366),(1575,105161),(1580,1921998196476869644842),(1593,27295045803),(1611,32932193938),(1613,17075369240229),(1614,22280833894933),(1615,32931931799),(1616,55913101),(1621,14390073040969),(1624,1625876454459603950601),(1627,1921636923615767436297),(1628,4257178062232508942),(1629,9714463336041988),(1631,8314803318716973),(1632,4259567977453869605),(1635,51726893),(1637,16866924914324),(1639,6203463698511889),(1641,8599512944781884),(1642,66968759),(1643,14041896524423),(1650,2272848034039918042762),(1655,14589372738180),(1656,8989152120500386),(1662,31326309029),(1664,3753196968252285449),(1669,4402420800562690086),(1675,3428728348857628717),(1694,1206402839224251176275106),(1697,1570932611300325607438),(1700,16386971717681),(1702,3068227749865069581),(1703,4257390680574286350),(1710,3212343361267591694),(1720,8989294123896482),(1725,17143288410324),(1727,62496461),(1728,9293629689696774),(1729,17488500063915),(1730,8989158171563685),(1732,32946117292),(1733,16930138320534),(1736,16386971770940),(1740,8848005273324694),(1744,7327978187137545),(1745,4511847229231809165),(1748,8390129546780720),(1749,3753268998083475509),(1750,2264039626700227691149),(1759,2198934745580054323342),(1763,38083116),(1770,17068237815824),(1783,8390129546745905),(1785,3068295850866527269),(1791,4494257451994549398),(1792,6697905175218829),(1796,6203740993378828),(1798,25809714712),(1808,4512023151092253325),(1809,34288289963),(1812,4257390820953446950),(1814,4258728101975980077),(1820,17556546373836),(1829,16317171196587),(1830,4258727686437894189),(1832,22860613667),(1836,4259572526912403501),(1837,3427669027654228517),(1847,4295746327951757361),(1851,4257178062232246798),(1853,4258094783273662509),(1857,16040145816205),(1861,17273598334602),(1912,4257390679756397064),(1914,16455676807308),(1917,8177094318133820),(1918,4185333086266882093),(1923,4293419473298552877),(1933,32931145275),(1938,64072388),(1939,23376050819604),(1950,4257390682329872429),(1957,17486887374030),(1962,17135757772936),(1966,4601074521699088026),(1969,4402837091334253093),(1972,4257883677040603181),(1976,8777777462478996),(1985,14319200804929),(2018,32943220915),(2019,32005739068),(2026,8601229325293621),(2027,4258728515105497133),(2029,8282786502117530),(2032,8390120394246725),(2033,103057),(2034,151333),(2035,16386402603068),(2036,16861283309733),(2037,127633),(2038,16383207118025),(2039,16386971717692),(2040,17075374771400),(2041,174925),(2042,34288008379),(2044,106185),(2045,55937172),(2046,13353362459780),(2047,32139748506),(2048,31871062732),(2049,2125489689979423114394),(2050,157473952929481541835665168741526),(2051,8953285390736538),(2052,32931145362),(2053,27836910734),(2054,127648),(2055,33073499286),(2056,7190485437323908),(2057,7436570828765239),(2058,1996074744839839223940),(2059,4402421487757457456),(2060,127696),(2061,4257389030488955400),(2062,66683001),(2063,211743),(2064,1425216662904513032),(2065,20217227660815),(2066,8848283238243482),(2067,32945591468),(2068,199463),(2069,4258306301824622637),(2070,6556135953077380),(2071,15696548432516),(2072,4257389157724477966),(2073,3681986010541005449),(2074,3429009813364828693),(2075,34290130107),(2076,203557),(2077,16996028190855),(2078,9436912354597380),(2079,7047339814490758),(2080,14458251208363),(2081,6836920641457284),(2082,203559),(2083,4494256552863166118),(2084,14321217251468),(2085,17274131786894),(2086,16245767606917),(2087,2092913038017704470),(2088,201523),(2089,171807),(2090,1206513730503195102030865),(2091,33753787108),(2092,65137383),(2093,199467),(2094,33482459832),(2095,28506688165),(2097,7436019187087405),(2098,33603546797),(2099,27432946341),(2100,8390129547567212),(2101,8315628494551597),(2103,3751926207688759851),(2104,34275423922),(2105,31871313050),(2106,16317172783258),(2107,50691256),(2108,4185333081423501837),(2109,2143358984902933510156),(2110,3068227622630611464),(2111,12668049100935),(2112,30646815373),(2113,4186248707267662384),(2114,25012299415),(2115,31871047845),(2116,3753474320061712917),(2117,2356453844824823001250),(2118,33604335274),(2119,6767926819455033),(2120,33073468039),(2121,14252483613319),(2123,55939717),(2124,16796194261652),(2125,16042699105430),(2126,4476206695104474778),(2128,33350345893),(2129,32931145365),(2130,33199580821),(2131,8315625251559953),(2132,17068239912984),(2133,17480556773400),(2134,15973971222692),(2135,8386962402663078),(2136,17075375810764),(2137,7189454645172868),(2138,31854774916),(2139,63822540),(2140,4601073143009588365),(2142,31871062573),(2144,7189798242556548),(2146,65137387),(2147,15971962423431),(2148,17488500085946),(2149,14590714915474),(2150,31869474987),(2151,34275423914),(2152,17208107936397),(2153,4403828864796645421),(2154,32529540757),(2155,31854774933),(2159,16248989605436),(2160,65874060),(2161,53291148),(2162,15966583984263),(2164,17074301029576),(2165,4602202074095644322),(2166,25816236076),(2168,15967526668424),(2169,34288008315),(2171,3826243864808688186),(2172,20080193718788),(2173,1996074744839839226504),(2174,19662099984910),(2175,64072340),(2177,14183645927050),(2178,1425851497592925201),(2180,4511002383646787629),(2181,14041767813261),(2182,34273848982),(2184,66974903),(2185,14596633102989),(2188,31869458595),(2189,62246572),(2192,66968763),(2193,49903267),(2195,20080730593317),(2196,20080730589705),(2204,16245362606747),(2207,1187615010387600432001186),(2208,32946903764),(2209,14592597373077),(2212,18151609473545),(2213,32946890917),(2214,66974395),(2215,6767923043789337),(2216,7614489725056148),(2217,27563743892),(2218,66952887),(2219,31590016658),(2220,64342227),(2222,16868812359828),(2223,33469329046),(2226,32932195507),(2230,9714466960714244),(2232,2002345645007969798),(2233,39222266389),(2234,13491067975685),(2237,16040144767620),(2240,34290919656),(2242,32944015572),(2243,110751),(2244,127647),(2250,15833585258121),(2251,17070934780480),(2253,4511847229231805581),(2255,3842111861181967),(2256,6555159626017310),(2257,17058553428539),(2259,4602449396973798562),(2260,34290891963),(2264,33737500306),(2265,5357938585176137),(2266,5992357174729228),(2267,5992346437310989),(2269,17143959741093),(2270,52238241289),(2271,35595243017),(2272,11704364718605)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s28224,get4 s28224 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s28224 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x54edbfa14284fe66289226f054b352c850e13f9d3952cdcc214c9e193d9d55e5558f6655653b355c87e254e53970568bf215d49fb1fe87de55043ab0ea89f92a8de4e7f98aa1469c4ee24895ed352d1a6109489b00b8d49206c89a206438730c8385111c2e2111518f0f98bb519dc6764ec510338893952fbc3e252c4a930f99101083c3c208346fb1bea149194c85e89189ba1f3918e19483950fac3ea3858395067c3de06749f72fb89f520eca925d2438f20e838d2f0c1962f04b1b2ea8b19136e246136442b26e842a0e555ef00095ee13c850e5e055ef5db84fa5ee55d31fe87fe555556760c850e609549303a8059523cd4e7fd8e5d4ebd8fa14398a94e6ded24e69cba14c9df14e6c4fe1439d114e5c7c245547a34e593ae1f7948e4e6960250595f21e895e94e5c7fa1fb95d257694824e595ca1e8940d4d4d3525c3972614997194d4d35214585325e053535ee851e5db53474d480025ee85065c6457b2f28bc6524857a5ed5317032804d3ddcf7670a9a82078986d4a0d31600592824d19829487c196101921d4f8d31600193464f898294d0d5667a453174c59341570e07e5d48125541d5c257b950661f55ef147852662155c363698921459915559c532739550714c98c553dd4f670485225d054f77049c1e14b9bc1539c28287654db28a8a2268254d734d813613254b304f80de016401b02f801a55b52834f8928200554af8a58baa85054935f88bdd51ed6922f753eb5df8bdd0c9cb3e0c953e34a097f5440ccd644053db0a18105277ca5e27753c725081d20ba89ca2ad947a4f193e204953c7032a1254e2cc4e3d8431b1e2831a128534f257895263c534707a81de600531707993154d0d96e07e99614b6c5d64b64fa33158fa23d453333a887294c8dc3e1a39c8d4c7cb8e18f8b154c6c272016480b01a88094c5d28265b81d6683531335484e54c2ccae3e653077ab9e9a3789ea54becaca4be530332b83553fecc823fe52fb2908a3632b89ce3e652ef6d49bde3799cdd391ceba39152eb33c83954b9c4d20574e3f58d8e3e58b514717a85ee189855113ac4ea45152df13a93e90e0e0ca0e0435713a8355209c4ea20948db13a88d9068c4ea06852d77008381430d0c20e0458716183810a0c2820e052cf13a94e54b1c4ea88d4bc32f083814aec4ea66b519f13a919d173c4ea173517f13a917d3e0c4ea3e0496713a8965136c4da0e042d30b483814adc4ea5a252b313a96e54abd5660e0523f13a923d45bd16e0e0529313a9291189c4ea189481313a88112ecc4ea2ec52ab13a94d547cc4ea47c52a713a94f541dc4ea41d52a313a9b114a6c4ea840529713a9d154a1e15e0e0404b13a80492ccc4ea2cc494f13a894d49dc4ea813526f8a98381498c4ea85a525f13aa1ad0a5c4ea0a5525b13aa165495c4ea85c524f13aa05948ed3da0e04ee713a8ee53eec4ea3ee523713aa065472c4ea639506f13a9fd135ecd7a0e0456f15b8381159c5660e044071018381403c4ea47245571558381158c5620e0455f1578381065c1960e0454b1528381154c5520e0454f1538381134c4d20e041830608381363c4ea36344e713a84e535fcd7e0e041930648381083d06e3028b4a0838055308c2ae2c5481f207900e308523321780b6111c85e11144ef000923213c84ee5c652335db84fe5c3516b22b8a2a45a522f0b38b71485dd8e6419f267cb950e7cc51470268366245914547fd98a14999a147bdefa3af9f6144fd1ee44f9e9d47bc4f21499e2d465df92785850e7cb513f1439dd1003e05200351377d59d221479e6144cc2ee5708105442e0d671a9bce1479c1d440cd520e5403300c92353e4c0323e450c300c90c106fc03206f509f00ca1d52f0c0322f0509b00ca1153a7c0323a7502300c9a79067c032067501f00c98553e8c0326b84f8300c9765188c03218843a700c83a53dcc03259944db00c84d93dbc0325b642d300c82d13bec0325ad4ebb00c909d3a6c03240748d300c88d1303c03230346ff00c86fd395c0323a64e3700c9021364c0323be4d8700ca34d02dc03202d42a700c82a5352c03289f42db00c82d90abc0320ab4d1b00c919531ac0323524c6700c9505318c0326784c5f00c8d190a7c0320a7463f00c863d315c03244c4c4f00c909930ec0328214a6700c9ff926ec03226e4a0700ca00927fc032801439700c8c69016c032016420f0838395237cdc664448db30fa2310cacb3e2d5832922dc8b675684fe78b48b714c850e732477f726877e14c853a67048af22b9d266609e6522bc8ae14585327a748af756852673a48871439dc921bdd32758852673c48377909e561ac9cd520bc82e7b19d2120bc6961a79d5520acca67e2482700ca2363618c5a34e9665208dcd214b99fd1e5c1560dc477f753852e696473365f94b11c0dc6214e999900fcd6a00f46df2578f250e1cc527b8a1890b9c2e60e19eb61a49f210e1c2e61aa86767b9432316d823d0b9dbba6de867a6e2407f01f8299) (ReplayFast.packedGroup 6 0x1fd87da57f460718d8fa64db945a0a443171318ada2b8a2960468b9a131802e0c595f633b86062f38ada2b984a212b8375198cb9a3a293f2209464761ea0c6148852e5c3461747585c262344db7d89d5a1ab9bb1131d27e8c0802e3a28b9a53184c61208d0a34587763648f7215e8c668a68ae23a5864e1bd803a24f85c243184d915ecd5234e8575136d03215d44c749f848e8c044276088a3d0efd78a5c6868a5bb43bb51694810b6c2da015432b0ca93563e1935d0cac8624d68f7e4d7432703280590c4cbce4668a6505fd22a05f8f86486417f48a88623df922105ecada2b9a195004c47605e847205f817a0c4856211e809e0f7836a0ca8012143800211381461649491004c17a0c4836a11e832600484722b682a682f97d25ea97e25a996f225782ee50a432b00484722b682a682f97ae5a6933a5ed895e50a431305e809e11c8ada2b9832a0ac84d905ecbce0dd84760298ada0a9a0be00483262f18a3e54883ba0f78ae60c4823a2b481be2f183262b682a682f8a3e00495220ee8ad20f78b4e2a0844e16581790eec3ba5b296d227996cd0c9c56649783bd004c32600483bf2f389220dd4327004925e15943132f3837105ecbce2f183bd004c4720f78ae22b68ae62d48b56004832602982b286a866205e836a0c4842611387ae1c944272f38bca2f1a11a1c285a60efc15e524432700484722f28ae22b98b522d5871e19886c2027923105ec47211d8329004c0125e486162f397ba05e80020dd844e5ce84725ea854a3ee8d5e1b4859616497ee5b78cce0308426415a0a24e0858e1e497c505ed7ba5e484725ea8ada0a9a0be5f48bc628f8bce2f284b2317879a1f5828222791c1004c44e11d8bc62b682a682f861628f8bce2f2864615280021f58fda00496ca5b196be0c9879a87b40132f28bce15287d60008b522d584721c88bc62b682a682f8a3e004817a5eb91a65e9417b2d48b561c8807a27c84c680995b1004cbca2f3854a1f58ada0a9a0be11c800205e80120ef8bce257847a15e46474648b522d584721c88bc62b682a682f861628f86462538ba63ee86d23cb853a5eb97be27c867a5494f2f2b682a682f96ca0c995b223995ad131c13281e8fce3f7a0b63ec84c63fe879a3cb9795464c6161b04ba75b0853a5e7494f5e2853a5af46475cb853a5ac46170f78bce2f2809e18584761f587ce11381461699491185c56247a80021918fba185850e2e946172d48b3e11c847a3bb91ea000979218597ba5fc879a3c89601191d1ea00085620278ada0a9a0be464894e1915193158850e46451eb02783de113814616484765245193158809e2b682a682f894e6694fdb32da2b1317cc5e5ee85125b14d5f5b5853a5fc42a72b682a662795011d1d5a61d19421004c0125aa4ba70da96fd05ecba65eb817a5b14ba72d48b561c88d5e3f68f2e4698ba65af91925ac51a75e39732464c79a1b495953f6d7d62e996d5357d6c22e997a5317c50e14296d12e9c07a27c91923f649ab0608059136cbce0db43bf5f58f2e5eb43275b18f2e5b542a70c98bce0dd83de2f28bc62b68ae62d38b3e02982b213689b212083be0a944db2b98ada02981220ac417b04c81790c9cb4e2cf84da0c9847a11d89b1136c09e2b68ae62d38b562cf82b20da81222e9848226c432726a8b4e2cf83260a0929a32889b204791a50c9c92202783de2f28bc62b88b4e2cf995a26c8ca21208c5e343845a347929a1558d5e0c98bce2b88ae62d4996204f805a36885d613691ea48b873a5e859630609491656c9aa2d38b3e12189a608891a60f7809e2b981828638059469e21646949ab2b089a95aec00265696c613c96b9656c50a13d976d26acb4e2cf89aa12189a55c8c47a3bc568b5a2850a5c856af13f96ad62dd95a730852e62d595f363828161ed87a83143db0f483d60f69d65656da2e14298b564ad92a140850a6c9592b6d2852e6c658e763999fd5a4d9f65a49a39639da1a13c9a4162dda2e67b84fe66e587b5ae85165ab586f798852e739557f14599bd54ede028379e614c9d00e0a0482355f882214284fe67351e34c98df647846f73b78b661bda1090a2d53a0a2568b5a29a21615dd3a693852e7cc58273788dca5b653af4eb98e94d3d946644850e62d51db258934e7c242632b9826247657f7029809e0de57676f59c8614c9c615d4d2962f754932d58b4e2b994915d2dbca715853271254b37bc9f1614c9d0d432c6d6432875d42cd4b273d4eb36a790b214c8eb15d0dc5a5d0850e14c9cc55d0de2a13f9d4d5c9d87a14398913acda866a749f76a68eb1010ddfa010850a27d572372e99e614b9ded5b9de327db84fe75756db69b9f6e14b9d5d5adce5e84e8c3627b42db0b682cd3acd95e65684fe65949f713f99c522dc8b672c48972258eb227d569f25982815a4c4f2684568b67984fe66c56834b1a1d1599d54651793ee4e188b2553404301099f557ed97273b55f3011802a5d3553b1e0953a148851613c9bbe2489985)) (q (ReplayFast.packedGroup 6 0xf421b0c5821a0a084c60af8576463885623144c70279325086c2be0868316489969e03143170c582190a0c21a0a0831722e8e790a0cc320af82820f1884e4b787810afc3c665782823018c0a2d18a2a0af8cae2158f5e230859642f42f308b8c090afcf9a0d58f0e3d4421b215a0ed057c86205784c600b8e8a2e6a032806821a43182be0bc8b363bc8c628ac85a60c58a5e3d285c211e97da16042f32e68e8a05782f208687760ad84c63b582be36b8f5e81b86f5086c15e131802e3a28b9a181870a6bd821a4fc8b3632d82f21bf89d61cb86062e6870a8c3815e80c85ae3668a8617c9fd68a685aa165860a1608eb242c816219e872253f866218d86be19694a51c8cf86206467b0ca867a3e187211bfc77600b86fd1c8d4362ee93dd18dcbba0ae962e18d96351c2c6060bc815e131988e3c28e668a5a2823268e8a3d7a06e66a86f7163a2ca18288b61b1cdde37195151afd3f6567465b1ba865a527466357595de2da958d18bc7fe1f946072e6802e3a28c7218b8f721818ff518bc4c600b8d850bcc15e00b8e8a0bc8c720868b9a3fd84c60bc802e36186077f5815e131845e3b58c42806a0322e68e8a62383922f48bda8a8860a0da8b310bcc4c60bc8c2e8c242f31818b9a8c389d605785f27f58e8a198a29a1af872e0bc862e1b18f86550946a20787de18246c72e6955a554870a53f945e54c954e2b58be66278efe0cd883a55246bf057802e2cd821b3138219198c60680c8a862e6a30e275815e17c9fd6131802e3a299aa2ed86fe36685964fc8cb61cb858205886623e194fe5178bba553460780c8b9a0579fd6131802e3a290c60af8dae3d7988e16991aa0c58b763b58f7232d858e18288b63b984db37196e50efc87e50442b711c972107fc3be07f96ea1ab971107fc68219f96e1067c492586415f00b84c6057819e1818d8615d85c231889d63b58b9a3a28ef21cb8606057819e15d92260588bfe2a1a01a2189fd66bd85c617091d68d48f0a0da84da8c38dae16e82b61dd84a24b280ee07f42b70ad94e28ca84a118cc5ba12844db2e68e8a3bc8606366815e06785764898bfe2a1a01a2189fd617091d68d48f0a8c3836a36b92ca48981621368632198d5724e38bba51a46333128dde6d89cea1ab9e65136c63237b8dfa136463355686024e34607057819e15d92260518b9a2ff84c63a28f5e81b988e4a585be60883163b584174b08dfa6a441ff3e194fe07f867a1bd90ce6ae962e06a949d07fc2f254c954e517833607f43932dd8cf10c5d88e2f49fd600b8e8a2e68b363bc8e363dc8cde6df419f2e68bfe0579fd6131802e3a28cb60e48ef2067988e3dc8bd22f68f0a3c38e6625984524088b761098b0a8a8419f36b84c632d8316806815e00b819e105857e2348f4a710441732d9c45067c4c632d8316057819e711857d067cb9a2ff9fd606743931318cb60c5a01a2e68bfe0579fd600b8d0a3478f726c2857e4829b5a0678ad10c5c4c63f68bca475811a05785c215d415f2e682be05795ce40c42bf2e690c640c415f2758b9a00b84c60c58662057841640c989e0af8ed63518e8a4fc9fd67118fa2623a1c2128919a81f42bf198815e1058b9a3a2802e3bc8c621708d0a426415f2e68e8a00b815e3bc82be3c28f0e31942bf0578b9a3a28ef2121a01a00b8b9a3a28ef21dc84c66238d3a8a68d8631888762ff83164fc903246d835e62783321758bb60fa881633d88627f58e2a0e482be1c889d659942bf0a48b9a18189d60af87261a6866e03d98490e4cb9a40c989e00b8c622058e8a2189fd61318e2a1af89d64e982be0ca874a4e4415f131847e3b5872e19885d20fb83162e68e8a4fc88627f5802e8068bfe0e48e4e3e79032278989e0b48a2228387761e184522ea82768c4835e2f7815e3c482f218c86bf4e38f864e1463318c8d8623485e220581a61b1945a1af956a1f895351b1d45e1af954518ccd8683d82fa07b83bb23799190bede5e6319e660e79d710bcd3fa3e193ed057e31209d84c6393a01a2189fd638a802e3a2815e069a29a23488160be83ba1b1a0f642a90b642ba03e18c91060bc867a18088a90bce1fa0bc80f607b88aa52543bb18187261af945a0ee87ea52947271b486791afc2ba1afa1f9181c60658587ea57246071fd87da57a42fb0ca879218186c61c9a1fa40a90120be8b7e4e887f64ef47275169365181d0aa42da03e18ca1fa0be8b7e4da415f0a8835e057805a24e904233c43938068b9a2ff84c611f872e0c586623a293f22189fd638a802e40ca2826278d7a2838c463c28bde3dc88ea0cc8392175a29a2ed88161e187260afc6061e482921eb867a0ae82be51c47af1fd940a8d047930ca82ba0af93611c9e29a2189fd63a28b9a1c287223e1938d1c8c2923e193b2516896a55a470b53f945e4fb9546414954d181c60653f829219e86f6529963641496151bdc6361fa95d519ed4224f594021ba940d181c67a181832a0a486d33e187da505467b4e98292) (ReplayFast.packedGroup 6 0x1499c7a724887e37f9c8521fc526074822261c887e3738b9e16e9c9d361cc9a3e083ea1f34d5f21391090c9c08a04f832534bce9282349df28489dd1e2c31e1e24cf7798959279b4c3f30f8c5a36087910ebc3ae0578cf33de8f865624cef14c806a6b1957a76542f37d6853275442c30b082f1334db966cd9b9e5439ba131cca26028925931ac1460d897da424a205259cd1632f40333a480311c4d22625983c21c44c631dd8605317c776851471327597f631246f31c482ae1bc4c4b0de99de0dc4c4732988c92f9d5c652f460f03da041031c3c653b80c618348cb3518f99183c60e2324bd33718dde5b64bb711ea3752e9cc9a31a462f18b95321fb95592a5ca966499f7a2579f852a5ca9664889627df4a972558a952e7dbf61499be92ddd1ca5d44b571ed97512cde0d25f9977e36d97852ccd6a614996992b7d7e214997b5293d7d214997ad28cddce1439e6127cc5261439b3d279c4f262e496b6d384f26d9494f2538df2456494f7d48de67984947773850a683493f5a494ca53e491710c891524ec93a24f85221429bf924fe36e707493b8da998914ec53a71a9c3214899a114ec93a14e91fd24edc1e14a999124dd502425a0bd245d5ba12a48eb3788dfe79a48df35d87c224548d32f68bce1ef8625147c51e869486f3c492951adc6b61ae9d29147c86e14c851e79c48c7393876d230c092498478726e8cea538471f1c78785018cc7a01848bb2d38ae24ba48ab6969a5636d9a5d0c8c58a0c8487f02f895e01ba37e04044e700d803a8ab84e521dc486335857a36c48572159b761ab9d01215c68219f9b2d0b0c3460ef819a0618d4e2158ae6385982200ba29a4358f062e6a0325738f6e803909234587c20b0485700b805a8048e9211142f30d182f22e695f23fd8c060da83be353a0128af8ade194484f05191ca4a597d9018c95e33280623404803054813e200483f160857e3ee860920ecc5620cdc463d448273469331207c0ca03485da4c485e91cacd1a1ca481b2088dc601047f734f8f1d1f9c02e3938e52391893a0e547cb80e90fa41e42f30f082f11ebde121409a451a1c7ae74f868673f47af1ac867e7b647a762d9a2d1e8d7c25f28db65f147930f783e615d47874408bdd1c9ca2a363472321e922e42c470b44d9342149851675346ff61b9a0d1bdca9e2ab960d1bcc37a0db8b3a29946ef4f4955d1a4dace2799ac119ec1be24d466b02792cd198d6e60b5850e14c9cd1196c6ee1bc85ed18ddde25c9853213f98b918ac1e6077981e14c97fd181ce922e68ef1166c83e59444db6b29a96559950e6b044c74a78375104dcaa14c9db50fdcc563d4439328980a286043171fc862d0b9d80614298a90b5de0e5b942bf61582be14e853266e42bf72d9d19068d68a5cf406325791ae46c911a3f183ca05a8061012c2be41f94a220c95a100fd2e200f821a0128aca28a81a26278ab628485aa0b98f120c58a262758f0a0e4836a544815e00b8e5e41083f60b58d2e1ce9f026e09eb21a492d10fdc4721238cbd0e4c5965d142e73d58b462d497da30141a3086804a890803e2b28a2a2ad80720b9989e0c589d6068431705789d61e842e7119844e0b0c2c222d41a3086804a01c99aa00f8a2628a815e06842c337784d9068c9e2068847a11d961e0b0934e6468db664542c30a08dde7f342837d8839e7d141a30b081a20a0848a1239de222d839e3779f450b0dd2a36e9d2d068dbe6767404b00f989e278821a05791de2ff8c0a2cf8b462d28b9e0899606012819a0da836249582c26bf8f5e3d487a2169859a2f48f0e0688a2e49d92b65a08cae31ba2ea0b983160fd84120e48dca7dd44133729ba50fdcdca74b43931aea2e6412912664e9ac27d2957a76443176e69d966b19f5e74883f67d642c300f8bfe2cf821a30282265818b9e2d18b4a0128362495836a06691de62789e205785aa36b8f561e88bd20688a2e4a892b65a08cae0b98df66e69f3e7d782c274842e77499f427da9b9e0b0c4128b941a328ca2f682f974237d88b5012c8763d78f5616ba09500fc04a2ff8b462e58b9e0688d8e17c821a057952e30283c21e985aa36b87a24ed9f567ca95be224803d068c04a4778bfe2e58a4e2e78b462d08d8e086815e3d7a06e3d4858e2f48c0a29c82264ed923654b859a5d080161e8847a7d59d967cf950e7d4404b0688072363804901cc1461638f5a7fa9295012c21a06899aa275815e1e2804900fd5be01c943200f87de12f404b012821a06899aa275815e0a0c73a4e6404b08681a266a811a275822e01295f20578472027847a885844e5d392ce88485ee3c48f0a3d18d8e19a83923138cb632e9e4a25192d24cb82e6143807250c862a0b041a3275821a08b804a057859636985aa36b8da286788ea2b48c362e594de8c3836a36384c60c58cb611c809e06882d61ce92d24cb82e614382827ba431757c8315131cc3633443170da821a4d19c4205792d239787ca43842bf41f95d90a0c0720b08832))) (q (q (ReplayFast.packedGroup 6 0x8495f20d8836a6e885aa59f905640fa2e687c9f721a29ece804992e1dd96b5084c172645801e767801a7db89e216b9ace0a081e62899f55072c4b68de903905cc01a7db801e767817216a848a16b803e1249f327be9ace7d888921b58ec2306905e07290d256a875e1d98f6a8a7417305c9f561248df67d841cb34b87c905cc5620069f6e1659e0a16b9ace74a848a2038c127be903a7ea86a20fc9ba27d1898e2ef401f00685a27db401b0079f560ca801a0079f5611e8bad043c2ee03e40638339f45007c10e006801e11d9915007c01a007844e767854a369847a7d880627d18c7202b8cba68f817224381c905cc01a007854a36980627d18c7268f844e76789e21648171072c5923c981d66b34063006847a7d8844e7678062278839d018c01a007854a369847a7d884727be844e767a21668f8ec2018401f0069e0a11c847611e844e7be99167d89d9e62280be007956e41890663f190fe0729f4631e895e3409b0247b9ba23ee9f71072d98e006417305c9acd007c01a15884c204c9a3d006d7ba369801e00683ce15d92262009c6a07299161e483260d280ca16f9f321129d9e3339e6a74a836260882aa7d183f240ea05254a9efa0c782122688dce7d8434b022836a467836221391f21f0834a0b194562ac8211072c44a7679c6a00783ce48985760069d2a36997ba01a956e0f19056196836a40f9f466e88c920ff868a7b387b226f81ca1ad884d26fd22615d8da65ee948629888075f687c221347b307184e61adc7c231a444b00783ce16d85750f1c3ce489801a74a956e7f283c50f3dd2a3c2991601a801a00783ce369859e16485a67679e0a1608cce55b8d3604f905640f83c61969f462338c9246083fe381802e1ad9faa7be84a65ca86a23269ba2026920243a93c2346844a19446b7371848e7d8465b28980a24b3432b3769e69006c32a7d8801a6459f56376849279a432b3729f55006c01a79a9f56007a1be1649d2a1199d9e01a858203e832a1239ef903ed56e4188fc602f81062ab80f9006c0ee00785f215d801a16d84a1006c01e17c857660485f24899d2a7d581fa01a801a25089567d18c9e02891de244401f007810d150cb5617a432b0bb975d043cdd679a407737e9f61007c0766b3801e645810e1539e0a20190728228462399410f366801e645810e1249b21043c01e64580766b39d2a0f38da6124848a7d884627be8c7e3319d9e5339056392810e46795f24ae9e0a0aa8d365359f461e388ce021918255e8e061999729043dace76794ce415911a7be80760229d2a36997ba27881862898a127d1808623b924255e89422ba9faa1a8972a00b9ba20998e16199a0120daa1a256d805a1ec939e043401f03b9ace01d81ae74a991600781e67d5832a1539e0a201907281c83c712d9f6248283f27d1432b01d99166b381ae0079c6a0da9ba20799f5674a806a0ca848e119920a7be9d9e7d186a24d2432b74a9ace01d991606b801e0799c6a0ca836a6e89f5601a80ba7d88c7e0f1845e7be82ee1a883fe44c9046250895e4009f4601f8aea88943c774a9f6231f9e0a645806a6b38d9a76784a6533957a415868a1ad8e4a7b39f72535865a78d432b0da9ba20d89f5617c806a0588da65ee84b20e4884e1509f46422858a324914a767957a533868a1a890567b39efa44687c21238bde7d8828226f8a024af417f1e3992d007c0766b39d2a36989d60ca801e00f9141007cda605f80ba0f3854e6089e0a04da2e22018a4629290727d5a0722b484b62e594de7d8836a4829ba22c4801e4e941af0f19c6901ddace74a9a3e48985823a58f0e64580ba075807604b8da61629d9e06b94ce29190623f181022508ad227881713c3d2263c2c4923669f8e7d84e976b39f5668f81de04b8dca7d89f566b38e7a1199d9d27ac95627a942e8a441af03081ad39ec0c23f84e675339d9d38dc36a6e84e2b32683e9369c3c271a490f250895e2439f45084c0ca08495c1190ccca03086da19084211bfc6fe42e4d9361f852e60047bf43a87be1f091b51bfc6fe145852267044ef2b884ee0f98d460e548bb2d488b931bd7da52248572159b552e7c22a44240ff8189aa1020c09e248929235c900e6639f6a30c8c3631b9f422e7847211d844e7bd99123649c6603f80826b292ce278836a6e78da31aa912103fc2ee0da9b9d020df627d08d9276680be01b88ce5ed80fe7d48da28608fb689c836a47c87c26e780827b24da376683d27d89e0634c813636885aa7d9988a5339056392918646094d60948e0a1e386667b24da378181367d88d320f491961b58c1a4158e4a46184ca094878e19989c5364c2267194b9f2488d727d8894e35c89227d89e6613e9e06051809e493998e7d092927da97b62e7974e278834647c8f124409eca719836a6e78d6a4624b9f35c822a719487f35c892221f9c1e7198de671a487f0a289226638d7221f9c2670b9c322e78222618950e6fa85ba36d9c352e7cde270a487f0a289226638d72) (ReplayFast.packedGroup 6 0x24c852a35185b685e913607ba0f514ac3a213d81f643591a62888ac224c80f6275852a15c8cae21293024b18fce5a08f725119079469c3a20a4857e171801a17f8b75435c3a20a48d8e006857e1718fb617d8b7736e9e6d14ac5fe44d44f7631980a14a851a13d801a621926a62b484f0518b7621390d5465dff224c5193833918f61a9c662579c5d44dd8c644d9e6514ad8c614a980907dc1f66d09a0107dd8c664381f6602518b6b2895e6b0515f6329a060759aa5447d2263298fdd08fc23e447515b0cf9211452c32216d911f44783a1450c1e66af4dbf4508df236f9e6d450de623709f59425d096365a1f544dc95e79751077189c5e2549c65440deee7bc89527bd50fb7989e662549e5d435d7f60d0834649350c76469f4a2579f6542fd89a764895e766488779788867a149fb26b9df624c462f5be96fe14997050c5c62e0c589f931dcda61fb8c7524dcd9624d50bb257893120fc4ce20f4fdf489a19a15c411304489310e8c3a20578fdd42dc566290509b21982d9249c92624c43a30e88f8a42650af2e589313d6d10e24c43a30e88f5942ac5c616b857130ad1da7c44aef2bb8c293d9c5c615f40c70318f65426c0c66ea478b03187890b1c0c60b1459b031859918bc0c618b431703183151c8c0c61c8404b0318049131c0c613146f703186f51bbc0c61bb507f031a15141ec0c685546bf03186bd1f2c0c61f2507303195d10c6c0c60c64e3f0318e3d414c0c648b5043031a03940cc0c64574b730318b713cfc0c63cf502303195751cec0c61ce4ffb031a11d3f8c0c65264fdf03191413f3c0c67064fb703195bd2bcc0c62bc4fb303192d13ebc0c68cb4e330318e313e9c0c64bf4fa303192f53e7c0c656a4f8303195a53dbc0c658a4f5f03196213d6c0c64ea4f5703196313d1c0c658b4f43031954d3cec0c658e4f2f03194193c3c0c65914f0b031963d3b0c0c658d4e970319641399c0c65924e370319625379c0c65074da70319421357c0c65094d2f03195d931dc0c65034c6b031955930ac0c65544c1b03193ed304c0c65554bbf03196512ebc0c65284b57031949d2b4c0c65294ab303194a92a2c0c65174a6f03193d521ec0c621e4a63031964d297c0c65574a4b03195a1291c0c657842cb03195dd039c0c603380e60b2959921fc346189473f031873e592453b2b682a682f428b0a2910a14e887e8854a0326b8931048c12224c49ff627893127cc9ca7f68931279c0c631d49bf15fa10e15c49ab060939524cc93226f89aa3e1966126fc9323e189320578f8a59749ab3de8933031961624c80c651b496b1fb801924ccf7e0579611247c19626a4747031874523ac0c643892d1060c18223a490f0fa89fd23ac4d215c48df0ce83a5234ca664c6489767d9a6a13099d921dc34627f48630bb9c1e0da9b5d209caea6d7a02e096945278e480303e9d911f0c2ba3eb47b30aea09d1e5c11a3d4a0e631543cf2f6837109bce760f3416f05b826e24092591d9da8e14c9ae91ade0ba3e646831429dd9196ca0e472857d143d4c248f44b77e39fdd112dad23719ac90fcd3067ec8de67ee43cf35d87962ec43c748985764d48d5d0d2d30a49a8d3e35096ba2f743270c9801a6d284fa6d7432b0ca89e6636432b1438526629432727c89690c7c31e14384f2794431f770852677c42ff78884fe75142c72dc887a1e942ab15c8a2a15d429f0008f3a14296ad0a0c93230a421b086a06a6e4421b0869b2a1a09cfd086c6ae0bf42132a791c507ec1ea743869a74841eb1aba111072c37a89c923906bc222467417323488dd049ca8a270891e2b58be2239889501dc87220940630a782c5007d9d21449d69006c0623e1801e0068da64f34063369801a018821a0079ba9018c01e06b87c9007cda6057801a2189141006c1ca0079e6a05c9ace0769a3e71a83620188bfa078991602289d60069f6e36997ba07a80760498ad24668f42424407705c9ace018801e79a81e264589a201d41eb0079e6a07899160069f6e21d8075072c01a7db97ba0079e6a05c9ace0769a3e71a83627ff80622fe81e2645808a27587923698a5e2ad9ff236b8daa2f79236049919a38683961028576808915505cc1720ec9c6905cc0620069f6e29b801e36997ba171857e04f89de71a8bfa0d897da81299c9018c01e79a801a7db9f5607a81fa6b39916171857612188ea7d8401f06b801e0069f6e018991611d9de9018c01e68f801a7db81d616b9acd007c01e767801a7db8da61659e0a71a817264580be0a09efa07282aa11e809e7d8821233292ce6b3836a8119ba241880660bb8fc6041894225780610aadc6a05c99160a0801e7679efa0069f6e74a84a601a85aa16b9f326b386d60798c1a7d59056482903e7d18c920c783fd072c01e7679efa02f801a7db8596782856274a81ca7d882aa6b385a67cc86d6106905640f880a0c7c6a238d42ab5d581e67d1920a7d5428312381726458da611c9d2a01a9c6a0069f6e0079d9e7d881ca)) (q (ReplayFast.packedGroup 6 0x1e78ebe760906e769432302f83226b29ef616b9f6655b90623f19b024979b9d0c8c0be0e8816a59f839e4189eee3f19b024979b9509fc1d20859ac26b286de6a5413303c813a01780fe07583a209f813227e823a0c89bee0758f264f9432303f83a2017832227e427f49a801f017813227e801e006813a03c80fe09f89322b383a216482f209e81d605a9ac20e79a9509fc13200780fe03c805e09f9a320ee841f0e881d61649ac10eec05e27e80fe0c8c23a463427f04c801e03c80fe2579a3a184827b0e881d61649ac904cc47a03f401f03f847a017801a09e813a00780f2543813109eda321449dfd04ec44e03f4133781851268e40f304c80f283e805e03f847a04e413360280f262b813283ea036017990a03f83a205a847a1138472644989a63a8cca09e983216b85a6646990634d86d61079056392911a132878e0c88dd109ec0fe03ca0fa11e9912113989a332805e6428c7a11c98ea60283a205a98ae04c83d680d88ce01ea0460309056417a0a2446918643488f60ee991a16a99061b5827a6388dd24e0825a6478fba614427b2ba805e642925e614993a09e827e64787623ab99350eed11a39283d6017990a2338d3653591821e3863a6388323497906e614993a64740f303c8d4685e80fe16583b904ec9fa08e986903cc0fe602801a14d988611e99123778019017c0fe017801a03c813a602a03614d988611e99121658db6646413b03c80fe017801a04e8322160847a3779a390c8c13a03c80fe017801a0bcc59636e9a4104ec13a0e8805e006853607583220bc43ab16495f90c8c0fe16585926a2847a11242f3017801a14480f203f858211e8dde78142bf07981f265940f304e805e03f80a20af8a1a28983220ea84e624c80f200b84f6051858a16494925f640f313989320ea832203f813a0af8a2628683a2017801a2f284f6165858a16488060da850e0bc990e7489d966b1885603c89d9143c9322ab83a113dc3a22ab9741139c2be289910d0eac0fe04e82be28983a20ea859261a845b71881e669f43ab01797450c8c2be627850e82f42bf66382bd0bec03e1f242bf028813a496805e0e886364b38eb2079974200691f637788b5090c01a6c885965d08de222d415708e873104ec13a02880aa0f0837904ec1567f1813a242415701780fe0f0824208b82160ea837a0f38e760dc802e6639e7a0558a660c884e6165858e81d82be3d8872a2dc42430f08d95017cd8e28891de01740fb0f08241017c2fa32a845a82f8912241805e02a8a22232893203f90e683e89620d58042123882211981a2043846a03e82ee64a997911add6a14099d1043db260439ca5116d10e2888d8d05bc1e60759a3503fc0fe13d816e0beca2e363429b26c893105bc16e27e80fe13d8c0a2ff83622cf92a905bc4f61c980ff13d87122e7816e11a829a11682fa147913624c852a03f8ac2885452b0be84f605b846a0a6845a147913624c8b9e1c48ac219a40ff0be9dc603f813663180ba1c483a266783d614784f605b846a0a6845a0da868a13d82fa63180ba1479e5e01b816e11a829a1169136041845214a468b6319e5e01b88ce7998fbe3f08f8e44688264af451f663816d11ac7120e885fe5db429b0a6816e0be846a6639e6675c801a218950e797446b05b8d7213d42fb1c485fe0e8429b13d816e0278b9e1c483a21e4814631ca216278884e138834647c886e3c5829a31987c90a6c5fe0be416f1c483a217f816e1c485760a68a926d7868a13d8b9e31c9e5e73695060e8801a267893203d846a14792b21ae912111acce23b49fe105bc7124d485760a68a926d7868a5419cda01a84f62e78c720e88b12214904641290024498dbe464846a78ea2da03d816d11acce20e884f638a8d5a201846936fdb5e797801a1478b774ac99392a4c4f60e8836a11ac5b6667416f24c801a7368c8601a9e5e15d9b5e05b8852411904a400912623ca02e464846a0069cda321806a579852a65d9131214c01a7368c860ffa2e6464851d1a2c01a15d829a16e9e6e36d88ad0a6c4f62e7871215d8c7236f893244d950675c83a2006829a0da999e1718b750a6c3a224c80f67369b5e0a6868a1a886ba78e95e6214851d0a6db5e736806a15d801a894903a411a052400829a8b6a02e78e8c9a3858a9255b9e6d36fd50675c80be0069cda32184f62e7871215d8c7279781462508dbe5d3809a84b9b5e35b8f71464cc9a736868a1a89e3a5798ed65954f7301a88ee548912644a904a3f293da0ff4dbf2b08b9f1c483a24c3801a2e785761718dbd2e7c4f635c8f71229c5fe2ab9e611c4c712534486363184fa62b47131c48ace24c84f6063822a4648b9d1c4c4f6063822a0068b9e3ed8482229452b2189e4113dc52a1c484f514ac52a15c998e14a8d8e13d92fa15c4f7366389f914ac52a3dc89fa469ccaa23250d73c4834646d4f7313d8aca363452b13d852a0f0824d14ac4f63258d462b28d8913dc3a207d829213d90d627891a62888ac2) (ReplayFast.packedGroup 6 0x4af9d8286a9a1501fc0fe01f85a203c80fe007807e16590764d1801a335805e12385aa4e690b25d181024dc803e041e27280341032248fb503cc01e01789fa1c9805e03f807e165801a18d88b6714950e747850677f407f007805e01f89fa1c984b5026ca12201836d01fc01e03c81460f9805e03f848e119807e642988664698ea6268086324859260c957a1a886a619c985264798e20268c9a85190ea0d98d1a3e4407f03f813a119848e03c801e017858e16481021c9807e74b9f4a6b49fc27bf9da27cd806a02e86d671b841a04c965901fc48e11985920408726006858e12c816217c8d2a01f9d1e5c5971e14f9a8a7429ca674688ce01b8c8242180ba333956e1b59bce415905e4188d4a0da8ffe4348fc66c982ee6c0894a25681061d88e6e44b82560a341070da812e1b8407f123846616481021c9801a01f9bee55b905640fa252051974a5bf91e642986720269c3a5d390ea284a08101fc48e119859204087260068c8601a836a041813255e848e04c8726006a25241190020da84666cd9d860bb867601f9d820439a1504cc36a353812f0ef810f3858c9a0daa2b9041c06a6b09a966af9a76324956e1a89659040c3a2116836a040801a3518c9636289e204381e66a281066b4410f8ba9f3e7489d967d69ac66e68c9207a9579040cd62040810e74893ca7d68cee1a89b99043c1e66a29ad21a481076b08fd66a5410345094b103cc01e01780fe03c8102043991a7d2812e324806a363848e11989e228a9efe7689f5a02f895604188ed04bc05e04080fa007410f04080f2007805e04380fa017990a0218c925a6801e03f812e123846663a989a85e8d3e13a98521a8957a0ff983240e85a6814832e641412f00780fe0899869043c10203c805e03f810e27e812e01a848e1198d8e278821604c86a27cf9d9632480be59694b504cc06a08586a20bb880201a8c9225586e504bc102017810e27e8c96007812e04c89563d641335ec9b9a0d992b504bdb960da9c5d043c01e1c9810304082d503cdd2e03c810336e801903cc05e747988600780fe03c80fb1c989f903cc0f21c99d2103cc06e119848e6f39d0a0da810d007c05e03c801e04c8102055816e6a281d604b80fa05989fa4398c9608e9ca60d58e7a208423b017816627e846603f416705b801e03e810203c81566a281d60e8816603f40fb04080f2055801e05b9a8a07583a203f80fa04c42177bc9eee7bf8fd6761416f085813205b8d4600780fe162a17a129421705b815604080f201780fe08583a210781d605a848e1179a960e79ac9085c13205b80fe03ec0fa08e826d03ec15603e416f04080f2055801e27d81d60e885020179dfe324926603f89ea439816708ea381055c10204c80f2017801e49980fe164859e42a85a620887a605582160e8816a059850211a9dfe0e7956e324a0f2415848e40f911a068947e0ff92421eb86722ba882a45941670599ca24999d1e72f9ca62338d3602f8cce55b9056392918613282521e3879e73e816e4608e06199416f322992e74c415700780fe164810203c90e607c86120e8410303f8156659859e03f8156659810268e85ae3719a41040c0f200799b667480be04c80fe055996616499ea0179a3232496c64998c9641d9a423338d361089056418903e3928fc60ff85a604083a21239a2251f86a219c9a4665e9a1e43aa1461e3939e132812a05b913a36392b63b283522ad99c905bcaaa3f541030748216040895668d41570179a3200799b6324813203c926603f81a6055816e09e89322579a3a325846612399d2688827e55e8356690427f32596c61a986a219c802e691997a68790ea385a146217827e17b8d3a335839509fc7be725427b03f80f202e805e68c801e66d8c9204c9266250827a32584661238d1e6749a2204188ee23c89e22ba82961739a4255e86a63989a45041d116449912a814904a3f2841a0ff8736041427b03f80f202e805e68c801e66d8c924999a3a09f83fe09e9116449912a81491b23f2967e04199d2168845e6909a223318752340427b04c80f20179a3209e9a3909fc13203c805e68c9a3a412912609ec3ca2788d8d055c3a204ec61203f413303c805e007926603f801a160813204e877e49c895644a8fca16482be56195f904ec01e03c80fe04e815616083a207583a904ec01e160801a0bc80fd04cda3214d9d1d007c0fe17c83ee0078d6204c8546422915203c813a67480be0f4805e68c806e2338cae11e847268e9a2283d967e2578cca31e89e241590624198d8a4468fc643f8d264af81066c08d024608be238b8af904cc0fe03c813a007813211e805e03f89fa09f90be09e8216462427b01780fe0e880f6059816a11c83227d0827a6b29ef678185ae16990c634d956e4158e4a132878e271925e41b9b9e3689f690c8c05e03f895e6b085ae37190c509fc27e11c83a205a81660c89d926a59d9a7618c7a16b859216983ca7689d6a76391164498cc634da0b646c84ca340878e)))) (q (q (q (ReplayFast.packedGroup 6 0x52294f64428d4628ba17a09f9106254828d1a9d0ae300410f043904e70d8df2727424b3dd824910fc77610f424f0f0824d0b2c6a605782ca3e18f7a58242cb1a9815e2918f6a0b246bb06a861a82990ed1a9c6ba5808f861a946bb3e286a51aac3c253b46a734b8f7e0b246871848379196c9ca196424f42b8685064c19209346a325782991a4c5e606c823d1a3c31600741f760897f9038c29207d80e229a81cd042c08e04280591a2c92629f468707c8c0119dcada01f46734268866891466b42ba30d199c1e6302465b2498a7518ec5f60f08c0918acefe2ca41d3074a365187c1d265543a3074974d073c1d2073424f09383a1092c24a0e844ef13b83a1047c11e0e8419306483a1184db8e0e845f72b283a117bcabe0e8418f06383a108ac22a0e8422708983a108bc22e0e8423308c83a108dc2360e8422308883a10edc3b60e843c30f083a1179c61e0e8410b04283a106cc1b20e8420f08383a1090c2420cb45cf30a8a01049cb6e04945a318a801d09fc27e719427b09e9c61167d83a28042e31d99ac5018c33e01840e70b880e505cc17215745472f98bbd104c4127654073165807114fc03620742e70b9801d14dd3b23d0452b1629149014c4e2014452328486590cac32a007421f087854d147ce122e9439308b8391146c94224145172508911144c942242450f26d8931142c9a624c45072408931140c98a24c44fb263893113dc8fa24c44ef2b1893113ac99224c44e72608931136c97a24c44cb25d8931126c97224c411f0478931045c11624c446b3438931117c8fe24c445b3418931113cd1224c444b25f8931108c99a24c441f26889310ffc98624c43ef26589310f5cb8a24c43d324b89310f2c92a24c43bb2e889310eacd1e24c41f324c8ace0e841e72b08931077c1e660381de60d41e707981f265a439f6b59a4a07599250d9d15e0d981e207b99690d9d80e07698350cec2e24308c390cbc94e00643234a0824709183a107ec1fa0c89b2e1a59b990c8c1fa6e142f344f801a79984fa78142d754e894614884f267c42a717f9171000c4862d382a6000950a29d89320b585f613c86f65ec42d72f38bca5dd977a25493e90afca4e5dd42972b7977d020c9ae24c82960af808263442bf2548962633429726b829624c4007254895e001413b0af813a55f9a090afda32747851a79740f303c98dd0a5de8e63589567a0428f1459bd109fdbda1459c2d09edbd61459c2909bc85e480421726b821624c42576899a4a67099d66988ebe22090c9094c8821b586bd087c21e467423b1ab9579085c01e08581c614298b1085c2167d441eb07a9f51085da561429e2507add4a14b9a55072c7de00741c7694981669589ae42e419728c9fad062caba24c416f1a19f3a746868e7af4167135800d055cb7e2108af504ec52214b9ce104cd822072400f15d8d3e350857a316857204c800e56e813a2478ae62f7400f003857215d81320d9819634f8d4286891122b9920d003c57204c81963168576014800e34f8d4215e8c3205583620b397da2b9816e2fb8166177416f17981671e58879055c57204c8196316836e0cf833a299857204c8196014800e15e89d60558bee177887a0578e82126415715e8432178413315d857234f8d423108c3204c413b022812f56e8a65014cc423168c520148c3221d800e4809441014c5723108c5a15d8d4234f8c3221d800e48197d9003c57615c8c4230c8d3e350812e003982213b97da302400f15e800e10b85e1003cc5a15c8576363819615e800e56e950a299a0e5003c57215d8d8e062812e31686ca34f8d4215e800e0148ae65f640530d89336065891e19e8bee03880524ed96a280a40530d8800601483624cd97da5a897365f7979a3f48c925f3400f15c85763638196062812e3168d3e350857a04e891e19e8bee03881560019c0a5c09c8a7189bd66fca1a20039b0e40e86ae20241574ed8b96425413b2b9833e2f7413313b8c6d04bc57615c8a2a34f8d4215e818a04b97da10b85e204c81c64924133316872634f8d420658a662f7412f316857215d872630c8c52310909e15e8ae624795ba83f87761f2410f7219c8a3709c29040e056149a0561459d4503fc3461f540fb2a58a0103cdea22579e89020de7e2579e8d01fcb8e42382ad017ce26319401f03f807e11e808212d801e03f805e01f847a03e408301780fe007807e11e89fa0208cae28a92a5020c0fe017807e11e85aa16b8596113801a136808264298ae62699122338c820f58d3204d8cca5199056392911a46084ca381878e374906e86a991e2dd9851020c07e00780824a640bb05289dd020c0fe007859601f805e11e844e16b801a136974602e85aa485847230d8cb6020810e04b80f2040412f7bb950e761410f77f950e75a40f304d80f1040c07e00780fe017847a020844e4158fc259f90be6c0836a6cd40f30068d320208ffe392911a132878e1e780f27d39ec286a8666334825201982ee1aa828d03cd50e) (ReplayFast.packedGroup 6 0x9a43fb5bd84820fe4233074823110ac3de02b982232e8c3a27f85160ab8a2218284d215f441338682d10fccc561f243cb0fc832e1a792450eed43a2ff439f0f58bfd0e4dffe33983950d6c3c20de41f307c91dd01ccbda01c850e4bb8c4e24993b90b9c54a171841508ac39208a98ea0b9988214b980600f98650b9c39e0b993ae08a847a1c587260d6439f08a847a63d926a63e859636d98fd0e4c60a08a435b28b839108ac22a0d6439363c98f663b8952280435b63d8dfa630422b630822a37598fd08ad8660e7835a0e4822a48298ee62098c218080ba33598ea5a597da0da802e6138b1a14786ae2bb990108ac39e0d6822a6194393630839e0e483b90e7d8c20e783bb37b98f90e7c3ba0e7982d0eec35a630980607685f632594050e7cc960d68d3a2128cd64b6435b0d698c10e4d07615b435b38098f10c5ce1a45542ff32a8f990b8ccf67d48dce7d642c316485ae18288220108dca439415b0568bf215f426b30687e24fe418f48998220638aae1c242532ff824342b8b86145423b6bb9ae636d9ae9089c3ca11a8299002c00a0b2421f13382c9082cae62f18bce4b98059064c4ee06441df077839d02dce8a46e8eee07483b900fc3620da806a08983b20be8b9a80c803e1c992924d180b6122848e1dd8ece1a388b6371866216a90061f487c600e804600a826a0e894e21d389fe07eccea23540b780c87264a4815e4e680b63458c6222d872237782c2006889e1bb40b72e68ff680c87264a49346057802e02d8c622e087223a195122ce842a0e840b7124920a1a38386243403f0da82fa1db8bb680c8b9a057802e0d8806a1c9934602d803e1238ee222d8e8e37186627ff8e9a36c8cbe06280a2144403f0da83620be8b9a80c8bb601a934602d835a35384923b9803d02dcbb600b8a26424896602d835a22684921a340b7122848e3b88efa1a3409b1d1873d01cc3ca143406f02880b501ac06e1a384e2082848e004807201a87ca0f98b9a80c8ee21c983922598eb901ac07201b801e275858e0f982da0d8868e082848e004836a1658c46087877680c806a0268d6a07e409b1ff87f216687a2086809a3ed421f5ad8e81082c58a004806e129868e138814616380720d887ca031c3e639f8b9a3458eba3618ee901bc16217c84b2165822612480ee08789fe2ab820a3fa908208e8072164858e0f982da12280120da858a0c584e2031806e0e482420b0948d090c1fa1fe8f6a29741fb5c28c6901bca7a2ff939e01b40c728a86b67c181fa031423b51d84b503ec0fa1fe87fe3d040fb3b087f255c406f09094b229582e20948411004c58e08984720518012164847611e806e21b929a32d80c32ed87c901bc14602783620f988de0e8801e1c697da2848a1a28080fa2ab8016173859e03d88822758f2e06a8a6d01ac392165803e007858a164836a0bf806a6249932610985a02180c21ab849501ac06e7519fa27e99ade6eb806a31f823901bc06e7568dc6757406f01b80be12b937a125903a1199af112bc6ae6ec8dc66ed4497324937a55e903a7ef846781494610bfddba3719dbd00fc01e1238466482849600f9d8a72b9db213f806a1a59d6e4de858e411836a76a90d26ce88820bb876a3ab80721f2403f1238466482849600784ae0bf848e007920a119849612b939a02f806e00f85aa16986623ac94b6415903e39284f273386964de44f3535841b1e3868d00fc06e12384ae4e680be42c86d600f841912bc48e165858e0da84ae13c806e00f44f302f956e1069f1e1b59f9512bdf827519f0e6eb86d622086960bb875900fd05640f848e00f9d124de9faa19f86ae0da8c9a6659b6900fc48e00f86967ea866e1a6836a32699966c7403f41790d2415903e4de9d3a1b588821d7803e4104497007863662498fa64c98a216485961a58c92021984255e995108fc23e301428f0b286d21fa8da508fcb4608f8b9a1f283ce3d4423f0a3823e32b835610194ee45e8c4908fcf6608f428f08f857216d922608f857217188463a7828b80687c909fcb4a2d7850909ec57628b8571092c3d2466850d043c10e1c0926a721410f09f9c2a09e855e09285c6043427f164824b6a0828a05183e65c09c6270a824a09f827a02285566f586b219f86ae1a59c8e70f9b0e71382661be805a12b8b06466428b1628596722854e5c09bf20a28d4635d858e1e38d8e4c2a17a3119c7605c9bd67209c8e4c89c3e38286410a2dc865d9847a36d9c8109fda8270a824a09e85561579bd6721a24e40ea05209f9bf203094ce519841a7229c821259c4e1b585c271d427f11b8df240b427b09f827a199427f0a2828e156892224e427b09f827a0a3cd8e442427b09f828a09f827a1568cae24e809e5fe828e13c86c90a3dc0625489567038486617427b718827a14984f2721855a702427f09f9c6209e852613c9c8649a9c0909fc27e0a389361af85261b2d106121801d1afd27a71e848625598710a3c27e32b88ca4c08dda71b84f2705427f)) (q (ReplayFast.packedGroup 6 0x2e684e20f9858e0b688ca31186b64fc803212286fa02f80de00787fe05b42ff27582ca0bf8bb200d8026074832300781ca1fb83190bfc9d60b982fe1f7831b3b08ad20818da50bfc4b6124801d0b9cd6a25a42e32cc94790b5c5fe18e42af3c497d90a8c486105428f1dd86162dc427b23290e5098c06642d425b85e82fe28042471a098e508fc6fe49a82d5082c8660d4968e0e941b32f18a35064cede2ff400f3258f9a232800d02bc0ae290415b391917504dceba3428c660ea8e262359bfd039c78e5168a8a1fa8ad102bc06648940ab6088d7a4bc406f46681d1008c60a008404f3e582c9008c07680c806e02b85de01d80224bb825a32385ea134806605988ba1578076019849e128809603293162998c3a03982660c68b1e1ca8a163a9828d008c066059807609680ae3238022013813611a82a21f2404f6089d0604d807611682e62318395008c0660598076096806e02b85de32385ea134802206c815a489820a02a82ae2c7804e4ff8516064830a2b984ea1328b65082c0220d6415b4898b462d88eba3158cda395906a3aa8e1a3878c22056837a23483b63a08e39056c0aa2c782620134023082806e02b85de13485ea32380760968066059824600884ca0b88ada08f84f614180e6016867a036815a0c88eba3368e5609e8a060d78b150c8c0da80742e301d84ca096824601992260b88b1e39a81ce03681f25388f620ea87c90b8c07609682461b0a1c629c81ce42381f33ae83f1008c066082806e02b92860b285de13485ea01d825a07c93fe145802202a8b5a33791fa8708f622ab9eaa1008b725589e7509ecada03687e6423a1363158e563aa423f1bc80ca08f42472d084ea2e18023146851639a8022073420b02b80760e640af07c8076096820a02b80a2608a05d082c076096809614583ee2ff41f301d91dd02bc076019922615c855e16f81dd01bc06601d820a01b85ca01d8066082825a16c827a5fe868a02b8ada0f8816610d84320e5818229982ae26a81f23848bdd082c0a2025811f15c85b6077406f01b83e201d80660b8857216d811e30e80d2077d3e2091411f019857216d922601d825a06083e210d84320ab805a299820a1458b1e0978a1604781de13683ee0a38b65047c11e09142e301d82e20b9c36a30242e301d825a608a05e01983e205984360e582a223187c901bc06e205925101bc43620583e201d825a01981660e582a210b84322dc84ce1f189ba195806e15c42a33159389096ccaa32792ed05bc59a390854501dc16e01d850213e8066182841618c857505bc0760798caa05b84d6360416f019816e090c60a15c41f7154852a128416f01d81e60ff979a05b94ed07cd1ce0dd416f5e683625a8414f0d19eb902bc5765e6857101dc0ae2888caa019860a01d413702881f5037c16e02fccf21bb40af1828066161922602897fa1448cb22e199422c540775fe80a23f740730b88cf637f8dda7d9406707c80de1588612155856e32e80ae01d97fa540853a0f78072057839e50e849a062a01a1058e860da8362710839284c9ffe4c78c0e86484368078cc264f878e4b583da17582420a89d7e6369dd66ad9b6678f814e12e8136019825a30980be3ea42a30a88dde6ac42a33779dd28cf9d79090cdee09081e237e9945090cdfa6bc407301d950232e80ae5fe83d60ee81f2037856215b80765408cba02b97fa0f5853a0f782424bb807214386a62499c41090c53a32e80ae01d95025fe80de15b856207c818a53b84160da9c4282ba13107cc07667e40eb50185e210c8a6683a40df037807603a81f232e80ae540853a4dd8e7283a835e84c41f303a80de15980ae32e807654097fa0f5853a15683de85b940683a8a660d78432245a13227b85e23b3908d03ac0765408cba02b97fa0f58c05037ccba02b80765fe950207c860a03740e700e82a230e40df09080765408cba02b97fa15f80de0f482e60c8843a5d6841616ea07603a80e605796f610384ce17084410b9c07667e82e5037c57e01d950202b83de037424301d950232e80ae5fe83de11d811215f80df30e84d20ab407702b8cba0f7982210a8076037847604480d60338516807a1fe5fa92ae3ae40df01d98220de80de0ce82420f0433b1598a220c8424332e80ae01d923a60882420378bd610a8a3a07985162c584120fe8b16608a1c249b83de182857e20c87ca1f9833a13184434148365104e18a0fe82b64ab43fb10ca075037c07610a8cba02b853a037824242389fe1458b163838eca8508ece18284a901dc42a27591762c08c060f0842a27591762c080762ff428f6088a3a1048bdd01dc9d60d7842a45d84f62c08b0a32e80ae14e83de2888a0a2f7807611d84868488416386839101dd82218283de15f8d5601d908e3868c56133915501dc57e00e80360f78292110a36210ca0760fe8fb21f2828e711807603d8e821ce8eb5110c3de26e8f1211087ca81d83f910ac0ae6088cba0f78c3a27f85162c0842a2ff426b0b2828e) (ReplayFast.packedGroup 6 0x4cc78e3cf412b1e3865d046deba0b2410758182c9040d51a0b240ff39d82c903cc78e2ec40e706d82c9036db160b240c346882c9024c78e35d407b1e391c901bcf1a0b2405319582c9011c78e3c7403b0d182c9009c86a0b2400f0039822009402b1218492489402700381e618e89d6011860a4ab884a2ad8056009803a01e92260aa8d7e07c809230180da1f280c2039806e00a808e0148c6202f887a2dc864e08640531f2807a003860a11b830634285ea8ca80be0148879039cae23198741030c00e35f8bca03040db0038d7e711883a04680c32f680c1024cbfa2e683ce20e87c900ec00e079863a275804618292ae212809210281d200e81f284882b248e8c4a2fe8311030c9d6079800e18e916e48e91b62fe808e01b8c560c5402703281d200981cd02cd07a3f39445014c70e1c191b60d783bd011c046014807b00384ce18282a9014c04627580562ad81e6003863a014860a48982aa01e8d7e05485be16d81ce83fa1ca00e80da3a0834e47e4053003860a00b804627580562ad81e6003863a48982aa35f8d7a3ae805201e815219d9176073407b03082c9014c00e011922635e8d7e3ae8b9a0578ab601da1c21b080b230e9eaa10ca1ca42384c60c19145011c9d60158ab6079800e01d863a0f780522fe804604c926e87086c27fd8d7e35e85660b2840630e807a3ae908e030c292039826a08185361fa87da0c6407b01a8e5e0b2807a33f807e37e913501fe34630487ea399407b0b2807a039826a03d88b2635994e14d860238f407b44d991207b9a39017c3de1028eba0ad4047011800e182404702980522fe89d62ad81e6003807601184265138bc6273805e1208ca201e91fa84d8f062c3830901ecca212080a60f78eba3ba8f0631983ea393830a45d813501ad1fa1dc87c9017c00e01d804615f944e275805618e841616e84aa171805e13385c20a38365017ce8288887c9011c0520d78bfa0f789d60158ab6079800e18e817a46d806a00e80460978266073807a017a1362359b320b4405f18e81e600380760178dfa375984665281d669a407b81281fa538405f18e829201491b600385d235f8bfa0f78ab60798076017807a07598d662998be371879a63782ca812878501ac0520d789d6003817a46d85d235e8d7e0298bfa0f781e601d863a0ac8aea7928e1239682d20578ff63198eba10f87f6114900601a807e175812a03080f237198d675e84c277440c337e80c23759949030c1ee225406b27581e618e829201a807a2288dfa41e80f6606407b60094da2579a1101ac1e6003807618e89e201a81d607698ce63598a6625807a31e88f6203911501ac05e37e81ee60f405f60a9aaa2579ab1014c00e45b837a5fd9159003c06a014800e489857e18e81e62ad805627585fe01783420d193120a8819d017c9d601a8052003922615f884a0dd8fba663944e28f923e27385228a187ce5d885c21f2805e105400f014806a18e8a2228385fe0798ab627580c20aa813a191800e45a895e03f83720dd91b62fe8102364801d040c08e074806e00d80d2032a04a15040ff2f6887d030c9d601585fe0d28346230819d014c0521a389d6079819a061806a28a879218e81d203280c20ec8621030c05201a89d618e819a07981d214f8a2a0618ab603f8a2609b887a0f18486030919a3a984160418c0503fc5fe275879206e819e07480fe0f1853e1218f4e10540ff27581d20f18486030919a2fe8a5a4c48781030d5ee4c48b35014c19a01a8a2a18e8346030805212181e62ad89d6074845611f80fe111810221a8f128389206424410319c89d609b810103fc0ca01a8b5203fa04a56e87ba17a410317f81d2111810201b426f2e687c9040d5ee2cd97821708d6a05b977103fcb5242440530308346066806a28a8a120aa9352424a0821ed81e63c4806a014834618e8ab627581d203480ca03385ea36ca04a0c18ef601ba15a2e68e81030c3462848a2a289806a18e801e03082aa541935204090928208f123c581e625788ae17f910a0da80be4ca90e23b590f5030c19a01a8a2a2848a260308d7203f84e24038c2e09b8ab636c841509bc3463c482ae4cd8b4e0af82e21a8829503fca2a289806a0ca82f20b5888625781e5030cd72289806a18e81e617fa10501ac0c6079806a03f858e165847618e85f22ad8056275819e3e58fba7fa80c1067c01e0b281ca1fb8ad231d860e3b040ff01a84761a3806a0d18376029925e40383460dd8c3632e944e846826e03f406b01a82da28a92c60a782fe2ad815e7a5819e0d192aa206419f27582da28a80560bf8b9a0578ab6079806a18e82ca0b18e9206783210bfc06a0b68a2a1f2829e43589d60b68a2a0158ab607985f218e82ca0bf831a0728f8a03b94ba50fa04259d42ff3e18f7e41f8bae1838f550b6c06a037c58200f94e9031c03e80682f901ac63a0f9859616381e62ad82da0bf84e2137a2420d187ca806806a00c8bd2547848e0314033165a2421f2a01a01a8f96))) (q (q (ReplayFast.packedGroup 6 0x658bfa57b813e0528362275801e0ca80ca0a380b203d82ee062831e6638452089a00e17840cb03682e60728ad2369803208080f60628ec101fc09e0f78c060db8b3e2f5803a0cf8a6601f80da097878101fcc0642b8b4253ba01a302809e275861215b811e01f80ca2a08dae1f2407f04783de01f813a06f999d01fc14e397807e3e28e3261d414f6318dee006413b03d826904bc6120f080fd048cf7a3e180b20b794bd000c00205340eb00080e9047c002187411b00083a1045c002447411300089a9043c0023f7410700089bd040c00227940fb00081ad03cc0028cd40df0008c3d036c00236340d70009c41034c00204640cf0008fe102dc0026d140af0008fb502ac0022bc409700096a1024c002040408f00086cd022c00283a4087000a001020c00285b407b0008e7101cc002858406b0009c71018c002103405b0008d81014c0023db40430008f5d00cc00238d40230009671005c00259b40132ab8a863d6400f0008c52388a335001c00202885125fe8cb287f40032758006000806a003863a004806609889fe2ab8022005808207b81c5008c9fe00480060038002019a092029863a07480422e19175004c00e000800600480320148022025859602b8d7e094405300c800200483e600380aa001863a29095828248d7e02389fe07480d6033815a0108b4620c87c9010c00e2ff40330048006000806a00380320088a42154811e1284033001800e42a859607740130008242001d822000c00201c8002014801211d800e00190e600c800e01480020048476001827a32a90e627480f1001c00e001863a000801211d806a0b0865a01492c60448116048848a01680420688dca20883564a89e9632a80b609fa21a1ce405b0038006000801201a805245f88da044848a16388ca32a958209f81b20a58b5a407818607380da4804053000801211d806a003807a1df951e1608596609401300080c60008006003806a280845e01488ca164801218e877e16895f9014c012001800e01a8a0211788e200080520378a2e0d580423728821004c00e001806a6638a01001c00218e806a0038aae0018476005805a164859649a823a075801222a405b000863a00184762ab806a003807a6638215004c0120434007000863a2ab806a003800607a803e7204007000863a2ab800e00180624394007000863a003805a001846212288e233e8aae01a8592165808a7489d966b19b227d69102021957a311882d022c00218e800e0168006118848a2388cfe2ab8062000858e164800e2908c46022852e6a39d0e72a9d36519882e1b5888215a408b3058255016c63a2ab80520168002165806a0039f3e4699b21016c63a2ab8052003805a01e91a61df407b0008073003806300f8c09016c002014858a16385920039d425f39ada7de9dae14c852e5199f9a69490563518c4605e81728289f9e7b786b21b6953d014c00e439974228b9d4278784fe7cf400301a800e18e85fe00080522ab82a63779e91014c00e0008052016998e1c2405b18e800e01a80024bb805a171865a0cb8a9e03e405b003806a000863a17f8059014c00e01a800218e85fe014805b0bc8df60654053000800e18e85fe01a8082826888e4bb8d9a1e4832e01c816205185c606685c2196820a0738062016805209980fa2a7870a7a48bba52b847e35a83ca51a4063003806a04e8081000c07218e85fe01a800e28b808201880d60a5800e18e85fe01a807228b808201880d20328002311926a2ab82a643e9e9a7399e7e6ab9d761ac80865199fca4de406301c800e18e85fe01a8a2e020808a0008146236805a2b9807a0748172018407b01c8a2e01a800e09f8ae6000809200e817209c836a1994003003806a4788072003863a17f806a28b80820228a1e236930a4c0800204b9fb501cc63a17f806a003810608f807a15c893e4c08dca091807101ec63a003807a041c00e489998e290407b08f8aae2a792c601a88ca3518caa0968812274a09202389ca01e810604ec0d60a54107212863a17f806a003805a09980fa04e8db233d406b18e8106064848e01a800e120818e4d4870a2a7819e108888e406871a03e8dea006419f18e8106064848e01a800e120870a2a78576063829e007419301a8106003982212380ad01ac106064848e01a41934b18c96041800e06491fa27f410707c89fe003a0321248bfe2d0863a54b89d617c81060a885a6805819e18242a318e8aae00384027c180f641f41f3041800e18e89fe275952e01a88a61fb87de07c93c60c6406b003982202b8c9627fa03247e8cd6008958201a429f003829e171865a03e429f00389f203e4107003a03204187c90a5d0ae142426b1e38269067c78e067403300c82c90a3c2ae0b2420b08282c9053c14e0b2426f20f82c9097c78e21341fb19c82c907cc78e31d41e724382c9076c78e1c7404b1e38049073d1d20b241b719482c9066c78e4c441871e3862505ec78e4b741530e082c904ed7620b241373b182c9) (ReplayFast.packedGroup 6 0x1f289d63df907e30182ba0f080023a58ad62f880220cc833601480d1008c0162708a8e0df8bf6366a1e5000c0162ff8c060f0820201d82ba2b68b12000827601790f21de8b91007c00e00787ca2758bae3998f563e88de600c806e0f080223008f0a01c8ada000841a18486921bc406f005862a00080532d480c100cc0162758de63d58e660078bae00387ca2cf8b860008f0a18a8021003c01e275800e2e190ae00a8bae3998f563798f0a081802100ac01e00c801600990ae2e189d63df907e3a582ba0708dba04940273df8ec1003c01600a800e06988161f289d641f804e30182ba0f0838a40a887200990a2014a20a18a8b2e3e08b7a017402b1f289d62d48bca41f8c062ff83c22a1804e00a80533b08f7e3d5404f00780472eb80333df8ad100ac01627082ba82a4023005804609382762bf400f0038c06008802a1f280da21c860a15c816604385b202188461e2849d00ac0da0f7926a1598cae10180e9008cc060f08bfe04789d6008800e00787ca00a857e160860a11d80ca01b402b00583e6170858e853841648984d632883f611a8c4d008c0261f2400f1f280261f28c06014836a0d883c22ff811e00a800e00c85023269ff6396885a38480f1003c01e0588c060f0808200a8bfe04789d641f87ca014836a0d8a1fe008804e139841e0038415013e1fe2ff8032023804d020c0162aa8dee35980ce36e8bba3b040533d280d5013cbfe0478032112800e4538dd665481e26be400f0be856223a870e003812900cc4160be860900acc060da83621f28082248804e23a887204a40230058b563a5862a3d1401f0ec820e302811e19a40070018f3627580b1001c01600c8f360ec83c200780222e68f6a80c8ad2001818a1078ec25128f8205b86b9001c01600c83c20ec8f6a2b482ba0088b9a00a836a0018b12027903100ac01600780320f0805203680ae05aa14e00a9a6611d9dea2f4405300782ea00c83c23da80220ec831a0148ad20ae8fa680c8b9a01d94e602890322ea807e792835e00a863e10540a3005809f2f888e60558286017401f3cd801e1f2407f2ea835e025401f00c83c201f809e03d8b7e0ae83b23cd8f6a01b801e3c0813253c8336409902a43690120bd805d01bc01603680ae17f816a63680c6607401f2e68bfe01d806e0ba805e3fe801d01bc21e2e68bfe01d803a3e98e92054805e01b801e1cb8eea1818c9a3c181e5007c01603d87aa08a8e960079e49027c01601f82ba00c83c22aa83b23cd90ae3da87ca2ff818a3b089c2367861a06a82020df91620e380760cc9036022838a116844e06d816d022c29a4df803646f407f00c83b23da8ad1014ce8e342828100ccf360a240233cd87c9005c0160148031005cf7a3e28052008815e005407b0f0812e03f80da17e8c0a17b822e18b87820249c21014cf8601440470f080460db80da0b9803901cc3c208883720de83420cf8109014c0723da805101cc15e040406b48981f615c40630368d6a1ff8019010c0363df8f862758062017807201e801a01f87ca3a08042379800a3a88bea3bf806a32a9e4a3eb8f323c2407f2758f863da80361cba0328c4815e01d9e4a2ac80b21d58f0d01ecf863da8f7e35980aa057805101ccf8601780622758f6a3ca8f221fa80721f2800a3a0407327580361cba0328c4815e01d9e4a2ac80b21ec8f0d017c05e3ec40633e18f7e0368d6a00687fe41c805f05786ed00dc03612380de00d8c9a007807a397a0b23b2a18a05da0ae47e84820f5811615d8b3a05189d63a08d1a3488b66365892602d403700780361aa8e5d00dc036275801e1f2805e0458e82002809e182405f0078cb682ba2223a0403700d801e6508e5d00dc01e275802e3978e8227b8ada2e18b122ce8e163838e12001814204680363468c020928bc1013cca601c8ada02240470f08685007c02e3b38ed63b6a032806815e0f0801e0da80620d780460138116105857e11f8fda0298d52017863e0898daa047405f0c39af61d38db1013ceda806801e0d780463b382b6806801e0da815e3b585821658c5e02f86c65478609007c01e01380c6182404f007a032013809e01d8386017805b3298059017e032007804e02780760dd833e05f815e17ca31202f89d60488ed601794ae01f8581027c48a106405f314804e0dd833e05f815e00785f28c480be27581223b58eda027805e160409f152807f16584b616387ea04c8219007c15e02fa01a0f0a3123b58eda007804e045847e106806652b8386020810610585c617082920d987ea1f68131007e01a0d8801e011c096020a281007e01a0d8815e02f89d602c83c280c841602e801e15d857a05180367fd88be6bd8c3636c818a03d807e08781da01181fe5f6407f15d80fa541403701d80a2046401f32d929201988bd004c07e0f080120d8809e0b389d6036811a17f803604f814605295ee06583265f68bfa0078232121818a11f8456105a04a1768ef23d287c9007c3c217f80da004809e0468146)) (q (ReplayFast.packedGroup 5 0x5880521dd800a093808200491961f2801e01080e60cd8211014c24e020883659a8fb100dd1960048112059824e020811600d805a0d8976a79185762f788726c1404b00490ae2ff80768c3803e059824e02089d6465800a014815e039802e0078042012809e0cd891a084829a0588086489405300490ae2ff807601487c900fd0ae004806600f80530ea808900fc07a00f824e02089d60249e421f280521ce8872796409300480a101ec0121cb807a02480a31f2802a039409342ba30e0938082275801200287ca00b801e02980e501ed0ae0048066120808900ac02a02d403f182801346590ae09380123018046036804e006806e00f96d2015805e68a9a4e11c80921604013036804e006806e0189c325e080a20da805e00490de0248575000c07a00040172948015001c0061cf40b70eb800102bc2de00040ab2a98015029c4be00040a38538015027ca9a005409b000928e00540974168001023c0064cf4083180800101bc7de000406317e8001017c88a00040572278001014c892000404f35b8015011c16a0054043001967500ec00659e4033001968500bc00650f402b1f68001009c74a00040233de8001007c00652e400f00194bd002cf8a00040073e18003005800a000800680ca01a0578b9a2ef8d660078f0e0038a5e01d87ea01f8019007c006000815e2efa01a0f089d6357a0320078f3a06280f68c48ab20ae90ce297401f005800205780062758d5e8c48ab2002a01a0f0862a2ef400b003800a8068001003c002001815e29780622ef400b001800e007800a2ef804200880060028bbe00e8c9a0108f0606d402359a8001007c9d6000815e005803a00080062978bbe35790223e78b9a0f080422da8d662aa8f0e025801a7c58f2201d9f222ea836a09b400f005802e00e8002001801e275800e2978bbe35790223e78b9a0108b6a3598f0e025801a7c68f223719f227c78ef23948e99007c0023a480060038bbe2e680423bc400f0578003000800e04d87c9003c0024658022275800e0078f7e0268f82502907e009928a0f04027005801e00380023df907e502809a30294ee17b8e96239896d008c0028aa87c9007c01e0018a628aa8001007c0020038a4a0018a6204d8e661ba8c11003c00e2e1a30e011400f0058002465801e2eb8f0a0b3805609d81620038e65007d1963df801e00980f60088e95009c9d636940230058c1e09d82ce2b4401f0838ad1003cd662a840030138016007802a009800e) (ReplayFast.packedGroup 3 0x5fd921e059808601a40170f08c0a01c82360888849004c66a007802e4658012005802200e401700b82ba093802a03b8082008864a00d8fe62c9801602d8b220098301004c00a00a80ee0938082004919605780e6810804100ac012182802900bc9d600280b2057802d00dc24e0208012465900a405a03e3fc809619280e600e401f008800a007815e003402b004803e0608166037824e02090ae2ffa30e01d804a00a976e00d90c20148b66112a1e1014ce923a887c900dc24e42b80e248980860a6402b00f80120598036041802a087403742b803e301804a015805e00da30e))))) (q (ReplayFast.packedGroup 2 0x1187c23fb80a9001c9d60048016020800a00b80f600387ca02381ba039801e025a04240a8042404a2aa00187c1003c012005802e008815e003803202680bd003e03201d80228c4815e003a01a2e6802e00580827fd8b0e01f836a02f80ae09b401718483c20dc801617980de1a48a66) (ReplayFast.packedGroup 1 0x2e00180da013801a01b8062004805e01581fa0078002)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z250:=zu 5 0 [4,7,21] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z815:=zu 15 1 [13,11,31] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z818:=zu 15 1 [13,7,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1062:=zu 20 0 [28,4,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1116:=zl 21 0 [20,23,17,29,5] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1273:=zu 24 0 [28,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2640:=zu 51 0 [49,55,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3174:=zu 61 0 [63,45,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3333:=m.conC 8 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  intro h16 h56 h64 h78 h84 h87 h90 h94 h112 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u112 (R u109 (R u78 (zu 45 1 [44,47,13] (by decide)) 78) 109) 112)
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u120 := (R u56 (m.sepC 55 (by decide)) 56)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s28224 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 9 3 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z908,(zp true [11,26,31] [] 0 0 (by decide)),Z908,Z908⟩,⟨(R Z1540 u14 14),(zp false [3,5,23] [] 0 0 (by decide)),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u112 (R (R Z2483 u110 110) u111 111) 112),(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),(R u112 (R (R Z2483 u110 110) u111 111) 112),(R u112 (R (R Z2483 u110 110) u111 111) 112)⟩⟩,⟨⟨(R Z164 u20 20),(zb 31 0 (by decide)),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1101,(R (zp true [21,31,61] [] 0 0 (by decide)) u126 126),Z1101,Z1101⟩,⟨Z1772,(zp false [3,27,57] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨(R Z2652 u20 20),(zp false [17,24,39] [] 0 0 (by decide)),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R Z377 u16 16),(zb 61 4 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u56 Z1221 56),(R (zp true [28,59,61] [] 0 0 (by decide)) u126 126),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1967,(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),Z1967,Z1967⟩,⟨(R u64 (R u56 Z2860 56) 64),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R Z590 u16 16),(R (zp true [31,61] [32] 0 1 (by decide)) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1392,(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),Z1392,Z1392⟩,⟨Z2196,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z2196,Z2196⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 17 2 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u84 Z972 84),(zp true [11,59,62] [] 0 0 (by decide)),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1594 u23 23),(zp false [3,6,53] [] 0 0 (by decide)),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 37 1 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1119,(R (R (zp true [25,28,61] [] 0 0 (by decide)) u90 90) u126 126),Z1119,Z1119⟩,⟨Z1837,(zp false [3,39,57] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,33,39] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z401,(zp true [11,59] [16] 0 0 (by decide)),Z401,Z401⟩,⟨Z1276,(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),Z1276,Z1276⟩,⟨(R Z1995 u110 110),(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2968,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),Z2968,Z2968⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [59,61] [32] 0 1 (by decide)) u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1420,(zp false [20,24] [40] 1 0 (by decide)),Z1420,Z1420⟩,⟨bk107.1.2.2.2.1.2,(zp false [9,20,24] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3248,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3248,Z3248⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 21 1 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u84 Z1030 84),(zp true [14,28,31] [] 0 0 (by decide)),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1626,(zp false [3,17,27] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R u78 Z281 78),(zb 42 3 (by decide)),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R Z1146 u94 94),(R (R (zp true [25,59,61] [] 0 0 (by decide)) u90 90) u126 126),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1870,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),Z1870,Z1870⟩,⟨(R (R Z2781 u120 120) u126 126),(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z474,(zp true [21,37] [16] 1 0 (by decide)),Z474,Z474⟩,⟨Z1313,(zp true [41,59,62] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨(R Z2048 u111 111),(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨bk43.2.2.1.2.2.1,(zp false [23,33,51] [] 0 0 (by decide)),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨(R Z747 u16 16),(R (zp true [7,25,28] [] 0 0 (by decide)) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u84 Z1457 84),(zp false [23,53] [40] 1 0 (by decide)),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨bk43.2.2.1.1.1,(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R u64 Z3277 64),(zp false [30,33,53] [] 0 0 (by decide)),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 26 2 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R Z1065 u23 23),(R (zp true [21,25,26] [] 0 0 (by decide)) u90 90),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R (R Z1675 u94 94) u128 128),(zp false [3,23,27] [] 0 0 (by decide)),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨Z2575,(zp false [17,20,30] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨(R u87 Z343 87),(m.conC 3 (by decide)),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1189 87),(zp true [26,59,62] [] 0 0 (by decide)),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨bk45.1.1.2.2.1,(zp false [5,17,39] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u56 Z2844 56),(zp false [20,23,27] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [28,35] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1330,(zp false [5,27] [40] 1 0 (by decide)),Z1330,Z1330⟩,⟨(R u112 Z2086 112),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),(R u112 Z2086 112),(R u112 Z2086 112)⟩,⟨(R u64 Z3070 64),(R (zp false [24,29,33] [] 0 0 (by decide)) u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u112 (R u78 Z818 78) 112),(zp true [7,37,38] [] 0 0 (by decide)),(R u112 (R u78 Z818 78) 112),(R u112 (R u78 Z818 78) 112)⟩,⟨Z1510,(zp false [30,51] [40] 1 0 (by decide)),Z1510,Z1510⟩,⟨(R u45 Z2312 45),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 11 2 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R Z934 u90 90),(zp true [11,28,59] [] 0 0 (by decide)),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z1545 u14 14),(zp false [3,5,33] [] 0 0 (by decide)),(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨bk49.1.1.1.2.1,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨(R u84 Z177 84),(m.conC 11 (by decide)),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1105,(R (zp true [21,59,61] [] 0 0 (by decide)) u126 126),Z1105,Z1105⟩,⟨Z1781,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z1781,Z1781⟩,⟨Z2668,(zp false [17,27,53] [] 0 0 (by decide)),Z2668,Z2668⟩⟩,⟨⟨Z384,(zp true [7,28] [32] 0 1 (by decide)),Z384,Z384⟩,⟨(R u87 (R u84 Z1233 84) 87),(zp true [31,35,59] [] 0 0 (by decide)),(R u87 (R u84 Z1233 84) 87),(R u87 (R u84 Z1233 84) 87)⟩,⟨Z1973,(zp false [5,23,51] [] 0 0 (by decide)),Z1973,Z1973⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z602,(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),Z602,Z602⟩,⟨Z1399,(zp false [17,24] [40] 1 0 (by decide)),Z1399,Z1399⟩,⟨(R Z2203 u110 110),(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨bk109.2.2.2.2.1,(zp false [27,39,51] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 18 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u84 Z1017 84),(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u87 Z1603 87),(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk113.1.2.1.1.1,(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 38 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1125,(R (zp true [25,31,41] [] 0 0 (by decide)) u90 90),Z1125,Z1125⟩,⟨Z1849,(zp false [3,53,54] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk113.2.2.1.2.2.1,(zp false [17,39,54] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z406,(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),Z406,Z406⟩,⟨Z1293,(R (zp true [31,61,62] [] 0 0 (by decide)) u126 126),Z1293,Z1293⟩,⟨Z2018,(zp false [5,33,39] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨Z2986,(zp false [23,27,53] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1429,(zp false [20,33] [40] 1 0 (by decide)),Z1429,Z1429⟩,⟨bk107.1.2.2.1.2.2,(zp false [9,20,57] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R (R Z3258 u111 111) u128 128),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 23 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u84 Z1034 84),(zp true [14,28,62] [] 0 0 (by decide)),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u64 Z1632 64),(zp false [3,17,53] [] 0 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z289,(m.conC 4 (by decide)),Z289,Z289⟩,⟨(R u87 Z1177 87),(zp true [26,28,59] [] 0 0 (by decide)),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1877,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z1877,Z1877⟩,⟨(R Z2785 u126 126),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z483,(R (zp true [25,26] [16] 1 0 (by decide)) u90 90),Z483,Z483⟩,⟨Z1317,(zp false [3,23] [40] 1 0 (by decide)),Z1317,Z1317⟩,⟨Z2053,(zp false [6,17,53] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨bk107.2.2.2.1.2.1,(zp false [23,39,53] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z753,(zp true [7,26,31] [] 0 0 (by decide)),Z753,Z753⟩,⟨Z1467,(zp false [24,53] [40] 1 0 (by decide)),Z1467,Z1467⟩,⟨bk107.2.1.2.1.1,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3318,(zp false [30,51,53] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 27 3 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u87 Z1071 87),(R (zp true [21,25,59] [] 0 0 (by decide)) u90 90),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp false [3,23,39] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk49.2.1.1.1.1,(zp false [17,20,54] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z353,(zb 57 2 (by decide)),Z353,Z353⟩,⟨(R u87 Z1193 87),(zp true [28,31,38] [] 0 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨bk109.1.1.2.1.2,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u64 (R u56 Z2848 56) 64),(zp false [20,23,51] [] 0 0 (by decide)),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1362,(zp false [5,53] [40] 1 0 (by decide)),Z1362,Z1362⟩,⟨(R Z2098 u120 120),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z3092,(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),Z3092,Z3092⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,61,62] [] 0 0 (by decide)) u126 126),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R Z1516 u94 94),(zp false [33,53] [40] 1 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk109.1.2.1.2.1,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 14 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R (R Z959 u20 20) u23 23),(R (zp true [11,31,61] [] 0 0 (by decide)) u126 126),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1576,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z1576,Z1576⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨(R u84 Z187 84),(zb 33 3 (by decide)),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1109,(R (zp true [25,26,31] [] 0 0 (by decide)) u90 90),Z1109,Z1109⟩,⟨Z1807,(zp false [3,30,33] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨(R Z2675 u120 120),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z392,(zp true [7,59] [32] 0 0 (by decide)),Z392,Z392⟩,⟨(R u84 Z1244 84),(zp true [31,37,59] [] 0 0 (by decide)),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z1981,(R (zp false [5,27,29] [] 0 0 (by decide)) u94 94),Z1981,Z1981⟩,⟨bk113.2.2.2.2.2.2,(zp false [20,33,53] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z612,(zp true [37,62] [32] 0 1 (by decide)),Z612,Z612⟩,⟨Z1410,(zp false [17,39] [40] 1 0 (by decide)),Z1410,Z1410⟩,⟨bk43.1.2.2.2.1.2,(zp false [9,17,27] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u64 Z3171 64),(zp false [27,53,57] [] 0 0 (by decide)),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 18 4 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u84 Z1021 84),(R (zp true [14,25,35] [] 0 0 (by decide)) u90 90),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1611,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z1611,Z1611⟩,⟨bk113.1.2.1.1.2.1,(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z247,(zb 38 5 (by decide)),Z247,Z247⟩,⟨Z1133,(R (zp true [25,35,41] [] 0 0 (by decide)) u90 90),Z1133,Z1133⟩,⟨Z1856,(zp false [5,6,23] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨Z2734,(zp false [17,53,57] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [14,31] [16] 1 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R Z1304 u90 90),(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2026,(zp false [5,39,57] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨(R Z2996 u90 90),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u78 Z699 78),(zp true [7,14,26] [] 0 0 (by decide)),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1437 u20 20),(zp false [20,54] [40] 1 0 (by decide)),(R Z1437 u20 20),(R Z1437 u20 20)⟩,⟨bk107.2.1.1.2.1.2,(zp false [9,23,51] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R Z3263 u111 111),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 24 2 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u84 Z1038 84),(zp true [14,31,59] [] 0 0 (by decide)),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u64 Z1640 64),(zp false [3,18,53] [] 0 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk113.1.2.1.2.2.1,(zp false [17,18,20] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z296,(zb 48 4 (by decide)),Z296,Z296⟩,⟨(R u87 Z1181 87),(zp true [26,31,59] [] 0 0 (by decide)),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1882,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z1882,Z1882⟩,⟨(R u87 Z2828 87),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u78 Z492 78),(R (zp true [25,59] [16] 1 0 (by decide)) u90 90),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1321,(zp false [3,39] [46] 0 0 (by decide)),Z1321,Z1321⟩,⟨(R u56 Z2061 56),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨bk107.2.2.2.2.2.1,(zp false [23,51,54] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R Z775 u111 111),(zp true [7,31,35] [] 0 0 (by decide)),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1487,(zp false [27,30] [40] 1 0 (by decide)),Z1487,Z1487⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3322,(zp false [33,51,53] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 28 4 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u87 Z1083 87),(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1731,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z1731,Z1731⟩,⟨bk113.2.1.2.1.1,(zp false [17,23,33] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z359,(zb 59 0 (by decide)),Z359,Z359⟩,⟨(R u87 Z1197 87),(zp true [28,31,62] [] 0 0 (by decide)),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1943,(zp false [5,20,24] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨(R u56 Z2852 56),(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [31,35] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1382,(zp false [9,17] [40] 1 0 (by decide)),Z1382,Z1382⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [6,33,54] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R Z3099 u128 128),(zp false [24,53,54] [] 0 0 (by decide)),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,21,31] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1523,(zp false [51,53] [40] 1 0 (by decide)),Z1523,Z1523⟩,⟨bk45.2.1.2.2.1,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 14 4 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u87 (R u84 Z968 84) 87),(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1584,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z1584,Z1584⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 35 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1113,(R (zp true [25,28,31] [] 0 0 (by decide)) u90 90),Z1113,Z1113⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,33,53] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z397,(zp true [7,62] [16] 1 0 (by decide)),Z397,Z397⟩,⟨Z1261,(zp true [31,38,59] [] 0 0 (by decide)),Z1261,Z1261⟩,⟨(R Z1990 u110 110),(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2958,(zp false [20,53,54] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨Z618,(zp true [38,62] [16] 1 0 (by decide)),Z618,Z618⟩,⟨Z1414,(zp false [18,33] [40] 1 0 (by decide)),Z1414,Z1414⟩,⟨bk43.1.2.1.2.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3183,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3183,Z3183⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 20 2 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R u84 Z1026 84),(zp true [14,26,31] [] 0 0 (by decide)),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u87 Z1616 87),(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨bk49.1.2.1.2.2.2,(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R Z269 u14 14),(zb 41 4 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1142 u94 94),(R (R (zp true [25,38,61] [] 0 0 (by decide)) u90 90) u126 126),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1864,(zp false [5,6,53] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨Z2754,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z2754,Z2754⟩⟩,⟨⟨Z455,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),Z455,Z455⟩,⟨Z1309,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),Z1309,Z1309⟩,⟨(R Z2043 u111 111),(zp false [5,53,57] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),(R (zp true [7,21,25] [] 0 0 (by decide)) u90 90),(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨(R u84 Z1447 84),(zp false [23,30] [40] 1 0 (by decide)),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨bk43.2.1.2.2.1.1,(zp false [9,24,30] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u64 (R u56 Z3269 56) 64),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩⟩,⟨⟨⟨Z87,(zb 25 2 (by decide)),Z87,Z87⟩,⟨Z1042,(zp true [14,41,59] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1657,(zp false [3,20,39] [] 0 0 (by decide)),Z1657,Z1657⟩,⟨bk113.2.1.1.1.1,(zp false [17,20,23] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R u87 Z332 87),(zb 51 4 (by decide)),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1185 87),(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1887,(zp false [5,17,27] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R Z2834 u120 120),(zp false [18,33,53] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R Z509 u90 90),(zp true [26,31] [16] 1 0 (by decide)),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1325,(zp false [5,18] [40] 1 0 (by decide)),Z1325,Z1325⟩,⟨Z2076,(zp false [6,23,51] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨(R u64 Z3057 64),(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u112 (R u78 Z807 78) 112),(zp true [7,31,62] [] 0 0 (by decide)),(R u112 (R u78 Z807 78) 112),(R u112 (R u78 Z807 78) 112)⟩,⟨Z1505,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),Z1505,Z1505⟩,⟨bk45.1.2.2.2.1,(zp false [9,51,53] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3328,(zp false [39,51,57] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z154,(zb 30 0 (by decide)),Z154,Z154⟩,⟨Z1097,(zp true [21,31,37] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1755,(zp false [3,27,39] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨Z2626,(zp false [17,23,57] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z366,(m.conC 0 (by decide)),Z366,Z366⟩,⟨Z1201,(R (zp true [28,38,61] [] 0 0 (by decide)) u126 126),Z1201,Z1201⟩,⟨Z1962,(zp false [5,20,39] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨(R u56 Z2856 56),(zp false [20,27,53] [] 0 0 (by decide)),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z586 u16 16),(zp true [31,38] [32] 0 1 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1388,(zp false [9,53] [40] 1 0 (by decide)),Z1388,Z1388⟩,⟨Z2176,(zp false [6,51,53] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨(R Z3103 u128 128),(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z904 u20 20),(R (zp true [11,25,41] [] 0 0 (by decide)) u90 90),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1530,(zp false [53,57] [40] 1 0 (by decide)),Z1530,Z1530⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 7 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 9 4 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u84 Z921 84),(zp true [11,26,59] [] 0 0 (by decide)),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1541,(zp false [3,5,27] [] 0 0 (by decide)),Z1541,Z1541⟩,⟨(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128)⟩⟩,⟨⟨(R Z165 u20 20),(zb 31 1 (by decide)),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1102,(zp true [21,31,62] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1778,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),Z1778,Z1778⟩,⟨Z2662,(zp false [17,24,57] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨(R Z378 u16 16),(m.conC 6 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1222 u20 20) u23 23),(zp true [28,59,62] [] 0 0 (by decide)),(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨Z1969,(zp false [5,23,30] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨Z2893,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z2893,Z2893⟩⟩,⟨⟨(R Z591 u16 16),(zp true [31,62] [16] 1 0 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1393,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),Z1393,Z1393⟩,⟨Z2197,(R (zp false [9,15,27] [] 0 0 (by decide)) u16 16),Z2197,Z2197⟩,⟨bk45.2.2.1.2.2.1,(zp false [27,30,39] [] 0 0 (by decide)),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 17 3 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u87 Z979 87),(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1599,(zp false [3,6,54] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk113.1.1.2.2.1,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 37 3 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1121,(R (zp true [25,31,35] [] 0 0 (by decide)) u90 90),Z1121,Z1121⟩,⟨Z1840,(zp false [3,51,53] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨bk113.2.2.1.1.1,(zp false [17,33,53] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z402,(zp true [11,59] [32] 0 0 (by decide)),Z402,Z402⟩,⟨Z1278,(zp true [31,41,62] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨Z1996,(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),Z1996,Z1996⟩,⟨Z2971,(zp false [23,27,30] [] 0 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [59,62] [16] 1 0 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1423,(zp false [20,27] [40] 1 0 (by decide)),Z1423,Z1423⟩,⟨bk107.2.1.1.1.1,(zp false [9,20,27] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3250,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3250,Z3250⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 21 2 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u84 Z1031 84),(zp true [14,28,41] [] 0 0 (by decide)),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1627,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z1627,Z1627⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z282 78),(zb 42 4 (by decide)),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R Z1147 u94 94),(R (zp true [25,59,62] [] 0 0 (by decide)) u90 90),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1874,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z1874,Z1874⟩,⟨(R (R Z2782 u120 120) u126 126),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z475,(zp true [21,37] [32] 0 1 (by decide)),Z475,Z475⟩,⟨Z1314,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),Z1314,Z1314⟩,⟨Z2049,(zp false [6,17,20] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨bk107.2.2.2.2.1.1,(zp false [23,33,53] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R Z748 u16 16),(R (zp true [7,25,31] [] 0 0 (by decide)) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u84 Z1459 84),(zp false [23,54] [40] 1 0 (by decide)),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(zp false [9,27,39] [] 0 0 (by decide)),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩,⟨(R u64 (R u56 Z3279 56) 64),(zp false [30,39,51] [] 0 0 (by decide)),(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 26 4 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1067,(R (zp true [21,25,31] [] 0 0 (by decide)) u90 90),Z1067,Z1067⟩,⟨(R Z1676 u128 128),(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨bk49.2.1.2.1.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R u87 Z345 87),(m.conC 9 (by decide)),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1190 87),(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨bk45.1.1.2.2.2.2,(zp false [5,17,51] [] 0 0 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨(R u64 (R u56 Z2845 56) 64),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [28,38] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1333,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),Z1333,Z1333⟩,⟨Z2088,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),Z2088,Z2088⟩,⟨Z3076,(R (zp false [24,29,39] [] 0 0 (by decide)) u94 94),Z3076,Z3076⟩⟩,⟨⟨(R u112 (R u78 Z819 78) 112),(zp true [7,41,59] [] 0 0 (by decide)),(R u112 (R u78 Z819 78) 112),(R u112 (R u78 Z819 78) 112)⟩,⟨(R Z1513 u94 94),(zp false [30,53] [40] 1 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 11 3 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨Z936,(R (zp true [11,28,61] [] 0 0 (by decide)) u126 126),Z936,Z936⟩,⟨Z1572,(zp false [3,5,39] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨(R u84 Z183 84),(zb 33 0 (by decide)),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1106,(zp true [21,59,62] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1782,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z1782,Z1782⟩,⟨(R u84 Z2669 84),(zp false [17,27,57] [] 0 0 (by decide)),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z389,(zp true [7,31] [16] 1 0 (by decide)),Z389,Z389⟩,⟨(R u87 Z1235 87),(R (zp true [31,35,61] [] 0 0 (by decide)) u126 126),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z1975,(zp false [5,23,53] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨bk113.2.2.2.1.2.1,(zp false [20,30,51] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z603,(zp true [35,62] [16] 1 0 (by decide)),Z603,Z603⟩,⟨Z1407,(R (zp false [17,29] [40] 0 0 (by decide)) u94 94),Z1407,Z1407⟩,⟨(R Z2204 u110 110),(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨bk109.2.2.1.2.2.1,(zp false [27,39,53] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 18 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u84 Z1018 84),(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u87 Z1607 87),(zp false [3,9,39] [] 0 0 (by decide)),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 38 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1127,(R (zp true [25,31,59] [] 0 0 (by decide)) u90 90),Z1127,Z1127⟩,⟨Z1850,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),Z1850,Z1850⟩,⟨bk113.2.1.2.2.2.2,(zp false [17,39,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(zp true [11,62] [16] 1 0 (by decide)),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨Z1299,(zp true [35,37,38] [] 0 0 (by decide)),Z1299,Z1299⟩,⟨Z2020,(zp false [5,39,51] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨(R Z2993 u126 126),(zp false [23,27,57] [] 0 0 (by decide)),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [7,11,31] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1432,(zp false [20,39] [40] 1 0 (by decide)),Z1432,Z1432⟩,⟨bk107.1.2.2.1.1,(zp false [9,23,24] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R (R Z3260 u111 111) u128 128),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 23 2 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u84 Z1035 84),(zp true [14,31,35] [] 0 0 (by decide)),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u64 Z1634 64),(zp false [3,18,23] [] 0 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.1.2.2.1.1,(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R u78 Z290 78),(m.conC 10 (by decide)),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u87 Z1178 87),(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1878,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z1878,Z1878⟩,⟨(R (R Z2786 u120 120) u126 126),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R Z484 u14 14),(R (zp true [25,28] [16] 1 0 (by decide)) u90 90),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1318,(zp false [3,27] [40] 1 0 (by decide)),Z1318,Z1318⟩,⟨(R u56 Z2055 56),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨bk107.2.2.2.1.1,(zp false [23,39,54] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R Z772 u111 111),(zp true [7,28,31] [] 0 0 (by decide)),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1468,(zp false [24,57] [40] 1 0 (by decide)),Z1468,Z1468⟩,⟨(R u112 bk107.2.1.2.2.2.1 112),(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),(R u112 bk107.2.1.2.2.2.1 112),(R u112 bk107.2.1.2.2.2.1 112)⟩,⟨Z3319,(zp false [30,53,54] [] 0 0 (by decide)),Z3319,Z3319⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 28 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u87 Z1072 87),(R (R (zp true [21,25,61] [] 0 0 (by decide)) u90 90) u126 126),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [3,23,51] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,23,27] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z354,(zb 57 3 (by decide)),Z354,Z354⟩,⟨(R u87 Z1194 87),(zp true [28,31,41] [] 0 0 (by decide)),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨bk109.1.1.2.2.2.1,(zp false [5,18,39] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u64 (R u56 Z2849 56) 64),(zp false [20,23,53] [] 0 0 (by decide)),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [28,62] [16] 1 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1365,(zp false [5,57] [40] 1 0 (by decide)),Z1365,Z1365⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [6,30,39] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3093,(zp false [24,30,53] [] 0 0 (by decide)),Z3093,Z3093⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,14,31] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R Z1517 u94 94),(zp false [33,57] [40] 1 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk109.1.2.1.1.2,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 5 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 14 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R Z960 u20 20),(zp true [11,31,62] [] 0 0 (by decide)),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1578,(zp false [3,6,20] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk49.1.1.2.2.2.1,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩⟩,⟨⟨Z189,(zb 33 4 (by decide)),Z189,Z189⟩,⟨Z1110,(R (zp true [25,26,37] [] 0 0 (by decide)) u90 90),Z1110,Z1110⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,30,39] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2681,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z2681,Z2681⟩⟩,⟨⟨Z393,(zp true [7,59] [32] 0 1 (by decide)),Z393,Z393⟩,⟨Z1254,(R (zp true [31,37,61] [] 0 0 (by decide)) u126 126),Z1254,Z1254⟩,⟨Z1982,(zp false [5,27,39] [] 0 0 (by decide)),Z1982,Z1982⟩,⟨Z2942,(zp false [20,39,51] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z615,(zp true [38,41] [32] 0 1 (by decide)),Z615,Z615⟩,⟨Z1411,(zp false [17,53] [40] 1 0 (by decide)),Z1411,Z1411⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u64 Z3173 64),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 18 5 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R u84 Z1022 84),(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u87 Z1612 87),(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨bk113.1.1.1.1.1,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z250,(zb 41 0 (by decide)),Z250,Z250⟩,⟨Z1134,(R (zp true [25,35,59] [] 0 0 (by decide)) u90 90),Z1134,Z1134⟩,⟨Z1858,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),Z1858,Z1858⟩,⟨(R u56 Z2748 56),(zp false [18,20,24] [] 0 0 (by decide)),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [14,31] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1305 u90 90),(zp true [37,41,59] [] 0 0 (by decide)),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2028,(zp false [5,51,53] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨(R (R Z2997 u90 90) u126 126),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u78 Z702 78),(zp true [7,14,31] [] 0 0 (by decide)),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1438 u20 20),(zp false [20,57] [40] 1 0 (by decide)),(R Z1438 u20 20),(R Z1438 u20 20)⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [9,23,53] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u64 Z3265 64),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 24 3 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u84 Z1039 84),(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u64 Z1643 64),(zp false [3,20,23] [] 0 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z300,(zb 48 5 (by decide)),Z300,Z300⟩,⟨(R u87 Z1182 87),(R (zp true [26,31,61] [] 0 0 (by decide)) u126 126),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1884,(zp false [5,17,20] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R u87 Z2831 87),(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u78 Z496 78),(R (R (zp true [25,61] [16] 1 0 (by decide)) u90 90) u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1322,(zp false [3,53] [40] 1 0 (by decide)),Z1322,Z1322⟩,⟨Z2062,(zp false [6,23,30] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨bk107.2.2.1.2.2.1,(zp false [23,51,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R Z776 u111 111),(zp true [7,31,41] [] 0 0 (by decide)),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1488,(zp false [27,33] [40] 1 0 (by decide)),Z1488,Z1488⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3324,(zp false [33,53,54] [] 0 0 (by decide)),Z3324,Z3324⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 29 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1093,(zp true [21,28,31] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1742,(zp false [3,24,39] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.2.1.1.2.2.1,(zp false [17,23,39] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z360,(zb 59 1 (by decide)),Z360,Z360⟩,⟨(R u87 Z1198 87),(zp true [28,35,41] [] 0 0 (by decide)),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1955,(zp false [5,20,27] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨(R u56 Z2853 56),(zp false [20,24,53] [] 0 0 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z559,(zp true [31,37] [16] 1 0 (by decide)),Z559,Z559⟩,⟨Z1383,(zp false [9,20] [40] 1 0 (by decide)),Z1383,Z1383⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [6,39,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R Z3100 u128 128),(zp false [24,53,57] [] 0 0 (by decide)),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [11,21,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1524,(zp false [51,54] [40] 1 0 (by decide)),Z1524,Z1524⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zb 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 14 5 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u87 (R u84 Z969 84) 87),(R (zp true [11,38,61] [] 0 0 (by decide)) u126 126),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1585,(zp false [3,6,30] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 35 2 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1114,(R (zp true [25,28,35] [] 0 0 (by decide)) u90 90),Z1114,Z1114⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.2.2.1.2.1,(zp false [17,30,39] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z398,(zp true [11,28] [32] 0 1 (by decide)),Z398,Z398⟩,⟨Z1267,(R (zp true [31,38,61] [] 0 0 (by decide)) u126 126),Z1267,Z1267⟩,⟨(R Z1991 u110 110),(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2959,(zp false [23,24,27] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [38,62] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1416,(zp false [18,39] [40] 1 0 (by decide)),Z1416,Z1416⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3211,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 20 3 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R u84 Z1027 84),(zp true [14,26,59] [] 0 0 (by decide)),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u87 Z1618 87),(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨bk49.1.2.2.1.1,(R (zp false [15,30,39] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z270,(zb 41 5 (by decide)),Z270,Z270⟩,⟨(R Z1143 u94 94),(R (zp true [25,41,59] [] 0 0 (by decide)) u90 90),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1866,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),Z1866,Z1866⟩,⟨Z2759,(zp false [18,23,39] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨Z459,(zp true [14,62] [16] 1 0 (by decide)),Z459,Z459⟩,⟨Z1310,(R (zp true [38,59,61] [] 0 0 (by decide)) u126 126),Z1310,Z1310⟩,⟨(R Z2044 u111 111),(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨bk43.2.2.2.1.2.1,(zp false [23,30,39] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(zp true [7,21,31] [] 0 0 (by decide)),(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨(R u84 Z1448 84),(zp false [23,33] [40] 1 0 (by decide)),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨bk43.2.1.2.1.1,(zp false [9,24,39] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u64 Z3271 64),(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨Z88,(zb 25 4 (by decide)),Z88,Z88⟩,⟨Z1062,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Z1062,Z1062⟩,⟨Z1659,(zp false [3,20,51] [] 0 0 (by decide)),Z1659,Z1659⟩,⟨bk113.1.2.2.2.2.2,(zp false [17,20,24] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R u87 Z336 87),(zb 51 5 (by decide)),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1186 87),(zp true [26,41,59] [] 0 0 (by decide)),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1888,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),Z1888,Z1888⟩,⟨(R u56 Z2841 56),(zp false [18,39,53] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z512,(zp true [26,62] [16] 1 0 (by decide)),Z512,Z512⟩,⟨Z1326,(zp false [5,20] [40] 1 0 (by decide)),Z1326,Z1326⟩,⟨(R u112 Z2077 112),(zp false [6,23,53] [] 0 0 (by decide)),(R u112 Z2077 112),(R u112 Z2077 112)⟩,⟨(R u64 Z3063 64),(zp false [24,27,53] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u78 Z814 78),(zp true [7,35,37] [] 0 0 (by decide)),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1506,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z1506,Z1506⟩,⟨bk45.1.2.2.1.2.2,(zp false [9,53,54] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3333,(zp false [39,53,54] [] 0 0 (by decide)),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z159,(zb 30 1 (by decide)),Z159,Z159⟩,⟨Z1098,(zp true [21,31,38] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1756,(zp false [3,27,51] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨Z2628,(zp false [17,24,27] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z369,(m.conC 1 (by decide)),Z369,Z369⟩,⟨Z1215,(zp true [28,38,62] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨Z1964,(zp false [5,20,51] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R u64 (R u56 Z2857 56) 64),(zp false [20,27,57] [] 0 0 (by decide)),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [31,59] [16] 1 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1389,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z1389,Z1389⟩,⟨Z2177,(zp false [6,51,54] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨(R Z3104 u128 128),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z905 u20 20),(R (zp true [11,25,59] [] 0 0 (by decide)) u90 90),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1532,(zp false [3,5,6] [] 0 0 (by decide)),Z1532,Z1532⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 7 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 11 0 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R u84 Z922 84),(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1542 u14 14),(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),(R Z1542 u14 14),(R Z1542 u14 14)⟩,⟨(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128)⟩⟩,⟨⟨(R u84 Z173 84),(zb 31 2 (by decide)),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1103,(R (zp true [21,38,61] [] 0 0 (by decide)) u126 126),Z1103,Z1103⟩,⟨Z1779,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Z1779,Z1779⟩,⟨(R u84 Z2663 84),(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R Z379 u16 16),(zb 62 5 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u87 (R u84 Z1228 84) 87),(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,⟨Z1970,(zp false [5,23,33] [] 0 0 (by decide)),Z1970,Z1970⟩,⟨bk49.2.2.2.1.1,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z592,(zp true [31,62] [32] 0 1 (by decide)),Z592,Z592⟩,⟨Z1397,(zp false [17,20] [40] 1 0 (by decide)),Z1397,Z1397⟩,⟨Z2201,(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z2201,Z2201⟩,⟨bk109.2.2.2.2.2.2,(zp false [27,33,39] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 17 4 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u87 Z980 87),(R (zp true [14,21,25] [] 0 0 (by decide)) u90 90),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u87 Z1600 87),(zp false [3,9,24] [] 0 0 (by decide)),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨bk113.1.1.2.1.2.1,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 37 4 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1122,(R (zp true [25,31,37] [] 0 0 (by decide)) u90 90),Z1122,Z1122⟩,⟨Z1841,(zp false [3,51,54] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨bk113.2.2.2.1.1,(zp false [17,39,51] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z404,(zp true [11,59] [32] 0 1 (by decide)),Z404,Z404⟩,⟨Z1279,(R (zp true [31,59,61] [] 0 0 (by decide)) u126 126),Z1279,Z1279⟩,⟨Z2006,(zp false [5,30,39] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨Z2972,(zp false [23,27,39] [] 0 0 (by decide)),Z2972,Z2972⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [59,62] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1425,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z1425,Z1425⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3252,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z3252,Z3252⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 21 4 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u84 Z1032 84),(zp true [14,28,59] [] 0 0 (by decide)),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u64 Z1629 64),(zp false [3,17,33] [] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [15,39,54] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R u78 Z287 78),(zb 44 1 (by decide)),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u87 Z1175 87),(R (R (zp true [25,61,62] [] 0 0 (by decide)) u90 90) u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1875,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Z1875,Z1875⟩,⟨(R Z2783 u120 120),(zp false [18,27,53] [] 0 0 (by decide)),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z479,(R (zp true [21,61] [16] 1 0 (by decide)) u126 126),Z479,Z479⟩,⟨Z1315,(R (zp true [59,61,62] [] 0 0 (by decide)) u126 126),Z1315,Z1315⟩,⟨Z2050,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z2050,Z2050⟩,⟨bk107.2.2.2.2.1.2,(zp false [23,33,54] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [7,25,41] [] 0 0 (by decide)) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1462 u90 90),(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨bk107.2.1.2.1.2.1,(zp false [9,27,53] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R u64 (R u56 Z3282 56) 64),(zp false [30,39,53] [] 0 0 (by decide)),(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 27 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R Z1068 u23 23),(R (zp true [21,25,35] [] 0 0 (by decide)) u90 90),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R (R Z1677 u94 94) u128 128),(zp false [3,23,30] [] 0 0 (by decide)),(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,20,51] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R u87 Z346 87),(zb 57 0 (by decide)),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1191 87),(zp true [28,31,35] [] 0 0 (by decide)),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨bk109.1.1.2.1.1,(zp false [5,17,53] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u56 Z2846 56),(zp false [20,23,33] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [28,59] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1360,(zp false [5,33] [40] 1 0 (by decide)),Z1360,Z1360⟩,⟨(R u112 Z2090 112),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R u112 Z2090 112),(R u112 Z2090 112)⟩,⟨Z3080,(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),Z3080,Z3080⟩⟩,⟨⟨Z820,(R (zp true [7,41,61] [] 0 0 (by decide)) u126 126),Z820,Z820⟩,⟨(R Z1514 u94 94),(zp false [30,54] [40] 1 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk109.1.2.2.1.1,(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 11 4 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R (R Z957 u20 20) u23 23),(zp true [11,31,38] [] 0 0 (by decide)),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1573,(zp false [3,5,51] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨(R u84 Z184 84),(zb 33 1 (by decide)),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1107,(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),Z1107,Z1107⟩,⟨Z1784,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z1784,Z1784⟩,⟨(R u84 Z2670 84),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z390,(zp true [7,31] [32] 0 0 (by decide)),Z390,Z390⟩,⟨(R u84 Z1238 84),(zp true [31,35,62] [] 0 0 (by decide)),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1976,(zp false [5,23,54] [] 0 0 (by decide)),Z1976,Z1976⟩,⟨bk113.2.2.2.2.2.1,(zp false [20,30,53] [] 0 0 (by decide)),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨Z605,(zp true [37,59] [32] 0 1 (by decide)),Z605,Z605⟩,⟨Z1408,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z1408,Z1408⟩,⟨(R Z2206 u110 110),(zp false [9,17,20] [] 0 0 (by decide)),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨bk109.2.2.1.2.1,(zp false [27,51,53] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 18 2 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1019 84),(R (zp true [14,25,28] [] 0 0 (by decide)) u90 90),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1608,(zp false [3,9,53] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [15,27,57] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 38 2 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1128,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u90 90) u126 126),Z1128,Z1128⟩,⟨Z1852,(zp false [5,6,17] [] 0 0 (by decide)),Z1852,Z1852⟩,⟨bk113.2.1.2.2.2.1,(zp false [17,51,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [14,28] [16] 1 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1301 u90 90),(zp true [35,41,59] [] 0 0 (by decide)),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2021,(zp false [5,39,53] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R (R Z2994 u90 90) u126 126),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [7,11,59] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R Z1434 u20 20),(zp false [20,51] [40] 1 0 (by decide)),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨bk107.1.2.1.2.2.2,(zp false [9,23,27] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R (R Z3261 u111 111) u128 128),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 24 0 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u84 Z1036 84),(zp true [14,31,37] [] 0 0 (by decide)),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1636,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z1636,Z1636⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z291 78),(zb 48 1 (by decide)),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u87 Z1179 87),(zp true [26,28,62] [] 0 0 (by decide)),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1879,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),Z1879,Z1879⟩,⟨Z2787,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R Z485 u14 14),(R (zp true [25,31] [16] 1 0 (by decide)) u90 90),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1319,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1319,Z1319⟩,⟨Z2056,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z2056,Z2056⟩,⟨bk107.2.2.1.2.2.2,(zp false [23,39,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R Z773 u111 111),(R (zp true [7,28,61] [] 0 0 (by decide)) u126 126),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1471,(zp false [24,57] [46] 0 0 (by decide)),Z1471,Z1471⟩,⟨(R u112 bk107.2.1.2.2.2.2 112),(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),(R u112 bk107.2.1.2.2.2.2 112),(R u112 bk107.2.1.2.2.2.2 112)⟩,⟨Z3320,(zp false [33,39,53] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 28 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1077,(R (zp true [21,25,62] [] 0 0 (by decide)) u90 90),Z1077,Z1077⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [3,23,53] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.2.2.1,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z356,(zb 57 4 (by decide)),Z356,Z356⟩,⟨(R u87 Z1195 87),(zp true [28,31,59] [] 0 0 (by decide)),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨bk109.1.2.1.1.1,(zp false [5,18,51] [] 0 0 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨(R u56 Z2850 56),(zp false [20,23,54] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [28,62] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1371,(zp false [6,20] [40] 1 0 (by decide)),Z1371,Z1371⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [6,33,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z3094,(zp false [24,30,57] [] 0 0 (by decide)),Z3094,Z3094⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,14,59] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1520,(zp false [39,53] [40] 1 0 (by decide)),Z1520,Z1520⟩,⟨bk109.2.1.2.1.1,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 14 2 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R Z962 u23 23),(zp true [11,35,41] [] 0 0 (by decide)),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1579,(zp false [3,6,23] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨(R u49 Z2505 49),(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z194,(zb 33 5 (by decide)),Z194,Z194⟩,⟨Z1111,(R (zp true [25,26,59] [] 0 0 (by decide)) u90 90),Z1111,Z1111⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,30,51] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z394,(R (zp true [7,61] [32] 0 0 (by decide)) u126 126),Z394,Z394⟩,⟨Z1255,(zp true [31,37,62] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨Z1985,(zp false [5,27,53] [] 0 0 (by decide)),Z1985,Z1985⟩,⟨Z2946,(zp false [20,39,53] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z616,(zp true [38,59] [32] 0 1 (by decide)),Z616,Z616⟩,⟨Z1412,(zp false [18,20] [40] 1 0 (by decide)),Z1412,Z1412⟩,⟨bk43.1.2.2.1.2.1,(zp false [9,17,30] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R u64 Z3174 64),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 20 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u84 Z1024 84),(R (R (zp true [14,25,61] [] 0 0 (by decide)) u90 90) u126 126),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u87 Z1613 87),(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2521 113),(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z263,(zb 41 1 (by decide)),Z263,Z263⟩,⟨Z1137,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u90 90) u126 126),Z1137,Z1137⟩,⟨Z1862,(zp false [5,6,30] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨(R u56 Z2749 56),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [14,59] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1306,(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),Z1306,Z1306⟩,⟨Z2029,(zp false [5,51,54] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨(R (R Z2998 u90 90) u126 126),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨(R u78 Z708 78),(zp true [7,14,35] [] 0 0 (by decide)),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R Z1439 u20 20),(zp false [23,27] [40] 1 0 (by decide)),(R Z1439 u20 20),(R Z1439 u20 20)⟩,⟨Z2242,(zp false [9,24,27] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨(R u64 (R u56 Z3266 56) 64),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 25 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u84 Z1040 84),(zp true [14,31,62] [] 0 0 (by decide)),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1646 u16 16),(zp false [3,20,27] [] 0 0 (by decide)),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk113.1.2.2.2.1,(zp false [17,18,39] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z309,(zb 51 0 (by decide)),Z309,Z309⟩,⟨(R u87 Z1183 87),(zp true [26,31,62] [] 0 0 (by decide)),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1885,(zp false [5,17,23] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R u87 Z2832 87),(zp false [18,30,53] [] 0 0 (by decide)),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u78 Z498 78),(R (zp true [25,62] [16] 1 0 (by decide)) u90 90),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1323,(zp false [3,57] [40] 1 0 (by decide)),Z1323,Z1323⟩,⟨(R u56 Z2065 56),(zp false [6,23,33] [] 0 0 (by decide)),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z3047,(zp false [23,53,54] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨(R u78 Z805 78),(zp true [7,31,59] [] 0 0 (by decide)),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1489,(zp false [27,53] [40] 1 0 (by decide)),Z1489,Z1489⟩,⟨bk107.2.2.1.1.1,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3325,(zp false [39,51,53] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z139,(zb 29 2 (by decide)),Z139,Z139⟩,⟨Z1095,(R (zp true [21,28,61] [] 0 0 (by decide)) u126 126),Z1095,Z1095⟩,⟨Z1748,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),Z1748,Z1748⟩,⟨bk113.2.1.1.2.1,(zp false [17,23,51] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z363,(m.conC 8 (by decide)),Z363,Z363⟩,⟨(R u87 Z1199 87),(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1956,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),Z1956,Z1956⟩,⟨(R u64 (R u56 Z2854 56) 64),(zp false [20,24,57] [] 0 0 (by decide)),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z565,(zp true [31,37] [32] 0 1 (by decide)),Z565,Z565⟩,⟨Z1385,(zp false [9,24] [40] 1 0 (by decide)),Z1385,Z1385⟩,⟨Z2155,(zp false [6,39,53] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨(R Z3101 u128 128),(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [11,25,26] [] 0 0 (by decide)) u90 90),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1526,(zp false [51,57] [40] 1 0 (by decide)),Z1526,Z1526⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zb 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 17 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u84 Z970 84),(zp true [11,41,59] [] 0 0 (by decide)),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1588,(zp false [3,6,39] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk113.1.1.1.1.2.2,(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨bk1.2.2.2.1.1,(zb 35 3 (by decide)),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨Z1115,(R (zp true [25,28,38] [] 0 0 (by decide)) u90 90),Z1115,Z1115⟩,⟨bk107.1.2.1.1.1,(zp false [3,39,53] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.2.1.2.1,(zp false [17,30,53] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z399,(zp true [11,31] [16] 1 0 (by decide)),Z399,Z399⟩,⟨Z1273,(zp true [31,38,62] [] 0 0 (by decide)),Z1273,Z1273⟩,⟨(R Z1993 u110 110),(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2962,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z2962,Z2962⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [41,59] [32] 0 1 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1417,(zp false [18,53] [40] 1 0 (by decide)),Z1417,Z1417⟩,⟨(R u43 Z2225 43),(zp false [9,18,53] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 Z3220 64),(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 20 4 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R u84 Z1028 84),(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1621,(zp false [3,17,20] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R Z272 u14 14),(zb 42 0 (by decide)),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1144,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u90 90) u126 126),Z1144,Z1144⟩,⟨Z1867,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),Z1867,Z1867⟩,⟨Z2770,(zp false [18,23,51] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨Z463,(zp true [14,62] [32] 0 1 (by decide)),Z463,Z463⟩,⟨Z1311,(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),Z1311,Z1311⟩,⟨(R Z2046 u111 111),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨bk43.2.2.1.2.2.2,(zp false [23,30,53] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),(R (zp true [7,21,61] [] 0 0 (by decide)) u126 126),(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1449,(zp false [23,39] [40] 1 0 (by decide)),Z1449,Z1449⟩,⟨bk43.2.1.1.2.2.2,(zp false [9,24,53] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R u64 (R u56 Z3273 56) 64),(zp false [30,33,39] [] 0 0 (by decide)),(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 25 5 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R Z1063 u23 23),(R (zp true [14,59,61] [] 0 0 (by decide)) u126 126),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1668,(zp false [3,20,53] [] 0 0 (by decide)),Z1668,Z1668⟩,⟨bk113.1.2.1.2.1,(zp false [17,20,27] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R u87 Z340 87),(zb 53 2 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1187 87),(zp true [26,41,62] [] 0 0 (by decide)),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1889,(zp false [5,17,30] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R u64 (R u56 Z2842 56) 64),(zp false [18,51,53] [] 0 0 (by decide)),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [28,31] [16] 1 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1327,(zp false [5,23] [40] 1 0 (by decide)),Z1327,Z1327⟩,⟨(R u112 Z2080 112),(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨(R u64 Z3065 64),(zp false [24,27,57] [] 0 0 (by decide)),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u78 Z815 78),(zp true [7,35,38] [] 0 0 (by decide)),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1507,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z1507,Z1507⟩,⟨bk45.1.2.1.2.1,(zp false [9,53,57] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3339,(zp false [39,53,57] [] 0 0 (by decide)),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(zb 30 2 (by decide)),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1099,(zp true [21,31,41] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1768,(zp false [3,27,53] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨(R u56 Z2640 56),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z372,(zb 61 0 (by decide)),Z372,Z372⟩,⟨(R u56 Z1216 56),(zp true [28,41,59] [] 0 0 (by decide)),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1965,(zp false [5,20,53] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨(R u64 (R u56 Z2858 56) 64),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R Z588 u16 16),(zp true [31,59] [32] 0 1 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1390,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),Z1390,Z1390⟩,⟨Z2178,(zp false [6,53,54] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z3105,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R Z906 u20 20),(R (R (zp true [11,25,61] [] 0 0 (by decide)) u90 90) u126 126),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1534,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z1534,Z1534⟩,⟨(R u112 Z2479 112),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),(R u112 Z2479 112),(R u112 Z2479 112)⟩,(zb 9 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 11 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u84 Z925 84),(zp true [11,28,31] [] 0 0 (by decide)),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1544 u14 14),(zp false [3,5,30] [] 0 0 (by decide)),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨(R u84 Z175 84),(zb 31 4 (by decide)),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1104,(R (zp true [21,41,61] [] 0 0 (by decide)) u126 126),Z1104,Z1104⟩,⟨Z1780,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z1780,Z1780⟩,⟨(R u84 Z2664 84),(zp false [17,27,39] [] 0 0 (by decide)),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z383,(R (zp true [7,25] [16] 0 0 (by decide)) u90 90),Z383,Z383⟩,⟨(R u87 (R u84 Z1232 84) 87),(zp true [31,35,38] [] 0 0 (by decide)),(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨Z1972,(zp false [5,23,39] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z594,(zp true [35,59] [32] 0 1 (by decide)),Z594,Z594⟩,⟨Z1398,(zp false [17,23] [40] 1 0 (by decide)),Z1398,Z1398⟩,⟨(R Z2202 u110 110),(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨bk109.2.2.2.2.2.1,(zp false [27,33,53] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 17 5 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u84 Z1016 84),(zp true [14,21,31] [] 0 0 (by decide)),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1602,(zp false [3,9,27] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk113.1.1.2.1.1,(R (zp false [15,27,39] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 37 5 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1124,(R (zp true [25,31,38] [] 0 0 (by decide)) u90 90),Z1124,Z1124⟩,⟨Z1847,(zp false [3,51,57] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨bk113.2.2.1.2.2.2,(zp false [17,39,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z405,(R (zp true [11,61] [16] 1 0 (by decide)) u126 126),Z405,Z405⟩,⟨Z1292,(zp true [31,59,62] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨Z2017,(zp false [5,30,53] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨Z2975,(zp false [23,27,51] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [61,62] [16] 1 0 (by decide)) u126 126),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1426,(zp false [20,30] [40] 1 0 (by decide)),Z1426,Z1426⟩,⟨bk107.1.2.2.1.2.1,(zp false [9,20,53] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3255,(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),Z3255,Z3255⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 23 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u84 Z1033 84),(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1630,(zp false [3,17,39] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R u78 Z288 78),(zb 44 4 (by decide)),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u87 Z1176 87),(zp true [26,28,31] [] 0 0 (by decide)),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1876,(R (zp false [5,15,27] [] 0 0 (by decide)) u16 16),Z1876,Z1876⟩,⟨(R (R Z2784 u120 120) u126 126),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R Z480 u14 14),(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1316,(zp false [3,20] [40] 1 0 (by decide)),Z1316,Z1316⟩,⟨(R u56 Z2052 56),(zp false [6,17,39] [] 0 0 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨bk107.2.2.2.1.2.2,(zp false [23,39,51] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z750,(R (R (zp true [7,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z750,Z750⟩,⟨Z1466,(zp false [24,33] [40] 1 0 (by decide)),Z1466,Z1466⟩,⟨bk107.2.1.2.2.1.1,(zp false [9,27,57] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3317,(zp false [30,39,54] [] 0 0 (by decide)),Z3317,Z3317⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 27 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u87 Z1070 87),(R (zp true [21,25,37] [] 0 0 (by decide)) u90 90),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,23,33] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,20,53] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z348,(zb 57 1 (by decide)),Z348,Z348⟩,⟨(R u87 Z1192 87),(zp true [28,31,37] [] 0 0 (by decide)),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨bk109.1.1.2.2.1,(zp false [5,17,54] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u56 Z2847 56),(zp false [20,23,39] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1361,(zp false [5,39] [40] 1 0 (by decide)),Z1361,Z1361⟩,⟨(R u112 Z2093 112),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨Z3082,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z3082,Z3082⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,59,61] [] 0 0 (by decide)) u126 126),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1515 u94 94),(zp false [33,39] [40] 1 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk109.1.2.1.2.2.1,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 11 5 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z958 u20 20) u23 23),(zp true [11,31,59] [] 0 0 (by decide)),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1575,(zp false [3,5,53] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk49.1.1.2.1.1,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩⟩,⟨⟨(R u84 Z186 84),(zb 33 2 (by decide)),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1108,(R (zp true [25,26,28] [] 0 0 (by decide)) u90 90),Z1108,Z1108⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u84 Z2674 84),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z391,(zp true [7,31] [32] 0 1 (by decide)),Z391,Z391⟩,⟨(R u84 Z1239 84),(zp true [31,37,41] [] 0 0 (by decide)),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1979,(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),Z1979,Z1979⟩,⟨bk113.2.2.2.2.1.2,(zp false [20,33,39] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z608,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),Z608,Z608⟩,⟨Z1409,(R (zp false [17,29] [46] 0 0 (by decide)) u94 94),Z1409,Z1409⟩,⟨bk43.1.2.2.2.2.2,(zp false [9,17,24] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨(R Z3153 u126 126),(zp false [27,53,54] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨Z35,(zb 18 3 (by decide)),Z35,Z35⟩,⟨(R u84 Z1020 84),(R (zp true [14,25,31] [] 0 0 (by decide)) u90 90),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u87 Z1609 87),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨bk113.1.2.1.1.2.2,(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z244,(zb 38 3 (by decide)),Z244,Z244⟩,⟨Z1131,(R (zp true [25,31,62] [] 0 0 (by decide)) u90 90),Z1131,Z1131⟩,⟨Z1853,(zp false [5,6,20] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2731,(zp false [17,53,54] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [14,28] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R Z1302 u90 90),(R (zp true [35,59,61] [] 0 0 (by decide)) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2025,(zp false [5,39,54] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨(R (R Z2995 u90 90) u126 126),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨(R u78 Z698 78),(R (zp true [7,11,61] [] 0 0 (by decide)) u126 126),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R Z1435 u20 20),(zp false [20,53] [40] 1 0 (by decide)),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R (R Z3262 u111 111) u128 128),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 24 1 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u84 Z1037 84),(zp true [14,31,41] [] 0 0 (by decide)),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u64 Z1638 64),(zp false [3,18,39] [] 0 0 (by decide)),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R u78 Z293 78),(zb 48 2 (by decide)),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u87 Z1180 87),(zp true [26,31,38] [] 0 0 (by decide)),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1880,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),Z1880,Z1880⟩,⟨(R u56 Z2795 56),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u78 Z486 78),(R (zp true [25,38] [32] 0 1 (by decide)) u90 90),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1320,(zp false [3,39] [40] 1 0 (by decide)),Z1320,Z1320⟩,⟨(R u56 Z2059 56),(zp false [6,20,53] [] 0 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨bk107.2.2.2.2.2.2,(zp false [23,51,53] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R Z774 u111 111),(zp true [7,28,62] [] 0 0 (by decide)),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1477,(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),Z1477,Z1477⟩,⟨(R u112 bk107.2.1.2.2.1.2 112),(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),(R u112 bk107.2.1.2.2.1.2 112),(R u112 bk107.2.1.2.2.1.2 112)⟩,⟨Z3321,(zp false [33,39,57] [] 0 0 (by decide)),Z3321,Z3321⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 28 2 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u87 Z1082 87),(zp true [21,26,31] [] 0 0 (by decide)),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [3,23,54] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.2.1.2.1,(zp false [17,23,30] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z357,(m.conC 2 (by decide)),Z357,Z357⟩,⟨(R u87 Z1196 87),(R (zp true [28,31,61] [] 0 0 (by decide)) u126 126),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1939,(zp false [5,20,23] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨(R u64 (R u56 Z2851 56) 64),(zp false [20,24,27] [] 0 0 (by decide)),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [31,35] [16] 1 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1381,(zp false [6,53] [40] 1 0 (by decide)),Z1381,Z1381⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [6,33,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3098,(zp false [24,33,39] [] 0 0 (by decide)),Z3098,Z3098⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1521,(zp false [39,54] [40] 1 0 (by decide)),Z1521,Z1521⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,(zb 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 14 3 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u87 (R u84 Z967 84) 87),(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨Z1582,(zp false [3,6,27] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk113.1.1.1.2.1,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 34 4 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1112,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u90 90) u126 126),Z1112,Z1112⟩,⟨bk107.1.1.2.2.1.1,(zp false [3,33,39] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.2.2.1.1.1,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩⟩,⟨⟨Z395,(R (zp true [7,61] [32] 0 1 (by decide)) u126 126),Z395,Z395⟩,⟨Z1258,(zp true [31,38,41] [] 0 0 (by decide)),Z1258,Z1258⟩,⟨Z1988,(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),Z1988,Z1988⟩,⟨Z2949,(zp false [20,51,53] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨Z617,(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),Z617,Z617⟩,⟨Z1413,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z1413,Z1413⟩,⟨bk43.1.2.1.2.2.2,(zp false [9,17,39] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3176,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z3176,Z3176⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 20 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u84 Z1025 84),(zp true [14,26,28] [] 0 0 (by decide)),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u87 Z1615 87),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2522,(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),Z2522,Z2522⟩⟩,⟨⟨(R Z268 u14 14),(zb 41 3 (by decide)),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1140,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u90 90) u126 126),Z1140,Z1140⟩,⟨Z1863,(zp false [5,6,39] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨(R u56 Z2750 56),(zp false [18,20,53] [] 0 0 (by decide)),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1308,(R (zp true [37,59,61] [] 0 0 (by decide)) u126 126),Z1308,Z1308⟩,⟨Z2032,(zp false [5,53,54] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨bk43.2.2.2.2.1.1,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R (zp true [7,14,61] [] 0 0 (by decide)) u126 126),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨(R u84 Z1444 84),(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u64 Z3268 64),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 25 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u84 Z1041 84),(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1656,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z1656,Z1656⟩,⟨bk113.1.2.2.1.2.2,(zp false [17,18,53] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R Z323 u23 23),(zb 51 1 (by decide)),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1184 87),(R (zp true [26,35,61] [] 0 0 (by decide)) u126 126),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1886,(zp false [5,17,24] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨(R u87 Z2833 87),(zp false [18,33,39] [] 0 0 (by decide)),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u78 Z503 78),(zp true [26,28] [16] 1 0 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1324,(zp false [5,17] [40] 1 0 (by decide)),Z1324,Z1324⟩,⟨(R u56 Z2068 56),(zp false [6,23,39] [] 0 0 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z3052,(zp false [23,53,57] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨(R u78 Z806 78),(R (zp true [7,31,61] [] 0 0 (by decide)) u126 126),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1503,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z1503,Z1503⟩,⟨bk45.1.2.2.2.2.2,(zp false [9,33,53] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3326,(zp false [39,51,54] [] 0 0 (by decide)),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z141,(zb 29 3 (by decide)),Z141,Z141⟩,⟨Z1096,(zp true [21,31,35] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1754,(zp false [3,27,33] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.2.1.1.1.2.2,(zp false [17,23,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z365,(zb 59 5 (by decide)),Z365,Z365⟩,⟨(R u87 Z1200 87),(R (zp true [28,37,61] [] 0 0 (by decide)) u126 126),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1959,(zp false [5,20,30] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨(R u64 (R u56 Z2855 56) 64),(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z579,(zp true [31,38] [16] 1 0 (by decide)),Z579,Z579⟩,⟨Z1387,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z1387,Z1387⟩,⟨Z2175,(zp false [6,39,54] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z3102,(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),Z3102,Z3102⟩⟩,⟨⟨Z883,(R (zp true [11,25,31] [] 0 0 (by decide)) u90 90),Z883,Z883⟩,⟨Z1528,(zp false [53,54] [40] 1 0 (by decide)),Z1528,Z1528⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 7 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 17 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u84 Z971 84),(R (zp true [11,59,61] [] 0 0 (by decide)) u126 126),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1591,(zp false [3,6,51] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 37 0 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1116,(R (zp true [25,28,41] [] 0 0 (by decide)) u90 90),Z1116,Z1116⟩,⟨Z1833,(zp false [3,39,54] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk113.2.2.1.1.2.2,(zp false [17,30,57] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z400,(zp true [11,31] [32] 0 1 (by decide)),Z400,Z400⟩,⟨Z1275,(zp true [31,41,59] [] 0 0 (by decide)),Z1275,Z1275⟩,⟨(R Z1994 u110 110),(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2965,(zp false [23,24,53] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [59,61] [16] 1 0 (by decide)) u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1419,(zp false [20,23] [40] 1 0 (by decide)),Z1419,Z1419⟩,⟨bk107.1.2.2.2.2.1,(zp false [9,20,23] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3237,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3237,Z3237⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 20 5 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u84 Z1029 84),(zp true [14,26,62] [] 0 0 (by decide)),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1625,(zp false [3,17,23] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk49.1.2.1.2.1,(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R Z273 u14 14),(zb 42 2 (by decide)),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R Z1145 u94 94),(R (zp true [25,41,62] [] 0 0 (by decide)) u90 90),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1869,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z1869,Z1869⟩,⟨Z2779,(zp false [18,23,53] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨Z469,(R (zp true [21,25] [32] 0 0 (by decide)) u90 90),Z469,Z469⟩,⟨Z1312,(R (zp true [41,59,61] [] 0 0 (by decide)) u126 126),Z1312,Z1312⟩,⟨(R Z2047 u111 111),(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨bk43.2.2.2.2.2.1,(zp false [23,33,39] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [7,25,26] [] 0 0 (by decide)) u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u84 Z1456 84),(zp false [23,51] [40] 1 0 (by decide)),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨bk43.2.1.1.2.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R u64 (R u56 Z3275 56) 64),(zp false [30,33,51] [] 0 0 (by decide)),(R u64 (R u56 Z3275 56) 64),(R u64 (R u56 Z3275 56) 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 26 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R Z1064 u23 23),(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R (R Z1673 u94 94) u128 128),(zp false [3,23,24] [] 0 0 (by decide)),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨Z2574,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z2574,Z2574⟩⟩,⟨⟨(R u87 Z342 87),(zb 53 5 (by decide)),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1188 87),(R (zp true [26,59,61] [] 0 0 (by decide)) u126 126),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1890,(zp false [5,17,33] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R u56 Z2843 56),(zp false [18,53,54] [] 0 0 (by decide)),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [28,31] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1329,(zp false [5,24] [40] 1 0 (by decide)),Z1329,Z1329⟩,⟨(R u112 Z2084 112),(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨Z3067,(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u112 (R u78 Z816 78) 112),(R (zp true [7,35,61] [] 0 0 (by decide)) u126 126),(R u112 (R u78 Z816 78) 112),(R u112 (R u78 Z816 78) 112)⟩,⟨Z1509,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),Z1509,Z1509⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3351,(zp false [51,53,54] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z163,(m.conC 5 (by decide)),Z163,Z163⟩,⟨Z1100,(zp true [21,31,59] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1769,(zp false [3,27,54] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨(R u56 Z2645 56),(zp false [17,24,30] [] 0 0 (by decide)),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R Z375 u16 16),(m.conC 7 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u56 Z1217 56),(R (zp true [28,41,61] [] 0 0 (by decide)) u126 126),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1966,(zp false [5,20,54] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨(R u56 Z2859 56),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z589,(R (zp true [31,61] [16] 1 0 (by decide)) u126 126),Z589,Z589⟩,⟨Z1391,(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u94 94),Z1391,Z1391⟩,⟨Z2179,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z2179,Z2179⟩,⟨bk45.2.2.2.1.1,(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R Z907 u20 20),(zp true [11,26,28] [] 0 0 (by decide)),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1537,(zp false [3,5,17] [] 0 0 (by decide)),Z1537,Z1537⟩,⟨(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128)⟩,(zb 9 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
