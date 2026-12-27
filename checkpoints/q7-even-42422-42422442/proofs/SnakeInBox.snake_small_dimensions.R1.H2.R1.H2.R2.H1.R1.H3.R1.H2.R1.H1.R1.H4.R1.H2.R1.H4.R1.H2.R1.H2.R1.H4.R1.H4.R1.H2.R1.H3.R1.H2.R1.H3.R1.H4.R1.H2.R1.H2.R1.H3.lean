import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s19205 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783705508455759888) (lf 57349) (lf 57349)) (node (lf 90067113590792198824411146) (lf 900822184887795766) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750412365) (lf 96767761154096) (lf 53331750412365) (lf 53331750412365)) (lf 8523833403)) (node (node (lf 2885787659) (lf 131948911968280) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971407) (lf 950352989259120652) (lf 131403384971407) (lf 131403384971407)) (node (lf 2023623) (lf 882798990016872490) (lf 2023623) (lf 2023623)) (lf 3408183)) (node (node (lf 88520417992845) (lf 954857684640038952) (lf 88520417992845) (lf 88520417992845)) (node (lf 34638576115755) (lf 7674476113383164837896) (lf 34638576115755) (lf 34638576115755)) (lf 1876069) (lf 3244417)) (node (node (lf 87971266199692) (lf 7527109346167288709164) (lf 87971266199692) (lf 87971266199692)) (node (lf 1646665) (lf 1044912086343712780) (lf 1646665) (lf 1646665)) (lf 1080992568731861164) (lf 13087260726))) (node (node (node (lf 1597579) (lf 8264979093723850162192) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 123153758814262) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750363153) (lf 8560036937906308562980) (lf 53331750363153) (lf 53331750363153)) (lf 3178761)) (node (node (lf 13758472331) (lf 1080987063388209176) (lf 13758472331) (lf 13758472331)) (node (lf 26941055115281) (lf 122606553661476) (lf 26941055115281) (lf 26941055115281)) (node (lf 1007709) (lf 855781789896507442) (lf 1007709) (lf 1007709)) (lf 3342667)) (node (node (lf 114910844559497) (lf 112155286732840) (lf 114910844559497) (lf 114910844559497)) (node (lf 1564735) (lf 8560036922513145774088) (lf 1564735) (lf 1564735)) (lf 1892455) (lf 107214866432024)) (node (node (lf 8191210140627843104910) (lf 1008900882987483180) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7969930299079227113608) (lf 8781442890692871716878) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8855513644349823500462) (lf 954876383787122766))) (node (node (node (lf 11074117765) (lf 954842294296150032) (lf 11074117765) (lf 11074117765)) (node (lf 26941189349391) (lf 8855355999663247949896) (lf 26941189349391) (lf 26941189349391)) (node (lf 8855446076609906933904) (lf 801730897652367396) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3522841)) (node (node (lf 113809185431691) (lf 7822194193255813709854) (lf 113809185431691) (lf 113809185431691)) (node (lf 1080961229026328720) (lf 1044957720103157796) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 6510321749) (lf 3539291)) (node (node (lf 10182981059645083369476) (lf 109959619084328) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015844126878) (lf 8781587002582412951560) (lf 105015844126878) (lf 105015844126878)) (lf 13282160193960349040680) (lf 954870333990141982)) (node (node (lf 88255274414894044227608610) (lf 7527109347266800336942) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 100344237589254090412032012) (lf 6494001592850987663380) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16175194321) (lf 1080943082922508304))) (node (node (node (lf 11208417415) (lf 783720896249823256) (lf 11208417415) (lf 11208417415)) (node (lf 91277957943850287122169870) (lf 1080977168723214414) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1098995421161226388) (lf 8560081975002093977638) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3260711)) (node (node (lf 1187857) (lf 1080950779504148510) (lf 1187857) (lf 1187857)) (node (lf 64324987412517) (lf 1098994318964588586) (lf 64324987412517) (lf 64324987412517)) (lf 942181) (lf 3482023)) (node (node (lf 10330573011789929414664) (lf 7527055302971760164908) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 97926681115943859833552900) (lf 9002749775282748817420) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 2056427) (lf 107214061076526)) (node (node (lf 11678310534) (lf 8456159284) (lf 11678310534) (lf 11678310534)) (node (lf 100948774286038799349235726) (lf 1071946882005975076) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 13724904574675183108148) (lf 1008885487810969616)))) (node (node (node (node (lf 155655) (lf 918813493921480720) (lf 155655) (lf 155655)) (node (lf 102816082665643) (lf 102263037575222) (lf 102816082665643) (lf 102816082665643)) (node (lf 62127843434569) (lf 855781796473192498) (lf 62127843434569) (lf 62127843434569)) (lf 2056437)) (node (node (lf 11476770955) (lf 102263037575192) (lf 11476770955) (lf 11476770955)) (node (lf 131404458745999) (lf 122604942229516) (lf 131404458745999) (lf 131404458745999)) (node (lf 1777753) (lf 7674701312056231444522) (lf 1777753) (lf 1777753)) (lf 3178813)) (node (node (lf 97316511015049) (lf 95661001654312) (lf 97316511015049) (lf 97316511015049)) (node (lf 105015911276715) (lf 87970057519112) (lf 105015911276715) (lf 105015911276715)) (lf 7852564549) (lf 878297594512916496)) (node (node (lf 10335977612) (lf 8855274919476792344620) (lf 10335977612) (lf 10335977612)) (node (lf 57729796874249) (lf 792721504877281294) (lf 57729796874249) (lf 57729796874249)) (lf 69826438094895) (lf 1008913531397734458))) (node (node (node (lf 872488965) (lf 7600959357463881646096) (lf 872488965) (lf 872488965)) (node (lf 33538393350157) (lf 7822338323837052616762) (lf 33538393350157) (lf 33538393350157)) (node (lf 132505178595533) (lf 7010528450110397169700) (lf 132505178595533) (lf 132505178595533)) (lf 3293453)) (node (node (lf 11610988677) (lf 783713199668396062) (lf 11610988677) (lf 11610988677)) (node (lf 91882494582086001678942224) (lf 122607358967856) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1007643) (lf 1071961172301299772) (lf 1007643) (lf 1007643)) (lf 3359055)) (node (node (lf 7674638256168252850312) (lf 109955995058216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 34638576082975) (lf 7674611221371986198536) (lf 34638576082975) (lf 34638576082975)) (lf 16040927463) (lf 131948911812632)) (node (node (lf 15100813471) (lf 900815587817979950) (lf 15100813471) (lf 15100813471)) (node (lf 8560262142083443753096) (lf 1044913185855340558) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1974385) (lf 1008922877850550356))) (node (node (node (lf 13221798021) (lf 774706000279355416) (lf 13221798021) (lf 13221798021)) (node (lf 61027123601455) (lf 954873080621727816) (lf 61027123601455) (lf 61027123601455)) (node (lf 1728707) (lf 882795691481989156) (lf 1728707) (lf 1728707)) (lf 3473695)) (node (node (lf 113810124972175) (lf 783713200071098398) (lf 113810124972175) (lf 113810124972175)) (node (lf 92487031319406406334308386) (lf 950356289807319082) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 778319) (lf 3440993)) (node (node (lf 116558232961156) (lf 112158642372648) (lf 116558232961156) (lf 116558232961156)) (node (lf 1450145) (lf 765699906978791436) (lf 1450145) (lf 1450145)) (lf 13282160193960214593576) (lf 107213926793256)) (node (node (lf 11544076420) (lf 837765196658720814) (lf 11544076420) (lf 11544076420)) (node (lf 13758980293) (lf 801722101559345172) (lf 13758980293) (lf 13758980293)) (lf 16175145137) (lf 6862900443329807499280))) (node (node (node (lf 22541666230281) (lf 954857684640038936) (lf 22541666230281) (lf 22541666230281)) (node (lf 131403519221931) (lf 122606285029384) (lf 131403519221931) (lf 131403519221931)) (node (lf 581655) (lf 882796790993616934) (lf 581655) (lf 581655)) (lf 3244331)) (node (node (lf 26939175854089) (lf 837756400565698590) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325524299797) (lf 950373882396278832) (lf 64325524299797) (lf 64325524299797)) (lf 106994141370981130044981282) (lf 3252619)) (node (node (lf 1302683) (lf 783720901618548780) (lf 1302683) (lf 1302683)) (node (lf 8412670172896167502018) (lf 765688906493804556) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040943787) (lf 918841538044854318)) (node (node (lf 126455515504774) (lf 927851479636181044) (lf 126455515504774) (lf 126455515504774)) (node (lf 114912858300615) (lf 91270203015206) (lf 114912858300615) (lf 114912858300615)) (lf 2007253) (lf 774698304234946576)))) (node (node (node (node (lf 1106053) (lf 1080943082922737680) (lf 1106053) (lf 1106053)) (node (lf 1053937981860438154) (lf 1080976068271767606) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 62127843434513) (lf 127554087092284) (lf 62127843434513) (lf 62127843434513)) (lf 115457101795695841518534718)) (node (node (lf 11476885643) (lf 1008918473160097816) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959783715651726) (lf 950352989393338382) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6510288969) (lf 855780690384879664) (lf 6510288969) (lf 6510288969)) (lf 3547567)) (node (node (lf 88520417976457) (lf 918829986595848232) (lf 88520417976457) (lf 88520417976457)) (node (lf 1126004372998078618) (lf 6272631650169745866760) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 15638241477) (lf 918841536031588368)) (node (node (lf 10551960982613777399830) (lf 900814491930394668) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128107132035271) (lf 6272631653468280750094) (lf 128107132035271) (lf 128107132035271)) (lf 132507192090831) (lf 927851487487967304))) (node (node (node (lf 2483200005) (lf 7600977371862391160848) (lf 2483200005) (lf 2483200005)) (node (lf 11611234469) (lf 8265096210403906191418) (lf 11611234469) (lf 11611234469)) (node (lf 132505178595473) (lf 8781415881189735350308) (lf 132505178595473) (lf 132505178595473)) (lf 3227925)) (node (node (lf 1171471) (lf 900806791724859422) (lf 1171471) (lf 1171471)) (node (lf 11879702701) (lf 1004396186398179364) (lf 11879702701) (lf 11879702701)) (node (lf 1826971) (lf 1044949469739221052) (lf 1826971) (lf 1826971)) (lf 3359063)) (node (node (lf 1812111379) (lf 900822184887795752) (lf 1812111379) (lf 1812111379)) (node (lf 69823216672815) (lf 7674647250169005228040) (lf 69823216672815) (lf 69823216672815)) (lf 16577847527) (lf 107212987236382)) (node (node (lf 303139) (lf 1008901980485484590) (lf 303139) (lf 303139)) (node (lf 13893214411) (lf 738678309751390228) (lf 13893214411) (lf 13893214411)) (lf 7584211025) (lf 123158389571680))) (node (node (node (lf 4764852231) (lf 86869874556952) (lf 4764852231) (lf 4764852231)) (node (lf 61026049810471) (lf 8855365009061525962828) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135043605) (lf 1098968476816998436) (lf 64327135043605) (lf 64327135043605)) (lf 3195173)) (node (node (lf 113811198697607) (lf 86865042898974) (lf 113811198697607) (lf 113811198697607)) (node (lf 16241868979) (lf 950363986388828202) (lf 16241868979) (lf 16241868979)) (lf 1827023) (lf 3228003)) (node (node (lf 2080563219) (lf 1080980466318344232) (lf 2080563219) (lf 2080563219)) (node (lf 1614019) (lf 6272631652368769122316) (lf 1614019) (lf 1614019)) (lf 16175145189) (lf 13087260712)) (node (node (lf 125355869642884) (lf 954858786970566702) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027432077) (lf 1071938082557100052) (lf 14027432077) (lf 14027432077)) (lf 8255348851) (lf 711647914417700880))) (node (node (node (lf 79174032212100) (lf 95661001654296) (lf 79174032212100) (lf 79174032212100)) (node (lf 105015240155279) (lf 936823494854443016) (lf 105015240155279) (lf 105015240155279)) (node (lf 1827033) (lf 792726996932493354) (lf 1827033) (lf 1827033)) (lf 3178801)) (node (node (lf 44531361882121) (lf 8265096195010743402526) (lf 44531361882121) (lf 44531361882121)) (node (lf 11437512784544503578662) (lf 116012436029500) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1876163) (lf 3416479)) (node (node (lf 10671579275) (lf 1008900880973856812) (lf 10671579275) (lf 10671579275)) (node (lf 1630279) (lf 7010555458514021908492) (lf 1630279) (lf 1630279)) (lf 1925325) (lf 113262784528436)) (node (node (lf 26940786663433) (lf 1080976068271767604) (lf 26940786663433) (lf 26940786663433)) (node (lf 131405532684431) (lf 93469226270762) (lf 131405532684431) (lf 131405532684431)) (lf 16577896681) (lf 7600833256674315042832)))) (node (node (node (node (lf 1138823) (lf 1008885487811084304) (lf 1138823) (lf 1138823)) (node (lf 26941055131685) (lf 1008922871206674486) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 6272640672762163413028) (lf 62128917192781) (lf 62128917192781)) (lf 3252619)) (node (node (lf 9887652990688889487364) (lf 113258154016792) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941189365777) (lf 1004417075643023374) (lf 26941189365777) (lf 26941189365777)) (node (lf 1777877) (lf 1071953475719888944) (lf 1777877) (lf 1777877)) (lf 3342661)) (node (node (lf 114909770817677) (lf 1080959575597105192) (lf 114909770817677) (lf 114909770817677)) (node (lf 1423171021246464044) (lf 8560027915313891016712) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 1876133) (lf 107212987154456)) (node (node (lf 88521357582479) (lf 8265096202707324796972) (lf 88521357582479) (lf 88521357582479)) (node (lf 128107668906181) (lf 747675607495917582) (lf 128107668906181) (lf 128107668906181)) (lf 132507191861423) (lf 954875284275494988))) (node (node (node (lf 10000343173) (lf 8855364976076177129488) (lf 10000343173) (lf 10000343173)) (node (lf 11611185293) (lf 1008908579568877626) (lf 11611185293) (lf 11611185293)) (node (lf 8855446076609906966728) (lf 7674638258362913259556) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3408153)) (node (node (lf 43433863553039) (lf 774706000816341022) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879686289) (lf 122606552842276) (lf 11879686289) (lf 11879686289)) (lf 2056395) (lf 3490135)) (node (node (lf 12013723795) (lf 918844280247222312) (lf 12013723795) (lf 12013723795)) (node (lf 12819325103) (lf 1071931485487333384) (lf 12819325103) (lf 12819325103)) (lf 15503777959) (lf 107212987351070)) (node (node (lf 29140078370853) (lf 1008901980485500974) (lf 29140078370853) (lf 29140078370853)) (node (lf 8634004080183119200394) (lf 6493992585651732906004) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7584161841) (lf 79168327057424))) (node (node (node (lf 13355786375) (lf 116553870016536) (lf 13355786375) (lf 13355786375)) (node (lf 34637770711055) (lf 8855446073854818779212) (lf 34637770711055) (lf 34637770711055)) (node (lf 134704470204565) (lf 765703200144965670) (lf 134704470204565) (lf 134704470204565)) (lf 3326245)) (node (node (lf 7600842263877932630150) (lf 1080950779504132126) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538661834789) (lf 1004417077522071594) (lf 33538661834789) (lf 33538661834789)) (lf 123709958062288) (lf 3309929)) (node (node (lf 10671546503) (lf 131949851967528) (lf 10671546503) (lf 10671546503)) (node (lf 46734412161093) (lf 7010501415318493364236) (lf 46734412161093) (lf 46734412161093)) (lf 1080992019110461640) (lf 918841537910636588)) (node (node (lf 88859811120685952419553314) (lf 102258474139700) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 61028331806735) (lf 801730904363253796) (lf 61028331806735) (lf 61028331806735)) (lf 16846315699) (lf 837748699420753936))) (node (node (node (lf 109960827576454) (lf 123151745187864) (lf 109960827576454) (lf 109960827576454)) (node (lf 96218744414351) (lf 1044957718224109576) (lf 96218744414351) (lf 96218744414351)) (node (lf 2023635) (lf 8560081977201117233194) (lf 2023635) (lf 2023635)) (lf 3195187)) (node (node (lf 10035389090457605750796) (lf 94561624227880) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 34638710399027) (lf 1071979319612260414) (lf 34638710399027) (lf 34638710399027)) (lf 1990891) (lf 3473791)) (node (node (lf 10805797013) (lf 954857684640120876) (lf 10805797013) (lf 10805797013)) (node (lf 13490512007) (lf 801717703512834060) (lf 13490512007) (lf 13490512007)) (lf 1974445) (lf 112163272884278)) (node (node (lf 57727649128485) (lf 1008922871206674484) (lf 57727649128485) (lf 57727649128485)) (node (lf 8781650092566125265038) (lf 1044928582776586282) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2007257) (lf 783705503489703952))))) (node (node (node (node (node (lf 155653) (lf 79168461504528) (lf 155653) (lf 155653)) (node (lf 90068884532267570048622626) (lf 954865381221548086) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 62127843434573) (lf 936845490254381104) (lf 62127843434573) (lf 62127843434573)) (lf 2056435)) (node (node (lf 2885804043) (lf 8456159256) (lf 2885804043) (lf 2885804043)) (node (lf 105015105872015) (lf 950356287794053132) (lf 105015105872015) (lf 105015105872015)) (node (lf 1630359) (lf 936842186350624810) (lf 1630359) (lf 1630359)) (lf 3424567)) (node (node (lf 97316511015053) (lf 1008900880973791272) (lf 97316511015053) (lf 97316511015053)) (node (lf 32439015923739) (lf 639585917903945736) (lf 32439015923739) (lf 32439015923739)) (lf 7852597349) (lf 107212047581200)) (node (node (lf 87971266199692) (lf 7600896322462261133356) (lf 87971266199692) (lf 87971266199692)) (node (lf 57729796874309) (lf 1071933684510588940) (lf 57729796874309) (lf 57729796874309)) (lf 1957999) (lf 900827140340645946))) (node (node (node (lf 1597587) (lf 8855274904083629555728) (lf 1597587) (lf 1597587)) (node (lf 33538124898317) (lf 131949851967542) (lf 33538124898317) (lf 33538124898317)) (node (lf 62127843385361) (lf 6494019616045590200356) (lf 62127843385361) (lf 62127843385361)) (lf 3293449)) (node (node (lf 9731940485) (lf 123153758814232) (lf 9731940485) (lf 9731940485)) (node (lf 62125695672337) (lf 116009886548010) (lf 62125695672337) (lf 62125695672337)) (node (lf 761883) (lf 936846584397135922) (lf 761883) (lf 761883)) (lf 3375437)) (node (node (lf 6493974569610265067656) (lf 123151745187880) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 34638576148527) (lf 6494019600652427411464) (lf 34638576148527) (lf 34638576148527)) (lf 7449944167) (lf 113262784528408)) (node (node (lf 8191210140627843072142) (lf 1080958477025542188) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8560226109437932765320) (lf 855761998687207438) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1080995317913600174) (lf 1008919579315667022))) (node (node (node (lf 13221601413) (lf 8855446040869469945872) (lf 13221601413) (lf 13221601413)) (node (lf 61026184060971) (lf 8265069196502723313736) (lf 61026184060971) (lf 61026184060971)) (node (lf 8855446076609772716176) (lf 7010564478907416199204) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3359007)) (node (node (lf 87420906365063) (lf 8264916051025648255006) (lf 87420906365063) (lf 87420906365063)) (node (lf 1466419) (lf 950352991003951142) (lf 1466419) (lf 1466419)) (lf 6510321741) (lf 3318163)) (node (node (lf 10182981059645284720644) (lf 954875276826345512) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1564849) (lf 9002947931467330224136) (lf 1564849) (lf 1564849)) (lf 108807456308923179341512744) (lf 1008913529518686238)) (node (node (lf 88255274378863047984037892) (lf 7600896323561772761134) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12249052440094493458444) (lf 6567788569145960087572) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 16175194289) (lf 79173293113360))) (node (node (node (lf 13356032135) (lf 94561490010136) (lf 13356032135) (lf 13356032135)) (node (lf 97318524510375) (lf 1008922873220038740) (lf 97318524510375) (lf 97318524510375)) (node (lf 729159) (lf 9002803832771928522790) (lf 729159) (lf 729159)) (lf 3326247)) (node (node (lf 9346855575561) (lf 86869874753566) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987412501) (lf 116010288382000) (lf 64324987412501) (lf 64324987412501)) (lf 876647) (lf 3228021)) (node (node (lf 1261056275853262856) (lf 7822203208151649861676) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 117111747322053) (lf 747674507984289804) (lf 117111747322053) (lf 117111747322053)) (lf 1925323) (lf 107214061092910)) (node (node (lf 15436464295) (lf 1008908577555300404) (lf 15436464295) (lf 15436464295)) (node (lf 100949364644900102929465358) (lf 1098968479770247204) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2007283) (lf 1080943082922639376)))) (node (node (node (node (lf 155659) (lf 927820693310439440) (lf 155659) (lf 155659)) (node (lf 129204361715851) (lf 1080973869248479286) (lf 129204361715851) (lf 129204361715851)) (node (lf 44535523123217) (lf 1098976176351641650) (lf 44535523123217) (lf 44535523123217)) (lf 2048244)) (node (node (lf 13624254603) (lf 1080973869248479256) (lf 13624254603) (lf 13624254603)) (node (lf 7010555477762724118670) (lf 1004384090293698574) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6510288981) (lf 8560145027595900534826) (lf 6510288981) (lf 6510288981)) (lf 3244349)) (node (node (lf 114908697059465) (lf 95661135872040) (lf 114908697059465) (lf 114908697059465)) (node (lf 138001260109995) (lf 855771899257929736) (lf 138001260109995) (lf 138001260109995)) (lf 7852564517) (lf 107212047810576)) (node (node (lf 10738630796) (lf 837764097147093036) (lf 10738630796) (lf 10738630796)) (node (lf 99135164195684672269221896) (lf 87970460172302) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 110621361578709332567834670) (lf 1080971125435793466))) (node (node (node (lf 2483101701) (lf 8265042144118633463824) (lf 2483101701) (lf 2483101701)) (node (lf 33538124849165) (lf 8855355991966666555450) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912858316945) (lf 7231889378995314442276) (lf 114912858316945) (lf 114912858316945)) (lf 3293455)) (node (node (lf 13758472325) (lf 86864908582942) (lf 13758472325) (lf 13758472325)) (node (lf 11216124826914795126800) (lf 14161281084) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 104576584825608356753915930) (lf 936856480001851452) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3457359)) (node (node (lf 7674638256168252833928) (lf 123151745204264) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 69823216705583) (lf 792708305234821128) (lf 69823216705583) (lf 69823216705583)) (lf 16577798375) (lf 131948912074776)) (node (node (lf 10805829777) (lf 918829986595897390) (lf 10805829777) (lf 10805829777)) (node (lf 1663051) (lf 1071934784022216718) (lf 1663051) (lf 1663051)) (lf 7584211049) (lf 1080980471888609364))) (node (node (node (lf 1006706695) (lf 837756396002066456) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060943) (lf 8855446071655795523656) (lf 61026184060943) (lf 61026184060943)) (node (lf 1990867) (lf 936838887815741476) (lf 1990867) (lf 1990867)) (lf 3490079)) (node (node (lf 113811198713999) (lf 783713200205316126) (lf 113811198713999) (lf 113811198713999)) (node (lf 92487031301390908245950482) (lf 1004399485335765034) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1040479) (lf 3473761)) (node (node (lf 1237015) (lf 1008919572671741992) (lf 1237015) (lf 1237015)) (node (lf 12752126112) (lf 792721504743063564) (lf 12752126112) (lf 12752126112)) (lf 16175145191) (lf 107214061027368)) (node (node (lf 15302230181) (lf 7822338317239982850094) (lf 15302230181) (lf 15302230181)) (node (lf 13758980237) (lf 7010564470111323176980) (lf 13758980237) (lf 13758980237)) (lf 16174948529) (lf 7822131135164449013776))) (node (node (node (lf 40133852274697) (lf 1008900880973791256) (lf 40133852274697) (lf 40133852274697)) (node (lf 105015240155303) (lf 1004392885984198664) (lf 105015240155303) (lf 105015240155303)) (node (lf 974871) (lf 936839987327369254) (lf 974871) (lf 974871)) (lf 3260715)) (node (node (lf 44531361898505) (lf 7822338308443889827870) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987297813) (lf 1004417077924724784) (lf 64324987297813) (lf 64324987297813)) (lf 1892581) (lf 3449251)) (node (node (lf 1269907) (lf 94561624293420) (lf 1269907) (lf 1269907)) (node (lf 8412634141899923931268) (lf 7010528436916257636364) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16846250155) (lf 1008913530592428078)) (node (node (lf 26940786663461) (lf 1008916274136809524) (lf 26940786663461) (lf 26940786663461)) (node (lf 131405666967755) (lf 1071947981517602854) (lf 131405666967755) (lf 131405666967755)) (lf 8523800631) (lf 774698304369164304)))) (node (node (node (node (lf 1138821) (lf 79173293342736) (lf 1138821) (lf 1138821)) (node (lf 1053944578930204810) (lf 112158642372662) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 53331750395977) (lf 130852622024764) (lf 53331750395977) (lf 53331750395977)) (lf 8523751521)) (node (node (lf 13624500363) (lf 1080976068271767576) (lf 13624500363) (lf 13624500363)) (node (lf 8781505959783715618958) (lf 1004396184921784334) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510288921) (lf 882802288551755824) (lf 6510288921) (lf 6510288921)) (lf 3195205)) (node (node (lf 97316510998665) (lf 927837185984806952) (lf 97316510998665) (lf 97316510998665)) (node (lf 1126004372998013082) (lf 6493992579054663139336) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 15638241445) (lf 1008913528579162128)) (node (node (lf 10551960982613777399822) (lf 7600977387255553949740) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128106595147913) (lf 6493992582353198022670) (lf 128106595147913) (lf 128106595147913)) (lf 132507192090799) (lf 954873085252239432))) (node (node (node (lf 4630683653) (lf 8265060158517142978576) (lf 4630683653) (lf 4630683653)) (node (lf 11611234445) (lf 8855392020763685584954) (lf 11611234445) (lf 11611234445)) (node (lf 132505178579145) (lf 6567833613938326896676) (lf 132505178579145) (lf 132505178579145)) (lf 3277077)) (node (node (lf 17043571204107) (lf 1008893184392364062) (lf 17043571204107) (lf 17043571204107)) (node (lf 11879702673) (lf 950356289404665892) (lf 11879702673) (lf 11879702673)) (node (lf 1728715) (lf 1071971067906097212) (lf 1728715) (lf 1728715)) (lf 3408215)) (node (node (lf 3422724115) (lf 1008908577555300392) (lf 3422724115) (lf 3422724115)) (node (lf 69823216672799) (lf 882780298319200264) (lf 69823216672799) (lf 69823216672799)) (lf 16040911047) (lf 878296495940796446)) (node (node (lf 319523) (lf 1080959575597154350) (lf 319523) (lf 319523)) (node (lf 15772262603) (lf 801728704534691860) (lf 15772262603) (lf 15772262603)) (lf 7584210993) (lf 131954482593904))) (node (node (node (lf 9597689991) (lf 94560953106456) (lf 9597689991) (lf 9597689991)) (node (lf 34637770743823) (lf 8265096220299510841420) (lf 34637770743823) (lf 34637770743823)) (node (lf 102762974726248130400632900) (lf 8781505953182282924068) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3227941)) (node (node (lf 113811198828687) (lf 837756396002246686) (lf 113811198828687) (lf 113811198828687)) (node (lf 16241811602) (lf 1004407181917274154) (lf 16241811602) (lf 16241811602)) (lf 1826975) (lf 3178857)) (node (node (lf 2080563207) (lf 116556688949288) (lf 2080563207) (lf 2080563207)) (node (lf 1630403) (lf 6493992581253686394892) (lf 1630403) (lf 1630403)) (lf 132506789388489) (lf 107213926858796)) (node (node (lf 1368103) (lf 8855446057362144362542) (lf 1368103) (lf 1368103)) (node (lf 13758931085) (lf 1098959680723976212) (lf 13758931085) (lf 13758931085)) (lf 7852679219) (lf 783705503087001616))) (node (node (node (lf 900799099506311300) (lf 1008901980485435416) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131404458762415) (lf 950373879711924232) (lf 131404458762415) (lf 131404458762415)) (node (lf 1777863) (lf 7010555475006696325162) (lf 1777863) (lf 1777863)) (lf 3211569)) (node (node (lf 44533509398541) (lf 8855446048566051340318) (lf 44533509398541) (lf 44533509398541)) (node (lf 11437512784544503578646) (lf 122609505796156) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1925351) (lf 3359103)) (node (node (lf 12550660251) (lf 1080958476085526572) (lf 12550660251) (lf 12550660251)) (node (lf 5302198343) (lf 8560081960708442816524) (lf 5302198343) (lf 5302198343)) (lf 1925293) (lf 123158389325876)) (node (node (lf 57727649128487) (lf 1008919572671742004) (lf 57727649128487) (lf 57727649128487)) (node (lf 8781650092566125297862) (lf 855777398426681386) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2023669) (lf 8264916043329066860560)))) (node (node (node (node (lf 1204359) (lf 1080943082922754064) (lf 1204359) (lf 1204359)) (node (lf 33538393350187) (lf 1080980466318344246) (lf 33538393350187) (lf 33538393350187)) (node (lf 53331750395921) (lf 6494001601647080685604) (lf 53331750395921) (lf 53331750395921)) (lf 3318163)) (node (node (lf 9887797121270128132100) (lf 1008922871206674456) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 26941189333009) (lf 1071979316391034894) (lf 26941189333009) (lf 26941189333009)) (node (lf 1843417) (lf 1098975073886765104) (lf 1843417) (lf 1843417)) (lf 3375433)) (node (node (lf 114910844559501) (lf 95665967710248) (lf 114910844559501) (lf 114910844559501)) (node (lf 1423171021246464044) (lf 6494001586253917896712) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 16443547845) (lf 107213926793240)) (node (node (lf 105014031999119) (lf 8855392013067104190508) (lf 105014031999119) (lf 105014031999119)) (node (lf 128106595131529) (lf 765690006005432334) (lf 128106595131529) (lf 128106595131529)) (lf 131407143362735) (lf 1008918479804039244))) (node (node (node (lf 11074084997) (lf 927820696531877904) (lf 11074084997) (lf 11074084997)) (node (lf 792728653582860428) (lf 1080966173606936634) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8265082710607389065360) (lf 8560081973902582349860) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3424537)) (node (node (lf 43433863667727) (lf 774706000950558750) (lf 43433863667727) (lf 43433863667727)) (node (lf 16174686381) (lf 1004407181514620964) (lf 16174686381) (lf 16174686381)) (lf 1663131) (lf 3539287)) (node (node (lf 12013756563) (lf 927851479636181032) (lf 12013756563) (lf 12013756563)) (node (lf 12819325087) (lf 7674701293364533772296) (lf 12819325087) (lf 12819325087)) (lf 9076870068535266164902) (lf 878304192522305566)) (node (node (lf 55528894308389) (lf 1080959575597170734) (lf 55528894308389) (lf 55528894308389)) (node (lf 1679437) (lf 6567779561946705330196) (lf 1679437) (lf 1679437)) (lf 62129454063665) (lf 918813493921251344))) (node (node (node (lf 10134610055) (lf 123151745089560) (lf 10134610055) (lf 10134610055)) (node (lf 61027123585063) (lf 8855392031758801862734) (lf 61027123585063) (lf 61027123585063)) (node (lf 1098997070630109380) (lf 7010528451209908797478) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3162407)) (node (node (lf 7600842271574581174410) (lf 86869874737182) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 33538661834773) (lf 1044951123436044330) (lf 33538661834773) (lf 33538661834773)) (lf 123709958062240) (lf 3342697)) (node (node (lf 86871553228934) (lf 783720896652492844) (lf 86871553228934) (lf 86871553228934)) (node (lf 46734143692805) (lf 7674584201973245181964) (lf 46734143692805) (lf 46734143692805)) (lf 7449960523) (lf 1008913530458210348)) (node (node (lf 88859811084653856798556166) (lf 113254932594740) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 61028197556295) (lf 90170691387428) (lf 61028197556295) (lf 61028197556295)) (lf 9224480056519836713138) (lf 900799095143464976))) (node (node (node (lf 109960827576452) (lf 131948911951896) (lf 109960827576452) (lf 109960827576452)) (node (lf 131403384971431) (lf 1004380791624548364) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728663) (lf 8781442906086034505770) (lf 1728663) (lf 1728663)) (lf 3227955)) (node (node (lf 10035389090457605750792) (lf 837764092583575592) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 34638710399019) (lf 1004417079266902084) (lf 34638710399019) (lf 34638710399019)) (lf 1925315) (lf 3506559)) (node (node (lf 10805797005) (lf 1008900880973873196) (lf 10805797005) (lf 10805797005)) (node (lf 15503843527) (lf 855760899175579660) (lf 15503843527) (lf 15503843527)) (lf 1876173) (lf 113262784528438)) (node (node (lf 57727112224777) (lf 116556688949300) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092016033906830) (lf 1071950180540858410) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1908953) (lf 6862972500923845558288))))) (node (node (node (node (node (lf 548869) (lf 837748699420852240) (lf 548869) (lf 548869)) (node (lf 90068884478223274941366282) (lf 1008908577555300406) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535523155985) (lf 1071953479075741744) (lf 44535523155985) (lf 44535523155985)) (lf 2056427)) (node (node (lf 9597722763) (lf 1008908577555300376) (lf 9597722763) (lf 9597722763)) (node (lf 131404458746023) (lf 1004399483322499084) (lf 131404458746023) (lf 131404458746023)) (node (lf 2023575) (lf 1044928579018129450) (lf 2023575) (lf 2023575)) (lf 3506487)) (node (node (lf 114908697059469) (lf 1080958476085461032) (lf 114908697059469) (lf 114908697059469)) (node (lf 94905178124558541550665754) (lf 7674485120582419595272) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7047258181) (lf 878288798419763216)) (node (node (lf 10738679956) (lf 7822257251347178405932) (lf 10738679956) (lf 10738679956)) (node (lf 44535120437257) (lf 1098955282677465100) (lf 44535120437257) (lf 44535120437257)) (lf 69826572574799) (lf 918841538850160698))) (node (node (node (lf 873778601320824964) (lf 837748703984304144) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 33538393350181) (lf 8855337977568157040698) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192721) (lf 6567806592340562624548) (lf 62128917192721) (lf 62128917192721)) (lf 3178765)) (node (node (lf 11611021453) (lf 131949851967512) (lf 11611021453) (lf 11611021453)) (node (lf 11215841098488869093392) (lf 122606956314666) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 679963) (lf 1098976173398392882) (lf 679963) (lf 679963)) (lf 3391821)) (node (node (lf 7674638247921714299016) (lf 131948911951912) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 34638576148511) (lf 765686707470549000) (lf 34638576148511) (lf 34638576148511)) (lf 7047274535) (lf 116561319460888)) (node (node (lf 10805829777) (lf 95661135921198) (lf 10805829777) (lf 10805829777)) (node (lf 8560262138234951729288) (lf 882783596854083598) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1080995317645164718) (lf 1080977173353726030))) (node (node (node (lf 11074183301) (lf 1008885489824694288) (lf 11074183301) (lf 11074183301)) (node (lf 26941189316623) (lf 8855365006862502707272) (lf 26941189316623) (lf 26941189316623)) (node (lf 696403) (lf 9002812838871671652388) (lf 696403) (lf 696403)) (lf 3408159)) (node (node (lf 113809185431687) (lf 8855211861385427648542) (lf 113809185431687) (lf 113809185431687)) (node (lf 32439284441139) (lf 116009617293350) (lf 32439284441139) (lf 32439284441139)) (lf 6241820749) (lf 3375457)) (node (node (lf 14295408787) (lf 1008918473160097832) (lf 14295408787) (lf 14295408787)) (node (lf 1564833) (lf 639588116927201292) (lf 1564833) (lf 1564833)) (lf 13282128667113555558440) (lf 1080971123556745246)) (node (node (lf 88255274414891845003001860) (lf 8264979110216524578862) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12249052440094493409292) (lf 6494019607249497178132) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 132507192074449) (lf 711647908646338576))) (node (node (node (lf 1122313) (lf 94561624227864) (lf 1122313) (lf 1122313)) (node (lf 105015240155307) (lf 1080980467258097748) (lf 105015240155307) (lf 105015240155307)) (node (lf 729111) (lf 7010564480006927826982) (lf 729111) (lf 729111)) (lf 3162411)) (node (node (lf 26939175854093) (lf 7527109338470707314718) (lf 26939175854093) (lf 26939175854093)) (node (lf 33538661720085) (lf 122607358148656) (lf 33538661720085) (lf 33538661720085)) (lf 942183) (lf 3277173)) (node (node (lf 1269787) (lf 8264925065921484406828) (lf 1269787) (lf 1269787)) (node (lf 125908377215173) (lf 6494019602851450667020) (lf 125908377215173) (lf 125908377215173)) (lf 1925291) (lf 878304193596047406)) (node (node (lf 126455515504774) (lf 1080966172666970164) (lf 126455515504774) (lf 126455515504774)) (node (lf 100949364644900102929432590) (lf 765703206855852070) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16443662549) (lf 79173293244432)))) (node (node (node (node (lf 548883) (lf 954842291477315600) (lf 548883) (lf 548883)) (node (lf 837765199746654346) (lf 109959619084342) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 62128917192783) (lf 104464342564924) (lf 62128917192783) (lf 62128917192783)) (lf 8523800687)) (node (node (lf 11476787339) (lf 109959619084312) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651750) (lf 122606285078542) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5973385289) (lf 801737494722134064) (lf 5973385289) (lf 5973385289)) (lf 3244351)) (node (node (lf 97317584773263) (lf 837765192095219752) (lf 97317584773263) (lf 97317584773263)) (node (lf 855786745484361882) (lf 936836692550746120) (lf 855786745484361882) (lf 855786745484361882)) (lf 6778560549) (lf 107212047826960)) (node (node (lf 1302559) (lf 7527172396562072010796) (lf 1302559) (lf 1302559)) (node (lf 99135754527527676485861384) (lf 936836692953399310) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 110621361578709332567638062) (lf 107214866989114))) (node (node (node (lf 4630585349) (lf 8855337954478412857360) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292621) (lf 918836587021303866) (lf 97318390292621) (lf 97318390292621)) (node (lf 132505178595529) (lf 7674611236765148987428) (lf 132505178595529) (lf 132505178595529)) (lf 3457297)) (node (node (lf 13758734477) (lf 86865042800670) (lf 13758734477) (lf 13758734477)) (node (lf 11216124826914795094032) (lf 14966587452) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1827019) (lf 1044942872669356092) (lf 1827019) (lf 1827019)) (lf 3375445)) (node (node (lf 1204243) (lf 131948911968296) (lf 1204243) (lf 1204243)) (node (lf 69823216705567) (lf 7674638242969750470664) (lf 69823216705567) (lf 69823216705567)) (lf 15638257863) (lf 131954482479128)) (node (node (lf 1319057) (lf 927837185984856110) (lf 1319057) (lf 1319057)) (node (lf 5302231115) (lf 7674728318260832927758) (lf 5302231115) (lf 5302231115)) (lf 62129856913489) (lf 116561319805012))) (node (node (node (lf 2617319431) (lf 1008893184392282136) (lf 2617319431) (lf 2617319431)) (node (lf 34637770743847) (lf 1080973870188331080) (lf 34637770743847) (lf 34637770743847)) (node (lf 1728659) (lf 1044925280483246116) (lf 1728659) (lf 1728659)) (lf 3522847)) (node (node (lf 96217938911371) (lf 6862972508620426952734) (lf 96217938911371) (lf 96217938911371)) (node (lf 92487031319405306755432466) (lf 116009885728810) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 778271) (lf 3514795)) (node (node (lf 2080579607) (lf 1080977167783411752) (lf 2080579607) (lf 2080579607)) (node (lf 565315) (lf 87970325954572) (lf 565315) (lf 565315)) (lf 132506789404873) (lf 123158389325864)) (node (node (lf 125355869642884) (lf 8265096203806836424750) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027432133) (lf 9002812830075578630164) (lf 14027432133) (lf 14027432133)) (lf 1085498367650955440) (lf 8264852992934283558928))) (node (node (node (lf 40134926082057) (lf 1080958476085461016) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318524477583) (lf 950352988990685192) (lf 97318524477583) (lf 97318524477583)) (node (lf 103367511432038938879508502) (lf 1044926379994873894) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3309867)) (node (node (lf 44533509398543) (lf 8855355976573503766558) (lf 44533509398543) (lf 44533509398543)) (node (lf 34638307680295) (lf 1044957720908464176) (lf 34638307680295) (lf 34638307680295)) (lf 1925349) (lf 3187075)) (node (node (lf 1269899) (lf 918828887084269612) (lf 1269899) (lf 1269899)) (node (lf 8412670170696942895236) (lf 7674611223571009454092) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15772246187) (lf 1080971124630487086)) (node (node (lf 22542605918217) (lf 1080973869248479284) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405666967695) (lf 792727003643379754) (lf 131405666967695) (lf 131405666967695)) (lf 2023667) (lf 6862963493724590800912)))) (node (node (node (node (lf 1204357) (lf 837748699420868624) (lf 1204357) (lf 1204357)) (node (lf 1053944579064422538) (lf 1080977167783411766) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 62127843418185) (lf 134151156957244) (lf 62127843418185) (lf 62127843418185)) (lf 25770836080)) (node (node (lf 1155085) (lf 1008919572671741976) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 950356287928270862) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5973286937) (lf 936845484885508144) (lf 5973286937) (lf 5973286937)) (lf 3227973)) (node (node (lf 114908697043081) (lf 954858784151683112) (lf 114908697043081) (lf 114908697043081)) (node (lf 1126002723126591642) (lf 738665109706276872) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 2007269) (lf 1080971122617221136)) (node (node (lf 10551960982613777367054) (lf 8265069181109560524844) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 128107132035269) (lf 738668408241160206) (lf 128107132035269) (lf 128107132035269)) (lf 132507192058063) (lf 109964250038344))) (node (node (node (lf 4630814725) (lf 8855355968876922372112) (lf 4630814725) (lf 4630814725)) (node (lf 11879686309) (lf 954865384040333370) (lf 11879686309) (lf 11879686309)) (node (lf 132505178546321) (lf 792723698397610020) (lf 132505178546321) (lf 132505178546321)) (lf 3293461)) (node (node (lf 25840603766799) (lf 1080950779504033822) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174686383) (lf 1004399484933111844) (lf 16174686383) (lf 16174686383)) (node (lf 2056403) (lf 1071984262045827132) (lf 2056403) (lf 2056403)) (lf 3424599)) (node (node (lf 10134659219) (lf 1080966172666970152) (lf 10134659219) (lf 10134659219)) (node (lf 69823216607263) (lf 936823494652952584) (lf 69823216607263) (lf 69823216607263)) (lf 16040911015) (lf 878297595452440606)) (node (node (lf 352291) (lf 95665967759406) (lf 352291) (lf 352291)) (node (lf 13758980235) (lf 87970862825492) (lf 13758980235) (lf 13758980235)) (lf 62129856716849) (lf 79167521751056))) (node (node (node (lf 10134560903) (lf 109955994943512) (lf 10134560903) (lf 10134560903)) (node (lf 61027123585067) (lf 8855392030659290234956) (lf 61027123585067) (lf 61027123585067)) (node (lf 102762089264516544363790356) (lf 6494019617145101828134) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3260709)) (node (node (lf 6420178585566483398790) (lf 927828389891833886) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 133053390676114) (lf 950367284923760682) (lf 133053390676114) (lf 133053390676114)) (lf 1843297) (lf 3211625)) (node (node (lf 3691241495) (lf 1080987063388209192) (lf 3691241495) (lf 3691241495)) (node (lf 1663171) (lf 6567779557548658819084) (lf 1663171) (lf 1663171)) (lf 15638241481) (lf 107213926875180)) (node (node (lf 30239724216359) (lf 1008901982499110958) (lf 30239724216359) (lf 30239724216359)) (node (lf 936861435992506508) (lf 765702107344224292) (lf 936861435992506508) (lf 936861435992506508)) (lf 16443662515) (lf 79168327188496))) (node (node (node (lf 900799099506311300) (lf 1080959575597105176) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131403519221903) (lf 936823495659749384) (lf 131403519221903) (lf 131403519221903)) (node (lf 1777815) (lf 7231916403891613597738) (lf 1777815) (lf 1777815)) (lf 3244337)) (node (node (lf 44533509398537) (lf 1008893186406088734) (lf 44533509398537) (lf 44533509398537)) (node (lf 11437512784544503480342) (lf 130856044576828) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1990887) (lf 3383707)) (node (node (lf 12550627475) (lf 94566456131628) (lf 12550627475) (lf 12550627475)) (node (lf 13893181639) (lf 8781442889593360089100) (lf 13893181639) (lf 13893181639)) (lf 1974501) (lf 13087260724)) (node (node (lf 57727112241161) (lf 1080977167783411764) (lf 57727112241161) (lf 57727112241161)) (node (lf 8191291231262545068174) (lf 882798996190953514) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2023657) (lf 8855211853688846254096)))) (node (node (node (node (lf 1597575) (lf 79173293359120) (lf 1597575) (lf 1597575)) (node (lf 26941055131661) (lf 116556688949302) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843418129) (lf 747687702123823140) (lf 62127843418129) (lf 62127843418129)) (lf 3326211)) (node (node (lf 9731940491) (lf 1080980466318344216) (lf 9731940491) (lf 9731940491)) (node (lf 62125695688745) (lf 950352989795991572) (lf 62125695688745) (lf 62125695688745)) (node (lf 1777865) (lf 7674701315354766327856) (lf 1777865) (lf 1777865)) (lf 3424585)) (node (node (lf 97317584773257) (lf 102258474123304) (lf 97317584773257) (lf 97317584773257)) (node (lf 1423171021246464044) (lf 747672308961034248) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 16443547813) (lf 107214061027352)) (node (node (lf 8191075032088930599054) (lf 954857687458938924) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 128107132035209) (lf 7010528438015769264142) (lf 128107132035209) (lf 128107132035209)) (lf 1080995317913796814) (lf 1080976073842098252))) (node (node (node (lf 13221568645) (lf 8265096187314162008080) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 7600977402648716738632) (lf 1433647) (lf 1433647)) (node (lf 8855378520966094717072) (lf 8781442902787499622436) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3473689)) (node (node (lf 81605370723237347941498886) (lf 6862963501421172195358) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 132503030833297) (lf 950373881590972452) (lf 132503030833297) (lf 132503030833297)) (lf 2056347) (lf 3359067)) (node (node (lf 1220629) (lf 1008916274136809512) (lf 1220629) (lf 1220629)) (node (lf 12819226783) (lf 7674728314962298044424) (lf 12819226783) (lf 12819226783)) (lf 1908841) (lf 900827138461597726)) (node (node (lf 55528088969221) (lf 95665967775790) (lf 55528088969221) (lf 55528088969221)) (node (lf 42336231399437) (lf 738671706776043540) (lf 42336231399437) (lf 42336231399437)) (lf 7583965233) (lf 954842291477086224))) (node (node (node (lf 11208351879) (lf 131948911853592) (lf 11208351879) (lf 11208351879)) (node (lf 61026049777679) (lf 954876379156611150) (lf 61026049777679) (lf 61026049777679)) (node (lf 972894631594852500) (lf 6567833615037838524454) (lf 972894631594852500) (lf 972894631594852500)) (lf 3211559)) (node (node (lf 7600842271574581174406) (lf 837756396002263070) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 64325524299827) (lf 1071972721200316458) (lf 64325524299827) (lf 64325524299827)) (lf 843877) (lf 3162479)) (node (node (lf 10330573011789929414664) (lf 783720896786710572) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 97926681079912863791333380) (lf 8560027917512914272268) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7449960491) (lf 1080971124496269356)) (node (node (lf 88859811120685952352403462) (lf 123151745204276) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 61028197523471) (lf 936838893184614436) (lf 61028197523471) (lf 61028197523471)) (lf 2007157) (lf 918813493921382416))) (node (node (node (lf 1138699) (lf 8456142872) (lf 1138699) (lf 1138699)) (node (lf 105015105904783) (lf 950349690724188172) (lf 105015105904783) (lf 105015105904783)) (node (lf 1827015) (lf 801734196187250730) (lf 1827015) (lf 1827015)) (lf 3277107)) (node (node (lf 10035389090457605734408) (lf 900814488306286632) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 33539064487979) (lf 6493884492663606050824) (lf 33539064487979) (lf 33539064487979)) (lf 1990851) (lf 3539327)) (node (node (lf 10403094669) (lf 1080958476085542956) (lf 10403094669) (lf 10403094669)) (node (lf 13893165191) (lf 882782497342455820) (lf 13893165191) (lf 13893165191)) (lf 1876141) (lf 123158389325878)) (node (node (lf 57727649128457) (lf 1080987063388209204) (lf 57727649128457) (lf 57727649128457)) (node (lf 1712209) (lf 1098971778305130538) (lf 1712209) (lf 1712209)) (lf 135256306680024) (lf 8264925050528321617936))))) (node (node (node (node (node (lf 90119) (lf 900799095143563280) (lf 90119) (lf 90119)) (node (lf 90068884532267569981440010) (lf 1080966172666970166) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53331750412361) (lf 97867272781874) (lf 53331750412361) (lf 53331750412361)) (lf 2056379)) (node (node (lf 10403029131) (lf 1080966172666970136) (lf 10403029131) (lf 10403029131)) (node (lf 131403384938639) (lf 116007872462860) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002143725928598) (lf 1071950177185005610) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3391803)) (node (node (lf 88520417992841) (lf 94566456066088) (lf 88520417992841) (lf 88520417992841)) (node (lf 94905178124557991190806554) (lf 7674512142180183867400) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 7047258149) (lf 107212047712272)) (node (node (lf 10738679948) (lf 8264979109117012951084) (lf 10738679948) (lf 10738679948)) (node (lf 57729259970569) (lf 747685508603494414) (lf 57729259970569) (lf 57729259970569)) (lf 69826572574767) (lf 954870335869190202))) (node (node (node (lf 1089541) (lf 7527172381168909221904) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 900822188511789114) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858317001) (lf 765702100633337892) (lf 114912858317001) (lf 114912858317001)) (lf 3244301)) (node (node (lf 13758505101) (lf 774706000279437342) (lf 13758505101) (lf 13758505101)) (node (lf 11216124826914795126824) (lf 116010289201200) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 614427) (lf 936853181466918972) (lf 614427) (lf 614427)) (lf 3457357)) (node (node (lf 7674638256168252850316) (lf 8456142888) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 69823216705591) (lf 7010528434717234380808) (lf 69823216705591) (lf 69823216705591)) (lf 7449927719) (lf 123158389325848)) (node (node (lf 1319071) (lf 837765192095268910) (lf 1319071) (lf 1319071)) (node (lf 8560262142083443769480) (lf 936826793187835918) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1076488969238724782) (lf 113262784921678))) (node (node (node (lf 13221666949) (lf 1080943083862753296) (lf 13221666949) (lf 13221666949)) (node (lf 61026184060967) (lf 8855392028460266979400) (lf 61026184060967) (lf 61026184060967)) (node (lf 1745107) (lf 855774093315112996) (lf 1745107) (lf 1745107)) (lf 3440927)) (node (node (lf 96217938927759) (lf 774706005782396958) (lf 96217938927759) (lf 96217938927759)) (node (lf 92484965266054652776169490) (lf 122606687060006) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 794719) (lf 3408225)) (node (node (lf 14295408773) (lf 1080976068271767592) (lf 14295408773) (lf 14295408773)) (node (lf 12819243169) (lf 738678309214519308) (lf 12819243169) (lf 12819243169)) (lf 13282160193960348811304) (lf 107212987940894)) (node (node (lf 88255274414894044026257412) (lf 8855274920576303972398) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14027432139) (lf 6567833605142233874452) (lf 14027432139) (lf 14027432139)) (lf 16175145169) (lf 6346391609265000529936))) (node (node (node (lf 40133315338245) (lf 837764092583575576) (lf 40133315338245) (lf 40133315338245)) (node (lf 97318524510351) (lf 1080987064327864416) (lf 97318524510351) (lf 97318524510351)) (node (lf 974919) (lf 855775192826740774) (lf 974919) (lf 974919)) (lf 3195179)) (node (node (lf 44531361898509) (lf 8264979101420431556638) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325524299813) (lf 1004407182319927344) (lf 64325524299813) (lf 64325524299813)) (lf 942187) (lf 3309941)) (node (node (lf 3959676955) (lf 8855220876281263800364) (lf 3959676955) (lf 3959676955)) (node (lf 125908377247941) (lf 6567806579146423091212) (lf 125908377247941) (lf 125908377247941)) (lf 16846282987) (lf 900827139535339566)) (node (node (lf 15436406918) (lf 102263037575220) (lf 15436406918) (lf 15436406918)) (node (lf 100949364644899552838074382) (lf 792724804620124198) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2007269) (lf 6420241635954756255760)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008885487811067920) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053944579064430763) (lf 954875276826345526) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 53331750412305) (lf 114359947362364) (lf 53331750412305) (lf 53331750412305)) (lf 8523735103)) (node (node (lf 13624270987) (lf 954875276826345496) (lf 13624270987) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 1004392886386851854) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5973385241) (lf 9002812845468741419056) (lf 5973385241) (lf 5973385241)) (lf 3350935)) (node (node (lf 114909770817679) (lf 900815587817930792) (lf 114909770817679) (lf 114909770817679)) (node (lf 1126004372998078634) (lf 6125057697579801018376) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1908965) (lf 878304191582781456)) (node (node (lf 10551960965571011592206) (lf 8265042159511796252716) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128106595147973) (lf 1071944681774759950) (lf 128106595147973) (lf 128106595147973)) (lf 110621361578709332299202606) (lf 918844288233209928))) (node (node (node (lf 2483134469) (lf 900799098767605776) (lf 2483134469) (lf 2483134469)) (node (lf 11879686315) (lf 8855364999165921312826) (lf 11879686315) (lf 11879686315)) (node (lf 114912858284177) (lf 8560054952304818077732) (lf 114912858284177) (lf 114912858284177)) (lf 3522833)) (node (node (lf 7527046280383705464964) (lf 837756396002148382) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124826914660876304) (lf 950352990869733412) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 2056415) (lf 1071964470836232252) (lf 2056415) (lf 2056415)) (lf 3391829)) (node (node (lf 1543675923) (lf 8456159272) (lf 1543675923) (lf 1543675923)) (node (lf 34638307647519) (lf 8560081958509419560968) (lf 34638307647519) (lf 34638307647519)) (lf 15638257831) (lf 13087260696)) (node (node (lf 1843361) (lf 954858784151732270) (lf 1843361) (lf 1843361)) (node (lf 99740291179273090748661770) (lf 8781587005880947834894) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 62129856913457) (lf 1080987068958376032))) (node (node (node (lf 2617368583) (lf 1080950779503951896) (lf 2617368583) (lf 2617368583)) (node (lf 25841409253391) (lf 8265069198701746569292) (lf 25841409253391) (lf 25841409253391)) (node (lf 1744981) (lf 1071946878650122276) (lf 1744981) (lf 1744981)) (lf 3178789)) (node (node (lf 96217938911367) (lf 8264925058224903012382) (lf 96217938911367) (lf 96217938911367)) (node (lf 12483715218) (lf 122606955495466) (lf 12483715218) (lf 12483715218)) (lf 1843423) (lf 3539297)) (node (node (lf 3691192343) (lf 113258154016808) (lf 3691192343) (lf 3691192343)) (node (lf 614467) (lf 1044923083876270092) (lf 614467) (lf 614467)) (lf 15638257865) (lf 131954482479144)) (node (node (lf 15302172804) (lf 8855392014166615818286) (lf 15302172804) (lf 15302172804)) (node (lf 114912724033677) (lf 855765297222090772) (lf 114912724033677) (lf 114912724033677)) (lf 1990771) (lf 8855148803294062952464))) (node (node (node (lf 79791760605864921497911300) (lf 94566456066072) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 131403519221927) (lf 1004399483054063624) (lf 131403519221927) (lf 131403519221927)) (node (lf 1777875) (lf 1071947978161750054) (lf 1777875) (lf 1777875)) (lf 3457327)) (node (node (lf 26939175837705) (lf 918821193858514974) (lf 26939175837705) (lf 26939175837705)) (node (lf 11437260579116744491030) (lf 122608297689148) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1990885) (lf 3219847)) (node (node (lf 1532059) (lf 954857684640104492) (lf 1532059) (lf 1532059)) (node (lf 8412670172895966150788) (lf 792710504258076684) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1974507) (lf 107214061682734)) (node (node (lf 57727112241189) (lf 954875276826345524) (lf 57727112241189) (lf 57727112241189)) (node (lf 113813078204559) (lf 801734202898137130) (lf 113813078204559) (lf 113813078204559)) (lf 2023655) (lf 7379472327789397770256)))) (node (node (node (node (lf 1597573) (lf 954842291477331984) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 113258154016822) (lf 1417261) (lf 1417261)) (node (lf 44535388905489) (lf 1071961175657136190) (lf 44535388905489) (lf 44535388905489)) (lf 3187075)) (node (node (lf 42334217707533) (lf 1080977167783411736) (lf 42334217707533) (lf 42334217707533)) (node (lf 1450033) (lf 1004407180038225934) (lf 1450033) (lf 1450033)) (node (lf 14564368585) (lf 1044931877553012784) (lf 14564368585) (lf 14564368585)) (lf 3293509)) (node (node (lf 97317584773261) (lf 1008901980485435432) (lf 97317584773261) (lf 97317584773261)) (node (lf 33539064504365) (lf 7674584199774221926408) (lf 33539064504365) (lf 33539064504365)) (lf 1876165) (lf 107212048416784)) (node (node (lf 86441664369572064459407374) (lf 8855364991469339918380) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 114912455598217) (lf 7010501416418004992014) (lf 114912455598217) (lf 114912455598217)) (lf 132507192058031) (lf 927853686511222860))) (node (node (node (lf 9463472261) (lf 8265069165716397735952) (lf 9463472261) (lf 9463472261)) (node (lf 11879686285) (lf 8855446063959214129210) (lf 11879686285) (lf 11879686285)) (node (lf 132506252353681) (lf 7010555471708161441828) (lf 132506252353681) (lf 132506252353681)) (lf 3375385)) (node (node (lf 43432789811215) (lf 86869874638878) (lf 43432789811215) (lf 43432789811215)) (node (lf 132503030849681) (lf 116009483075620) (lf 132503030849681) (lf 132503030849681)) (lf 1728667) (lf 3473751)) (node (node (lf 12013707411) (lf 102263037575208) (lf 12013707411) (lf 12013707411)) (node (lf 11732696719070832541742) (lf 1044909887320457224) (lf 11732696719070832541742) (lf 11732696719070832541742)) (lf 16577781927) (lf 107212987334686)) (node (node (lf 1351717) (lf 837765192095285294) (lf 1351717) (lf 1351717)) (node (lf 13893197963) (lf 6272631656766815633428) (lf 13893197963) (lf 13893197963)) (lf 7584161873) (lf 774698303697911824))) (node (node (node (lf 11208302727) (lf 112155286634520) (lf 11208302727) (lf 11208302727)) (node (lf 61026049810447) (lf 954875279644983372) (lf 61026049810447) (lf 61026049810447)) (node (lf 102762974726248130400632852) (lf 6567806593440074252326) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3309861)) (node (node (lf 7600770206283894702214) (lf 1008893184392462366) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 133053390676114) (lf 950373881993625642) (lf 133053390676114) (lf 133053390676114)) (lf 12986944728738600517712) (lf 3228009)) (node (node (lf 10671546515) (lf 123153758814248) (lf 10671546515) (lf 10671546515)) (node (lf 1613893) (lf 738667308729532428) (lf 1613893) (lf 1613893)) (lf 16175145161) (lf 878304193461829676)) (node (node (lf 88858040197222780681601030) (lf 1080959576537169966) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 61028331806791) (lf 792723705108496420) (lf 61028331806791) (lf 61028331806791)) (lf 16577880243) (lf 79168461406224))) (node (node (node (lf 109960357789828) (lf 95665967710232) (lf 109960357789828) (lf 109960357789828)) (node (lf 105015105904807) (lf 1004417075240370184) (lf 105015105904807) (lf 105015105904807)) (node (lf 1728711) (lf 7674638261661448142890) (lf 1728711) (lf 1728711)) (lf 3162419)) (node (node (lf 10035389073414974177288) (lf 94561490010152) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1531963) (lf 1004417078864248894) (lf 1531963) (lf 1531963)) (lf 1892547) (lf 3441023)) (node (node (lf 12550627467) (lf 837764092583657516) (lf 12550627467) (lf 12550627467)) (node (lf 15503794375) (lf 9002803818478277361676) (lf 15503794375) (lf 15503794375)) (lf 1974477) (lf 107214866432054)) (node (node (lf 26940786647049) (lf 113258154016820) (lf 26940786647049) (lf 26940786647049)) (node (lf 8781650092566125297806) (lf 936842191719497770) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2007273) (lf 774698309201002512)))) (node (node (node (node (lf 1204363) (lf 7822257235954015617040) (lf 1204363) (lf 1204363)) (node (lf 33538124898341) (lf 1080987063388209206) (lf 33538124898341) (lf 33538124898341)) (node (lf 62128917192777) (lf 7010510435711887654948) (lf 62128917192777) (lf 62128917192777)) (lf 3547567)) (node (node (lf 11610988683) (lf 116556688949272) (lf 11610988683) (lf 11610988683)) (node (lf 62125695688721) (lf 116009483894820) (lf 62125695688721) (lf 62125695688721)) (node (lf 761931) (lf 7674728336952530599984) (lf 761931) (lf 761931)) (lf 3457353)) (node (node (lf 114909770817673) (lf 109955995041832) (lf 114909770817673) (lf 114909770817673)) (node (lf 173726931255340) (lf 7674593206973476683784) (lf 173726931255340) (lf 173726931255340)) (lf 15369543845) (lf 13086670872)) (node (node (lf 8191210140627843104918) (lf 8855446056262632734764) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8560262142083443769540) (lf 792711603769704462) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1080995317913796782) (lf 112163273293900))) (node (node (node (lf 10000375941) (lf 8855391997673941401616) (lf 10000375941) (lf 10000375941)) (node (lf 26941189349415) (lf 8265060189303468556360) (lf 26941189349415) (lf 26941189349415)) (node (lf 8855446076609906966672) (lf 9002803831672416895012) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3490073)) (node (node (lf 87420906365067) (lf 7527046288075924013086) (lf 87420906365067) (lf 87420906365067)) (node (lf 16174686353) (lf 1004417077119418404) (lf 16174686353) (lf 16174686353)) (lf 1126021966727823514) (lf 3391835)) (node (node (lf 46732801155093) (lf 1080973869248479272) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015911243935) (lf 8560226073697495678984) (lf 105015911243935) (lf 105015911243935)) (lf 13282160193960349040712) (lf 918841536971112478)) (node (node (lf 88253503491431971867082756) (lf 7379535394676855488558) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 51132458639373) (lf 9002749779680795328532) (lf 51132458639373) (lf 51132458639373)) (lf 16175194345) (lf 1008885487810838544))) (node (node (node (lf 13355835527) (lf 8456044568) (lf 13355835527) (lf 13355835527)) (node (lf 61027123585039) (lf 8855446074954330406990) (lf 61027123585039) (lf 61027123585039)) (node (lf 1098997070630109332) (lf 792724797909237798) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3227943)) (node (node (lf 7600842271574514024582) (lf 1008893184392478750) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 29140480991253) (lf 1071979318270083114) (lf 29140480991253) (lf 29140480991253)) (lf 876645) (lf 3285391)) (node (node (lf 1261056275853262868) (lf 6862972516317008347180) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 97926681115941660810297348) (lf 8781388846397831544844) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1958123) (lf 107213927465004)) (node (node (lf 127005338427527) (lf 131948911968308) (lf 127005338427527) (lf 127005338427527)) (node (lf 100949364644900102929465414) (lf 1044925284241702948) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1675403390463279156) (lf 927820693310341136))) (node (node (node (lf 1006739467) (lf 123151745204248) (lf 1006739467) (lf 1006739467)) (node (lf 131404458746027) (lf 1004392886252634124) (lf 131404458746027) (lf 131404458746027)) (node (lf 2023647) (lf 855777391849996330) (lf 2023647) (lf 2023647)) (lf 3359031)) (node (node (lf 79724190736521) (lf 918828887084204072) (lf 79724190736521) (lf 79724190736521)) (node (lf 33539064487963) (lf 630578718649188360) (lf 33539064487963) (lf 33539064487963)) (lf 1089999768121016514) (lf 3178881)) (node (node (lf 10805747853) (lf 94566456148012) (lf 10805747853) (lf 10805747853)) (node (lf 8486430125394151096454) (lf 936825693676208140) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1679533) (lf 131954482479158)) (node (node (lf 32438747504683) (lf 131949851967540) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535523156041) (lf 801737501433020464) (lf 44535523156041) (lf 44535523156041)) (lf 2056315) (lf 8855220860888101011472))))))
set_option maxRecDepth 524288 in
private def p19205 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x149c1de865b0dda193c69f807d1662012458b861994ea06022e7c565011208cc1094459812212fa1dfc565041d09c613985d100922c5c0d8823d04e208140418b0486df0224108430b847a098c0968b288303060459a41e58032079209dc55d027507065a08b05037f157412b8083040906060248b17036206fa03fc04f049e06c418581db09ba138c0e0807f03010c2e0d8865b0cba1bb4377864f0cce070426f8180837f35040df802716850806294859e8303020c127820482770944293861882630234185412f8a2a182a096c049162e087c0d8813104022d0404182751609026e27181dc80ff33f4327407d830201fc0b7807c80ff04b42ec82d280fb04b422c8049162e29cc53b813b077604bc0a08b3d1602143401a807d013601fa18ec6c30d2d026e0248b1704562cd203fc049162e06c404d86270dd2194c0e3831d166901f603e808100fe2ca4582822f0aca0c2e13382108277060422c813b045e0c2a18ec049162e0b9c1df82d2827729cc53b831d0aca04ec6728210827715940968459056a04ea18fc21f16690c7622c818106170d0c189413b8b0213bc169412d803e005409d8137025a2cd410b818108b2012458b8a7314ee08ac10f8b0116520c2c0a080af022e06120a0c3cb097d04b60248b17026e2c1c0188181027604b4011801505ee06c45398a77166a20a418f8b430a2a181c18e868b0dd2194c31881c702821434227836e863f012458b80310362142c69d81c6830311641a48049162e0b4416785cf0baa04b409d813716862c1c41481810a1600c418f861a8c672cd40248b1704562c0404485650c65114602781dc863f114459e8517002a0c7a319c22d0425175e1bc802486bf0d34228835e88b32cb40248b170c6607ac58f81f9167e14bc0f3806100c6006c5398a770bae0b4a098c55d1975009e28a8049162e009c01a8031005e2cf45838b0106a211640984d418362142c17381c09a7b0a041064633965a012458b8633059e0b4c2ea8b431a7e012458b850b05ee06c459a82e71a760702319cb2d00922c5c0d88015004604b409d8137160e00c469e82d109de17642ea8b430a160bac0e286550dbe18cc0248b1705d600c45398a770282113c228836f967a04bc1b74d3d80922c5c69e8d3f844a2cd269ec2f700922c5c583803103622cd441481bf1a77194c18cc6e90d160c6269cc1b10432080209cc13905a534de2fb8b3e8baf175c69ac5fb090d34ce2df85589a3f071c2858cdf8bee2d0a53ac2d9166929c603181e68dcf14e424346e3808e146a36bc049162e2cd441482d905ce2cc45a186c18baa32e234ac6750c831ba436b4619836a196c33281db000e08122f0c607062917462ae8b40879313e42cf424984920a9a1dfc5d51685066e0cd80d4877b06cc11e81d903b60bb40278b3b04fa2c121b0cd1305590c7e2278451167a050e1a8813187a60dba097c3c9097d01266908b3519be2d0c698802700822c040248b3d008a2c1c68f8a7514e20c7c2288509069a1a2c30c86310d2a1b8c0a0814306be0d842f0812f026212541df83bd0ba212ac36081630c3f187c320461b8bc2050430d86e69a6314640e74d2f86a20dba372c6df0dc934b602082390391337e66f82311a0134ae02e81e49a5302342d24d018a3a072a66fc51d03962ca428e8b3519be0bdc17e8b3119e600540e74cdf84722c0459a8b29036a147468f81cf002234045948d07165a08f466f824303ca14d45a04d2785fa2cd230bc61704093496376865a9a47146411881ca9a43085c6784d1f8a32073c00a8045166a2c1c17482db16862cc468ec5d505a5147e024851f039d346e30c865e9a33011428e81d086ff0d4c02f83f10a660dfa68bc5610ac612fa68ac2a71a27196c37686709a23007c1094d0f8a3a17540e8801505a534360208cf89a171974684c6ef0ccd341e11a8cf0866f183c19b4d058aca0842681c16f0621340604082230632080467e868899ff01040e846358aca084a30dc61b0c6933f6376866499f7011467cc51903a133de32e86ef0cf12c36580817f161933d666c81888c531b0c3144625892e117a30bc6650c2e1892679c5d505a933c628c81ca99df15b404982128c4b189404d4ced8ad20842674c1b5009e093c0ed40dd8dea190a06dc0db00320372414cb17166a0b94583440b9052102c674841507fe20e2414cced19d220b4201882899db33b45208405148933b620e8411147933ae0b5816f05a9102e211841708162942674c831106a10244134ce7809a14940ed4ce5812612fa671c4ff0b2a1602670c08d0aca08524b1c86112b604fc4b1469f8dc21a7a66fcb1f165a08fc59440c38186333a58cc1f303d62c6266ec4cf19b7126c26d4ccf82d206721ccc4d1199d0e3e1cc838f090d0ea60b8802487470ea423983a28a370d4422c851b06dd33660b5816d0049335e36385498de21aba2a3c54909ba151a1e0c3ad0781335626883750762109c1fa4cd38c0e33461048312999f0dd41fc45a58ad208522d1c5a509e6168a666c1631997190c37a863699930834108816f0ad615b425f430f8122084a186c30f097a0c32663c5710af613fa662c5730afa13fa0cfc173033d330e16282f29983053c09f8160997f05a40cf4cbd82aa0642043c087011612fa65dc1b504aa0bec1014cb9826e0b4a65bc1b10385) (ReplayFast.packedGroup 6 0x182c47d85770ade15d43018327058a23fc27f82f3098617bc2a5867f0bfa1bd424c849d0d5a240447e8445027e0d6422a43638c8e0bcc19bc6eb0d050c7e364831b8dd618ea18cc5ef061717b427f42ed8c0e182a166c6f50cfe0bca165c14f064a0b220eec4c702ce135c36286f5029a0ca40ee42038406190a164c493098e059c0de8190858f095c64c42ab888e117a139c36308b509c6053842b07620f52133c44708b5070609b82ce837b332c0af407b86f2121a03cc079002201ea0cfc5290a1e34ca099c907033e23ec13388a702ce0cb42f489010bba23dc0de81c10996075c4818853091611140a6813f032204cc22b42678bd224042ee819f11f623dc0de81c1088a134c0b48cdb030a240c09e848b08ae1abc378868111f20b142f5832710a6053c17941bd837a069c45341bd89960cb40de42038dea1b120dec1bd10a5077632181908187056406140bf82e202fc0ce4181891e11140c041bd888a123c0a6813f02be18dc31c86f50de2190c35781910946115a0cfc19f114e17a448084450bba075c481848b098223dc429814d0379075e267849b03ad076637a86f2833f069c30385e3067605cc269819f0622055c16941d7835e136a0e0c4c10381070e26784da8383337448141bd827e06020ddc2c50609060622b815f0d5e1bc431c41338d5e1bc4322412d8bc6179c27f407f8d9a192a03ec49309ad009e01a81c2801b09ec676400b80de196c3768620800b14e453840038bde1b9a000c049162e00345968d3f004e0034596823d00fa2cc40248b170362000436b8005163e000c59f81f90302193c37686650cee01fc166800b026634e40de8b0680ff1b5c0068b2d00922c5c0018b3f03f2060432886ef0ce6193c3768665000a2c7c013823d0362139c1018b2904f62d042d782a68007003459680010dae01fc59a8005163e009c11e807d1662012458b81b1025a2c1c0dd800306361a243768665040606f65948279160a039458640038362137c273800283771b5c59a8027063219ea096c6d700fe012458b81b10062347a03fc6d7166a009c69d40098d9a18fa002c00d165a012458b81eb00fa2cc40028b3b05da009c11e81b10302193c376865b0cee075c00482c68003009c0068b2d000a2cec11e807d1662012458b81b100fe2c140008b1f050e09e45a08b290aba080c33386ef0ce616cc155400185da07ac15286750dd204b4000407f801a2cb40028b3b047a01f45988049162e06c403f8b1f05da07ac02782a51a26075a03fc6d7004e00345968005167608f403e8b3100922c5c0d881bb168209ec59480831a7219a433386e90dde194c33d867300fe2d0c28585d30007071c00182cc837706c42d9860f055619d433886e90dda194c33d86dd0136071c00182cd09ce13942c5409b89ba137c2c5407f801a2cb411e8049162e0a940fc8d3680c7143c2c04027800a2cec03e8271166100360028b3b047a01f45988049162e06c40138b4305c2142c2e9800d05ee0c04594826704c609a45828b1f1682013c176852703ba196c32e86ed0dde193c33c82cb000618cc0e3400d80fa2cc40138b430ba6012458b850b05c208f40d88a7314ee06ec594807f163e09bc13681bd16822c1404182070cd21ba433d86d1059a003427485210a46079c59f806300c217d469a407f83762ca403e8b31004e2d0c2e98049162e0b840028b3b047a06c417682c90cfa1b7c330866b01362c1413a8b410aba149c03f409b8106013c04d8206837701f459880271686174c0248b1705c2001459d823d0362099c1318269160a2c7c5a082ed009e149c1648cf703b904b627084dd0362197c33d81d903760b22013c049162e04b401385071a6d04b60028b3b047a01f45988049162e06c427181bd163e0bb40e08b4104d209d45948b050602013c0ee865d0dde199c0968b34838301f4598800516760704138c2f91669070611e8049162e06c40de8b1f09c601f4598800516760bb42ae8b2904ce2c1402781dd0cba1bbc33c84e714ea0b220dec26304de17445944027804e06f45a0826f163e149469b41bd8a4634da09dc60f0b56162a013c027000a2cec11e807d1662012458b81b1166a0be409d821f1652099c1318269160a2c7c5a0804f05da077432f86e90d1a0cda09dc07d1662012458b82d9000a2cec17c823d0362071c32786ed0cb61994101830b16522c7c13382ed08a22c1203fc1dd000e081a002c049162e01fc594831f000901fe03f8049162e099413b8b2d03d62c7a002c07f00922c5c0d880050dd219a41388b2d03d62c7c14282830381001603f807d1662012458b86530da204ec0de826b04e62c7c5a081ef0aba149c59f8cdf03620b842e98005038d06f609d867b0ca601fc0248b17165a07e459f807d1662012458b81b10bee2d0c17085d3038e000c0de413b8cf601fc03e8b3100922c5c0d884e1037604ec5838133037b349c166413b80922c5c2858b430a1a2cf403f81bd09be08f40d880470a360eec1e98b010102185a03fc07d1662012458b81b100fe2c7c1358277050a0a0c5968b2916822c1410c81bf0cd21ba43298618800306c4329865f038600040eb407f966a0ef4594807d1662012458b82d9043e0ef45948049162e060403f864f160a1bb4144813b1681001600284e8877b01f45988049162e099413f8b2d1682)) (q (ReplayFast.packedGroup 6 0x18ec185498d84061bd2332c0690cc9155624e8557073d06060d785550301261618d815c830306b40d38907030221ac461814d134226644838995130e20a4323831b12e204fc0af4181835a069c0c0886d109221bc43283330bd60554598886710c625b64b688f8830306b40d38181118226744cd8979066617ac0a68b31130a25bc414896d858a0d8a0c0c1ad034e26540c08b0114ee22f40a785eb064e22e409f87e9858a057c37dc2f30c0b154431b44298b3210a41fb4181835a069c4ca86fb0fd213040c086030c091d6602b86828c0b15dc3ac83490c0a0ff420d84210b9a155c4c647598aea15dc302841b081e1d6435c89928303053430585770bba13043028181083604fc4b647e994e229cc3f687e9066604fc16446fb829a130422284c70fea268c4be89890bd61804199882902ce191432380dd00fe1a9435786c50df60eac1b886f50c220ff4207858307e6265a4cac2ed0bba2cc44ca88c496630bb42f1860702de15dc2b78b2d06220c5419c82110026007c044814903112cb665c82d30312007c00a80ae932b268c4be8b1f12e51fce19a89948deb130426b4555835e241c2aa86f510d626643f9898f12f601ac0d388c313422cb44c388290c8e0c6c3744b2986b232aa582c32f132b02d40ca4605960a04ca2aac49d120e1bd443589990fe6069c46189a112f6053426684450b5217ac1998b2d130e20a430086470c9201fc357862d0df60dc430885830b6216cc2c289951652182c25c860507f60fcc058842701f6160403285550a2e0e92596c2ed1653177458f89708deb184c43789070dea26745398a7712fe262c260842502ce0c9426b82030cdd1bd617685dd133a29cc260842509ae25d4363813f0de92c7e0a6813f02be060458cc637094603743264b178a2a2c362af84fe960f004c0508cf48b430a1c2d048f7816e23dc1f14b0580d201f418f814d1603069c45d4a77834e231a53ac0b701ed20a60b3882894e706b43fb4a71835a1faa483c90710d2124c4cc4907891e122c43547f3835a1fca482c069063d1a6634c86589207145c1b548fb91f6063a480c37507e50f7e05b8192819f0dcc1ef40c5818a0092066c0cd019e009247fc20309ad23f620d84d68a93146c36544578a92115a22ac4550a93152436384d691f711a41f048f9864a059c35648f7894e063a453c375087d214e2af8580859b0b141664829865a19ba3f7c14f02c11d26021836a8df3021405746f58a92115a03dc05b00f51bce33584be8de3021c05746ef86ea0fd205cc0b9175d1bb631d86eb8cd6182a374c14f02c51b8628b8d2e813b030c082809d01461b82373c0a303151b8635486df82ae009236ec3b107e51b6e25383e08daf05bc0c246d1877a0622366c56904250f7e1d683de8d870ec41fa46bf8bd2099a35ec375073d1aee28a85170bfa12041cf468b89921a2a35cc55f19c51a360d2868c8c7f17ac31f41dd8926077209dc52302751ace2478cc088b7131c22d40278a1a009a1aec1f1163108160fa8ce6832713340c941db8366076a0dac1b50409081e0da8206869b0d341ae41c78362071a1f0c4c907c1115e2228456832f13340cb418f899a063a0cac4cd03291846265861087cf13241f343e589920f921efc4c907bd0f8e26483e2838b06c40e246a18d9a1a82349c6ef0d25194637786508d4f1b84353462d8dc218b2357c6eb0d5d1a9637886b28d1f1bc435244ab8dea12aa1d7c68f075d1ade34786da8d331a3c34c462b8d8618aa311c6c30c451ad637686dc89571af425546b38d7e12aa236c6b708d91ac635d846c8d5f1ad423646a18d7211b230ec6b308d90ebe35083ae801f187400746ad82aa064626681908d57124c26bc4c709ad0c26184820f09f2083400f82d48273175409c4273892e09ca0dfc1b5037d030e26980c28d53134c667436986a20da21b6c35106d9176e22585da89b3133c26c4461888e118222ec44708b90ee61aa83b886d70d441b543f589a20fd21fbc4d107ed0fce26883f287f313441fc43fb89a20fea0d1c4d303451a762698cbe833b134c0ce41a189a6068234bc03d07a91a4605381868d1b134c061809d01fe00940ab8cce8d17063c25383e08d13006c0a4431f829e01f624984c702c60c7c03e42c9829a0b22343c49d0aae17f2341c03700e119fe08f80788cfb028c0a381828cf706140c38147028a19e604e80248a7b13441ba8486871b14f41c646778ba2191205fc4d3017d0e4e1c984868cdf13340a681908cd7181430184fe8cd31bac34e466789fe04b42f685fc89b715d426d466580da1fba22ac44508a9117e24c845e8cc3191c19b82f48cbf143c27f465b829a057a329c06902c5193626683331979192e266832f197918be348862e8c871bd4354463f866218ca22fc44708bd09ce22382728c7717bc2a585fc88bf17a422f463383aa0bd2318c42d0731189e370866e8c4b18dc0af4621876212fa30dc14d030118660b385d28c2f111c31245d385e60c1434085d18de21a1a229c44506b2114a2c5c037015d154637a867e8a731bd4358846c8a431be428dc6e10d5513a6035816289cf112c25f44e1813a061a26ec4dd09bf180c30544dd8aa2136e2b784fe88b7124421084d688a31a4432643bd897a182a099c85303ae240c24988f9029e241c2f588f702661d24309890505da) (ReplayFast.packedGroup 6 0x15542bb8407880e10042098790880f1e5c203878e8d8f130c20083ad0d8e1bd2353c6a70d9526364498b2f187607b4630455586a20d4c2aa474d8e9a1dae30984ff0ed6263401187750dae062c16a8d2d0ced263627f8351002e008c35f81488ed713fc0d381ad06a21dd43a387170e5e1afc0a6842509261eb437a813f0d920c6c0af4191931a06423a6c4ff0ed61dcc00b8023003a1c9c5e1878905aa1df41628c430f52052409f8349039e1d340f38aca98870d4435f4bc389fe0d4435f8bc29797181c5e3c16f097d2f0e00b80230292181c169816f03122bbe1888ae594e20c523b5c4ff0ee61dac27f8ae500460b543c48343002e073c3be87b1058a0d4400b8023064e328462186bf05ca05245e54ae58046181c1a182d31a051dae27f8017004600741698773039e1d340f3877d15ca1dac0ea829d18ba306c16c8c5e95cb1c9c3b98351002e008c35f87a9029204fc56582c50f122b3e19c834a95972f1c5dd81eb17851af621686bc957317a417645678a52159c27f4569811a15a46b04ab195962ae4567822515612ae610d8ab895972b9455a821f159529c60448a710672173a573c011003202ba0a1c0430a2e050a55dcabb15de08945734d7d9afa2afa2c9c5970b2613fa6c0c0b7116d207641283251039353e309882295f313442678d4e951f095c57c4a7b951e08ac53d4aa9811229c2102caa9155a089455041b3836608123acc1130eb129be02b807094d729ac5374d7f89e608426becaeb044a2bca67fcd350a812ae610c8ab89513144c67f4a858a5e078a53fcd7b150a2a241128a7e9af735ec55a8229157135ee113822b15c935e60b3866e9aef144c560c03b039929e62798580932708744c94a6b94d629e40fb8ac094d707e45354aed8a6a079a0efc4f703be0092537cab514de07ec5764d758a5e079a6b9c05700a60a3a546c0b7151935c6297805703cd29ae0fe8a6a9adf14d40f14adf814a061a563c05d03c12a6e55c8ae503d62b1a549c05703c122b645688b7065e24ba456c335066222b212fca9b1526097c56f4a9b84aa094c54d49c3809a270a6b6c3d119cd35ae2d785230a8535a6027825d1387149c0ed48cd89a2134c46689c3016e1fea6b3c08501ad2536207842512991bd624586f48cc71adc3314d2b80a6035a178c5351a550bbe178846b05dd359624e80769ac7023413c82108263159411781309a6f148c69b49938102264a69bc5071a6e00ba2d0c55f0a6a17041f685a0805f00bc65b49938aba090c15489930369358614082109ab70cf46ad4d5f814a062a6aec373080e0f826adc1ab19a1355e6ab8a41080e294251ec419147935662018409147d28f6206841f1479355e2008413148931e602a8b668d7f126435f439b8736144401e836c94eb101453a4c2f8a1e14542fe420388c611a426b820303212de601e851107360daa58dc5650a3208c42c04b0f857e3422449c89303f207cc0fe8b0e9127224c0fd81ef1635224e4498b1296ef30fc1158b7696e72dcc6428c4d0432325a5b9cb73043608946174b739876087c63c4b5d96ba31345c08227192d2d765bc8b73044a2d725bcc22b045230ea5b3c03900ed2d565aa8b7918fa08ac5b34b79843e08845bc4b55984a31041118b549aab3554625822116fd3556111821f16b52db66418b6d045630b26a9c1ef03e630d26a8c1af0385353e1e8843e9a9b31cc61b821f1921115e24584569a9718bc367498d891626326a4cb49043e2d1a48ec805054224726a3c32506462322449c1f518351eee3dd841b084a224a3ddc7c108321eea6a2c1a708b90f8e1f1849f893e135a6a1c1a706952c060b4867d01860ea2363cb010d8d35060b781869a7f05bc5968310876f0edc0124d3b892e0e9a69cc24104962fea5f5c24517d51b9e0a386e688bb05a40c343a999b219ea0d1cd1f034606840ac83a883071a7468f816908ea05640d0818308ba0214021802497c710845f1468d81461a3269bc5431a6b1adc32c4bd983560cec1a54bb385fa2fb25b4c173034119de33b8b6905be0b6c5ed46779766301c1728bd8860b19dc1824679814619e234cc699069934ce16885d91a4f17543054d13834e344a68fc1570d39344e0b481849a1306b41a54cf7835a1b5a676c54300de1b6631186d899cf0fb421f4ce385a60c4266fc6070621336e0ba82d28dbf056436f4cd1818e0682667c33d018e068a069c0d30341330627c8580976b01fc3424bb182d606125b4cbb505b22ec20dec155037a1ab25b2c63516a32d445b48cc118e208ac5b24b698432089c1128b68999715e42ba81d09983087c1108b6e96a32d4461a8b530446308a5a8ccc116a208a46134cc1843a086c5ab49b7826a056a344c0110d11232e66088cb066a0cac46e48cb91960cb44db4cc199820c9c19988cc99830cbc191833111d132fe4d989e503fe25ca65ec013003e052230dc4c10c3532ee19682c8982b05340de866e981710b42e64be380d601f25d7c3dd0c212d0e296852b090d2cfe1fa828907e52c0634783c294e729cc5804a778aee15e40574a7394e60b7453b4b3d829e057a580cc151602302a59dc6070d820c42598c60714e20c52580c2d917c529de1738bd894e7301c1708bda94e308cc682499b867233424cac03f0291264e68486728c770dd421683a6824b029c092430b8d0e))) (q (q (ReplayFast.packedGroup 6 0xe3609c85ff1112124c0a6878d084201ac1b38a350dea1b2418d815d027e279a1b3c45f093217a435f813d0c160d5c1b3815d0cd618f42f7869f071a17f22ffc1390c2617fc2bb88868bff184c09c814d09261b741398577146623dc36286f51416127c2c189fb08a21bf450383330bd618442ff860b0bba2c7c4f248f78c26037447b8a2f13f7335405881950666281a36ec493029a184c09c86dd0aee28944fd8a3300d61bd4364831b02ba04fc4f246dd8c2604e42bb878b144a27ec22f85e90d7e37140bf81470c160d9c51785710afe33e41e6866b13121e5c1bd820f0b361b72139c5e904e528060358a00949b10942108a4c943b10942608dbd126d282e212840f145d27ee21284211449226657b8b308dd3166c663468b86e60f821dbc40f0db504e60b784d5027215dc176857b157217742f185710afe0edc452889f10de1d340d687c3084a0a8c37a84570d9e04f43178189012a0f441e580f919ca02c46878898876f184c09c8577035a1f040b786070ae20bb4396812d0bde15fc4368ab9113a17744408333076e222c24e8a0a876f0ccc2f5815509821cb4210868b08b6064422b88970d8a12a409e84d1076203740ec8189097e065430880ab07a211340588583076d04e62bb89fb02de06b4176857b0ae215fc3748a1d157204e40c04ab58e9a1eca09cc49d0bc6177430384d516321d342f7837706920d141888cf115ee04e42438ab50c36210255ac4250546371c4a981b915692c662ee861b14c928764fd8577035a1ba42bf857102de0bb43098ab903021774303849d0c36286c3d58333025a17bc505c37706920d141888cf115ee04e455d84868dd315c417685dd14162ae458c86e9108e210420f8dc68dd31774249814d084201ac6e387ad143a04b43748dc517c618dc52e84a301ba0ec41bd8da3075e02c44e8859b07f52c664178a4d149210946e34a0b8bba124c0a686130bd2282c6e48b1f107e01ac58c4dc99036286c2108dc7827e115a505ca0b163e291a4c2c6c9027e261258cc6e916322f8a6e2c493029a01ac5f180b70946368a345c40f016e124422d83730d8a0f84321868a94c3103c5304dc39a6208ea6d9c023002e052257bc44d08960b4a4fdc1ad02de15dc17685dd0ae215fc57b8775102627fc4ba8ab9025a109415189fb0dea115c367813d0c5e062404a83cb07a2339407c89f70162343e1bd83f495ef181c2bf82ed02de184c408897315722bdc6d98313062a0d1c6878d1d16a22ac4226814095ef181c0b782ed0bc60ce418889df197234741998189089a0f2c1e884bf09a22bdc20789f491ef103c06e86430db6183c47b4dc199aa09d424f4dbf8ca6256218fc06d063d36f60a6863881ab0074010835301aa0fd236dc64301ba02dc0ca819308d21b6a6ddc14d032936e609e8d9e8aa7154c2a684fe9b6f0dec3354db587620fda50ac425081e2852672c40f19c918862688620885302c41d884289b6715945548211197a367a6d8c3d107960fca506c82911f22832501ca031052287236ac6930da923de20788f6920301ac000449f8762109c48043e18c92037428d86c5093e0f82130c32904c123ee20784c309ae1b1406e864311f523f626188fc9b5f128c26b4dad976a065247dc3ad016e23ea130c29903fe09821f1c64901ba146c36283e28c3704fc30d4dab812a048c09580b107fa0f826d4c1f11385369e1b983ff0715198602e81e68c67055419786328c970554197864b03aa1982361c42b0d8536960b786908d2f12ec34b8cd89b470534666818e9b43014c01241c5805607121dcc16707bd021e04383b8819f0ffc0674d9f82de06226cec56d0771339605b80f88baf0d4c2eb4cc999ca3322356c3ad19a1002e0d9804d00150d8e25d8188837b05340de86ad05b60d8a6cdc4bd0311366600181e6931b13dc1a984fb06aa26321b4c51706d1365e02281ce99c309f46704d95810a035209bc13705a9364e55880869b2307840f1806100052bbe0be84be9443181c577481d903a0cb41928a20903b28e41998a04902b207419683331029363e02980709b1b33cc33b4d8b8a2a145c23040c5811202ba060c0c10189362628f83a28a3b14740e74d879b0e0cb419a89c49b0f28e419489d49b0b021c53b4d83811a0a4a6afc1ad1abd35861948d789abb0ddc29d4a01940220a45064d59856a0d2a03ec06500f9355e0b4869d0342021463048a7874a229c1d14d5587ee0fec1ba84429983104c41644ef89de330269ec145028e00924cac185132a061a41bc16d013e061a201c41d0832100c41b4cd1888a131435247398e720092667c33f16d11bbe21786ee99430ef456f4c6182b204d4012409d8232027235dc50f0d7530ee51e8d56960b10346ac44578982115a1d7c15516090d3e1a783ae8d4f023469e41b18356333a013c1b1004d115624584c108a9030e0d280c2876f0fe41fb837d076d0f1620d83c50d4e1bd23c7c17309a61e3a610c3ad1ab92f0e0d2816919a12db60b48d5a965f0ef40c34b218932099a565c4d10f2126362cf83fa9127182c25e818486bb224c4c6835d184207dc59047979aaa2db231cc06900f90c0e25e81ad03090bfe2a884ab05ea0bcc17f830303da309a1ebc3ad099618dc31c81d90a721a3c30883d707851e461aa844917951e3e30384be87bf0cb41ef46cb87fa) (ReplayFast.packedGroup 6 0x6b434586bf0bd21b9c22f89df0a2e32840e081d114e5034e04f88e11102053451181d7143e124c06986531259034e0eb8a1f013e238444086370636037436488290ada281c50881390d15027e0d3809f0d3a056468f877f01a6206c33c8d4481a71dfc04f80f7034e24b40eb8a1f143613041a5869d029605a444080e10c72285420d80d3142202b416040f7834e060c2358d44813f075c50f8881103e284441e881b0ada1b3c317841b034e1dfc6898d45012a00fc1c6897d013e1b7c35480b101ee01a4496438d9a26351401f883d103e0cf44dd833b140e085c0ff80c5102e0e3241ec33d13760cec50381a7071602fc4be89df03fe0c5c1c6481f867a26ec19d8a07015a25f40ff81a71a8a02841068bf1102f0c5c4ef480d8656162430086108f9712741d347bd87da168a313c25b0c1e246a151c5050545149e293855d04a2189a0edc1db0cc61502395cbed1802087c5eb472988261bd2374caf71972176425f46dd95ee12fa22cccef0aca1164109408f811e036235dc087097d071628581c48a57075c4b2449b819e1244261849a871f14ac5a1838f09320db20cec11702060672345c68b0dad1a9e034848f199a35e234fc0a1030d1a4e19d82d68cdb10d42ab8d8906b9042601c81091b1d11ae01f846a8cbb19b465e865c8d1705bc30382ed0bc632e422d83108cbb19740b781d7107a2104309883f0c0e0bb42b785790bc632e418ac31108c20c52336c65d1082075c41e8613107e15dc0b782ed1b3e15e42f18153144119a619e8d588cbb207c32e87cb1082205c19281670f7a053c40682c50bd60bcc342807f0c991976420865d03ae20f232ec169034e184c41f8d13030e152665e803f14ed126e2a484d68353126c0d481c2892f0a9c33a8d1b1ad11186108833904250aae6c5846105560f4c24b87488c5b085c2c0430188ea018217ec2e9181a0be41808bf085d30be417e8bf280c300140f38061090d0b8e1718c0517d62e3a171c2e3049609745f342e39712091c5c342e1980207ac5f442df85c60b7c17082e705b22f32171c62d05d231441718c4085d30b6c1748c448c5b2eec5de82dd177d0b8616f8bc905c22f4a16fc2eb05ca0b7c652462b8032004c03841bf810606fc05ec0bd0c5619b2313c1db000e06d22ffc2ed0c0e2c3c0d68cf70d82116a2b6c4c308361aaa056c0ad1a89034e19e80d28ad717ac0aa8167062e180416285d28ab706943544521894e229c221451386ee0e92274c021002e02ba255c5610c15129e24e849b0885128600d801f01b103e66a580f88753075449140bf82d2134c1c5820d075202fc23d8cc8832f059c0aa8325032d11ae0bf8d56828f05a40d38d131a3e051a1a6c50503660d34349865c88d32f6c10c8bf088cb1194670823a88cb01146984463841e360c1094067881e019a22dc16f15ca3502213c3fd03210f9e18b82c5037231021f1c1691a8a1be40ce43e18a26073a1efc04f048a076a1d8c16903410bd62f582f4875315ac107438d834e2fc21c5c169034a2b7a1b3c41b11fe0eba0a3c9951a8a051c6ab4193832a064c234846b094e12a41f385210c210986362826086b70b9417382d91782318c3608c5c869f005400882d309ea079a151c387069909ce2b6821084c306540c984651b5d080e32483e30a36118c1f241bb893a1aea0c7c1ad1b49054e6758b2c828b1b9c1d440fd834a2c0207dc48f163d019e21284211489003e1c6800f0aee019c452842501fa09cc44f86f50d8a037407d40fd82ce223407d864501ba1744362845b0afe1284437887d11060c5c19281ba81f723e444140678aee003c1c68139029a124c033827301fa191c32480dd0636189c36280fb19aa127c2bf80b10d4e160c0c08261028a10946df4145884e127c66a86f514ca27441518dc10512327463b82fb192903ee07d842514c103ee06e86c50c9218b424986f514ca297405b83e30b6603ec034895281fb05340b388f9031e02c405b8cd5142d019e249814d0aee003c1c68139149a019c0a986470c92037418d862d0d8a1bd45248a650f5a01ac2ff815d14ba04f41d8857f03020a8c07d80fd016202d404a89d11b36182c2b885e3025a1ba40a24153949a019c47c8a010926053450189e1130a1bd20a2c37b07f5019e249845f027a019c323831b0cb5019e35f8351029a23e45068a0106cd003e1c681670272184c300832d0aee05140078067113a122c2608151112e335424f80b10b06064c22886fd0c2217ac4404151865a059c05b840f07bd019e0078139071a184c2bb8145065a1804414864708a20c6c37e8067093e160c30885eb14361a2c4ef40679052191c18d8067081e296c34589f480cf20a4323831b0926053419681670322019a059c54f0bf9019e0b1806912a1003e09c838d0c2615dc0a2832d0c02059c1dd84cd07c21cac394889d1116111424584c108421a7c22d820303221b14364846b02a6054406e81d9095619a430881930ab602cc1a7800f06b6019c1c543e18c26053424988290c8e0c6c27488290c8e0c6c523868b13d9051622f86bf04e604f40a282cf0afe0f3465d887b110221b44458317058a108465143df87be080c1f0469f8922059c2ff83de8d17124c09f865a8c7b12442ff446788ce18422ffc421016e1a2a1c6c1390bfe22241c68a270aee28ec1398a1d1469)) (q (ReplayFast.packedGroup 6 0xc8407e813d197a0704630820d01920dc44848871135e26ac4d6814f088a131424783ad1a8a02540b082ff0c49058619083d702c10dc618b82c5188231f45aa8219033a32320b8c33b067a03f448d89c91a2626d46a281c1062e0b140dc803f0392310207bc1ab09a6031c07b8d5b03620acc1b884b702e211d4242806109e614d4109829086e306ac06380f71ab60acc145829302e21b320d0c1730c0e0cec0d0831302622f621b3c5e90c150c2e0d286908607053c66140c98192156a177cda700ca0f0216cc39d0885030606083f684c302dc31e83b704c10a8e58b85cc83a7130c1b341bd805a0a8a0c1cc5f173e093c6384181889a111c25b899482670a146b741098072052207ec1d7061603f408488bb12d621944bf84930266196c31b80dd1052207c4bb4133827a04fc22f8978821303f418581d3021221bc3db861310da21bc4248333057e218c42486550e36060c2ff8b0f0bee179c2f185e910ce0d042c9886902ce109c2e64109861603f408488c712ea1514165881f1315042618580fd03a6184c084813282cb0ccc2f5814f0c020b140de41098bd6053c084833305b204f422f818119e2061430b8165097a25cc3a9896f0c160ad40c885750bee178c1fe85930b990b6619985eb029e124c26382cb0cb6305431b831b0c3e128c25284a901ba076436486b1032a1844355837101620f742c183fd07f21fc44c18997059b0ce45874109829e124c45c88c50f8e0b640848b0f02be22f419082cd0c6d0b6609e813f08be2302099c5eb029e124c09982d90c6e057c177813d0266117c0c08cf1030a185c0b2864b11710bbe09e845f12c50b660a780dd0aa20bbc31f87e712be17fc4b341d382660b640a783b10c6e0c6c06e85510d9215b40e983030c2618fc4b3857712c10c0e4b483af118d074e16c814f02660ec431b831b0d9215b406e855105de10a40e98975118e2ae417683031339074e19c813307620c6c364856d0c6e154430f814f0c2617ac31983330b0e074c17a4633917e15dc462458783b2037424984c7076e19bc0ca84a3094a12a405886390d6218441fe83710b060fe414982b5132d10a606e898b117a26043098333076e26240ca842913050bbe47c88c7117217ac2c342d9826621bc32a884910c6184c2f583330c6621b4430810912da219a084cab90302198a07ec30b0266042407e861305b22184436871b10ca218c41f81d510ce0b140d381471a2618ec1a181c10f6e0a6c62e8159958e07840ac86a885b304cc17782d9029e0ec4302866c85b304cc3aa895d12d620fc14d81a7028e344c1a18cf1180207045eb82d917fd0bbe309813305de1d544be87eb0c77030c0f084dc85df124c30981330bd6053c3368685066e002417786f70fce1fd441f8d130fda04f440687ef0fe20194332849d0aae18ea336c5eb0c7e256c41f895f0b0f0c9c66142ef8c260bbc06181e10b0e174e1a886bf1b66344a2c3c13309bb0afc6a28cf10d1a0d74191c54b0bee1372177c1ab029e17ac09989670eba25cc0ea83310c7e20fc19b89890dee030c0a38d13017e180416281e10686070462b86110486317207ec109026625fc4b4886f12ea075441f898b06460b1417781a70d0a00241d887f7018603f40f089a3107a0a741a186e5038231721d8c493029e194a07ec97510de1d7c4bf8133057e03f4061899d03c21acc032806d0cda2642084c5d30b0e0cf430981091786350c15a87f482130cf4084871b028d042619e813300d2069c1d88d431a26042458546ed80d21aca2e9c587107e0cf42e98757028d174e1938755028d161e19e875f028d14ae35f85e90a2e1bb2185c97b1342206c461830b064e20fc4c3430b9342206c461897b10d6053c2f589710eb6174c41f89870c020b140a382f3067a1a1419b852b00121bdc3088587133e0c2c0af483f8c0e0cec0b98ab9062606045b48131069520f668f82cf18c91fce0a7863f176a1fca40dc81b130e207e55c81810d15206e4bd833310d6053c2f5896d12e118ce3198bb5075d1b9636b8d1306811b660f18ac703c213dc00881a28cc70ad4567465590ca055442443e382d235141f1803f0309186620d89048c2f1b5c0c284bd02d63634305414b829606c22efc2c50c31125630385770bfe34fa0dec16703790d9626184d6861721ac24a8907131e1afc1b2856f0615174e09e813f08be2662185c86b0eb6122424a8907131e17a41854545827a04fc22f899c837b06f42e9420780960e1c03786d90a8d02f62af85c30b01020e041825707b202f410344e58a4a150c3318ce886bf00dc0898d8e806700cc1af405580aa01c20e2c50b070e07ec0e286550cb21b9435b85df09ca1512288c51100860dac30b8d2e80c7172403148178a4a076a3bfc77f17aa08ac5f8477f844608845ed472b9b2e062a374c21719f51a9e5fc8223182111a623486a70dd208a410e8bf08dd32d3410d8b488dcf085c67c46a788d21a9c5f646d58daa151a353cb4b04463002234cd2d0d4e1cac10d84688d4f34b45f68bd5044a2fc234ecd3d08bd19e636f848687830dcc1d68dab078111ae65c831082eb05d468e438d827e305207bc0c7199d034e0a686a6813f03dc50d809f11c2034c40d888103ae287c4ef81830607177430d4183835a328430584af097212f41818cfb0dd229ca07bc0d31036) (q (ReplayFast.packedGroup 6 0x1aac36280dd03b2027c199864d0bd6065425284a9175e14e205dc06500d6008c0af83b7031a033c05d873f0e761cf424887470b121cd41b286c50c86308405882b70672080a05dc15f004601ac03283b7080e0edc16a87830f2a02ec166876685ab13241b984910bfe1e143c683650d8a0374390814d161e0c843378777094a17ac29c40cf876e17fc067418d876e008c0af8583019e13ec27b82cd0b4d033e3c2878300e7124406786430319019603585d305aa007401080d700e61354011815f06a20d4c174843b093a155c1d2806505d20bdc1dc873a85ef0d4435f82f70773005c01084f10f2215e40e88a770b9629fc07e42f7881e1e143c386f50d9e18bc53a80970af21d5a174c3510d7e103c2aa82e9016e2eb454c87910f0a1e1c1ac878285d30d4439f873b07ca1cf41ac8afb0f210b560af807309aa13ec27e84f709e20b5405b83f885ab135421f801d0042035c0af8073081e008c27d84fd09ee13c454c874d0f221e2a165c49d074901ce388826100e61c52101c29309ee064e00e81e6817702ec2c483350406064a039c15f00461c3c20083510d7e197400b802105da177453b8db908ad01ae26a84fb09fa13dc27882e900d615dc214406b80d60b54174815f06aa1124010801d0f1e1e4406b871902722a32035c2d506aa11243c7801d05d2008406b815f05aa005c17b807307720b2c39e806b14d21e421dcc2e9002e007403982d502be103c26a81390e7a01ac2bb874702be13ec27b859d08821d142c28b4085ef0b5426a84fb09fa13dc27882f7077204e41fc43b985aa0bdc00e82e90042035c0af82cb071f135421342f788661552174c18f05ab008c27e84f109aa13ec27b85770e9a1e2a165ca8d0f21098627d84fd09ee13c43b54215864a05540c841ff990e31ec1128c3082a3320c63b82251859036614380d881bf30341748c088047008c0af81d701be07fc00b81510ee60e2c227814903ae1c9c2478d130e86059c196838c82a3057c0eb80df03fe057c06f8351002e008c35f8149042a1c9424584c102a2344c38c42158926037c011801706a21afc0a4815f081e180410a8d130e82059c19683b9029a02dc47d86db07ba1b1413042158926103c26081510596371c10a85dd0c150b2e6898736842b103c01182f709fa0b546e385dd1b3634b416f41ff85ee0d4400b84fd00461cbc3d8840f05aa1dd41c786bf1b8e05242ee82df0c1634b46cd40df81be1c5c06f81d70f620bdc00b84fd004613c416b87810ea2073c3ba81ff07ce1d7a0ffc72f035a357c052813d030e0b2c0b48746831b1b141b240df802e008c010801d01be06340ff870d0e722db43b141ff81be06340ff870500121c2410a82b51a85085606f818d03fe075c23341ff83ae13ec27e84f709e207fc2138b6d0e9a1db20ffc1ff05ee008c27e82d7002e13c42bc87370e62073c1f3873283ff0afc0048d42831b07fc0eb815f09f613f427b84f1042a06341e083db0f3615dc1eb43db898a0e2a1e0c5eb029a0cb40b3860109920e2c222848f1052191432384510d4a1abc37e83db0c2108560eb877d031b05341968167031a075c0af84fb09fa13dc27884930cde037436283650e9a09820ffc0df0e061c745b687190e3e0c9c0eb872702ce05541a883c10d7e064439240df88da13dc27d823d0b4e00840af801d0946037c0d68589094613ec17b8021047a08545fd8b8f03fe02ec69c873305723012251c1ab02d20d4401186bf132911b6381832b02be1c342f5880d0dee0cdc181870a88cf13ec27e84f709e210a63a68714884f13ec27e84f709e20fe63a6874487cb0d4435f874087bb114437e86490a361614196846707c90f5e3a687ae8783057c20686cb0e5909861a886bf04c21e741e0879884c30d4435f835504c20f5c2bb80a70f56109c1ea43d786a21afc38a865d07831b2c0c8426182be008400e80e1081e02dc130800f01ae1bd45c6879308661eaa1b2c40106c90ede21a8554871f0d4435f87ac87170d4435f87a882bf1dec0af81d70f45057e3d38c430ee21c8c3d0848b09aa04fc0a7815f06361b241c586130d961e920d0c1ab03410e2e3d086f50f450dc625a84af090d0bfe2b28d6281f303e426b41c98b1a138c2c74009834e0022061c5831aa90026004844709a612642f4845f0d7e0d44023860b0a2e12f433585ef0bfa0e3c2a786df0d3e240a004c1d703920cf400489d3139e122c19e81c913ae027c2f5833b138e0c84689813d136621d40a787e880130cf400489d1067a075c4ea80c310021094260848b067a26f426b86c90636344c43b813d1679002630981d701860cec19e8321137227143fe89cd0bd621cc4d889b906061a1400486ed122d0bbe28e85fc8393030c68981610a9235120b8c5771355058662181708187058419e81c9018626e2106c3ff06e6111426283590c3a14e4236868f0d36146c17741c9835633720b8c4990a5505860b080c38716030a0b0c33d137a184c04f876312160e2c31d4135962a07c460e40c381860cf407e84f1002e1d2c0e6833d06761d9401184fd0d260f9c3b040c382d206ac06180150cfa2652061c33d018607840b4833b0356134c0b0890d1a261a4433d81c91a8a26540c0868d026a06741ae8d170a1e13742c041619a2605a406181ab0cf61a440e481710c0217ac265833d0676) (ReplayFast.packedGroup 6 0xd4c1db8022878b183c5e8432b8b32008c2c941a38346361c467832b11e90f0626486ac8773091462c43b788620fd21d7c03b19f1068e6c388e6819b03340d142018abe16fc10043058c02059c196830510510e962a5812c85a30b4416784f91a210e863f187e50c261f821cac01b002a01c21a6c6130fc90c7649289270c26248a17ec613013d0b3627a83c885770aec3f184190fb90aee212841b128d037e06f82fd059a0bec5f741d399ba074c15881b705620aec18e833f92320cc648b861312350c760e9834305760c741988751028d0c7604f892b0c2624ba0e9c1d302d208dc0c341d383a60aec0eb88b51166184c45b41d385620ae415d81d70d160cfc18e81d31256245c42d87e112ae24cc1d785eb0c8e0cdc18141d38c26217c3f2891b125e124c0e9857f12910cfe04f885d124a25544ac89350653124c0b241b7915a06dc485431d924e184c66e89228603215c1ac885882ef08440b9820f02ee12fa17bc50703f632da178c4eb14f10bae0fa8251001500a62f185da801700a4005419b8932121a02dc05b03350ba624e83a085c7351c15e88d0859b0bf460342bd864a0ca44d241c7838e2c7215bc1fb17b5076e0278525048a076a154c92b058a24ca0e3c1c718d908ee11d828796a203f2124cb2b03ea325a0e3c1fb1839070e5658022836f246c19988a8823b112c22485650cbd03661418ac680df00ec0384027820e363a003c06f089a001c5578447004e01140a4406f800e34b45574031807634c2013c4b70311001e223844d000e009c0848a9c804f2a8c1a4800700de2a44018802715b60b8c0db8ac9047607e401b811105ee193c692809914de2b0a04cc52507bd01be00382e3036e2a8c1a482b70475012e01e86e08067141c0f785250a85009e00382e3042e111c1cd8ad5006a1434013804b153a17dc57082eb038e195c18e8033070201e2025c2f1000d009e0138aa3036e0b8c003811d0475009e15e8007800e0ba4564400794da00ac171821703ee0bdc32786590ca2349435b8673000e2b5c07a802715ba16d41b982a9158608f45428adb0a0e0e246b5402794da001c56b802b03ee0bdc32c86b705aa0cfc56d400794da001c180802705aa2b6a013ca6d000e0c0456d8381076e2b72003ca6d005607dc17b86570c460a5c0258a91000e2a04077806f009a2b0c04c85a115ba16cc124400794da07dc01582f70cae188c0258a91000e041406c8adb004e070c12485c519cd092656d8a6d04922b720e1c5a919ce0b32013c2e3042e009a06cc1f700560bdc32b862300962a4432c86b70c9e34942838d6b15ba0364561804d0a4a06cc037829f0a85001e53681c3069a0a1c56d8301000d026656482e3042e2a042d08add0b5e34da003ca6d03860a1c56d850715920d3401581f705ee196435b86570c46012c548800701322a0407787db021e2a8a04cc5b90a8614942918ac301b22b72003c1c314da0a1c223847708de0e940a1802b159207dc17b86570c4618a41718217150203bc037800701310a1e564802b03ee0bdc32b86230c9e34941dc804b15220a1c56e8373158614bc330428783ee00ac17b86570c46012c548834d063a0b8c10b85c507da033c561804d00de03840778aa3150205fc54e8395050e009e1dd83cf004e2b521cac39515aa00cc2fb8ae087730e041dc4249805607dc17b86510ce6193c69282e3042e0dcc1248ac315a20a0c54243b995920d341db82d515b90ede01581f705ee193c6928373158614bc1c7c50f0b8e15621b9c2471b510d3623784d8867f07dc2dd83890a8d0c062238381070e2b541e68368838711bc1a481c285ef0b8c10b8cb70a16141c57085f715b50b5629482d485e3111c226810883d30e1c0f442e385c60ba61a48aa285c72b24566822501f90b5622584490a1e2c32166c5b315b9012e02580e900dd0af60888aa2856f00dc224844d010a3682143c43d08162b5a139c4eb09da167a130c421084a2902106c48d08a5080e101841d083220aa101c827084a28fa0dac4d108ee0fbc25f40818aba094404089c31a1606d206cc085020a0fb402e80d8837f121418041a584ae06fa05fc1a5017d07a6016834c83b30c942b54027806a009a0d4c4c30c3106860108b068067142401940d586aa03520cac98d004506360498d9c82e7024c139415f89860f1206ac0d50045009e2868699004d052e021814307a634ec48140cf850e0bc205dc401107101ce3dd87bf11421074448406b850234a2032cbe91802091c609402383ae019403587430716113c011878902be008400e87910ee61c9c6d9813f19ee035c38980b7151501ae0d4802300ca134c3c8878880cb057c27d84f700d6019405d80cf00e6052c0c681730b4e05cc27b801d03d206942618401076e1e5424881730ede13ec010849b09ae1b143218c210162095c12e82e317ca0af4108418d89aa13ec27e84f709e22ad20a5c0230f1901ce0af806b00ca02ec0678023031a1354264835109f613f427b84f10e9a1e2c1db82bf03561afc3c18787092201cc2c4860d0eca052c106418d80ca068405d4173867e2f0a067c79f00461e140b9815f09f613dc6ad85a70ed216240b981ab0676356c60b876906621de205dc06b09aa13ec27e84f709e202ec067874d0f39033e05d815f071e09843d9872d0802130c2648493029a))))) (q (q (q (ReplayFast.packedGroup 6 0x33f429344c586e6091c68a449781d22c22121c52f0bf6125a103c207048609045d541f783ee2c540fe8c4c83ef07e40fb8b36826b04d40fb81eb163912a60888c008497091c1258b98894b03d40748ba6894705ec25f4177877e181c0bb436f82260b041af8343052908b6116836e85b3171c16c44198832098620d8260817702ec41a449b8a3208d4560441989361064660449b906a107c41344978bea0182246c1a70cd1122e10b80ae88f700dc6c74415960a290c20a8a4e88db10544194467894e14f21d9c3b319de118419a445b989e2e0c1108c8685370a7c14d895488af304c1288bf088a7041c14942f79656038c5cf40f7867a03da0dfc47b037d00ae01582f6805317b401441a180320682192c3250bbd0f8e0d383e2871b123c1c64451848a125a224c60708b510f62eb83a6886f11a407e417586a60d540ba443588422402219c4990bf9104e1868cdb06250c7e209831e87cf0fd401143cf8a9617321e6c557093a1af2151c557093a1a1c1d385cd0bc614cc15143c98b122e821e1c21100260732163cb9f058e31c21d4c3a913b9030e05880c2875b17ac181433b9aaa10fa19ac4b909760c42180c3fb05f712e430542f58afe03f20bac3fb004504ce447817511d6283c689813d026627ba0dac237058104ce0a78a57026628a419385eb03ae294c24987e882eb075c52981331452295c44788290c8e0c6c0a6849302ea2954019865d0ca6250a0bac1d714a6184c52b41338f320bd452b81d714a604cc0da865d03ae294c0ba8a570cc6250c4e58335016a223c249814d00d233346dd42f591d607fe19d8146836b075c5298a57006604ca0bac1a711d605d44e58a0f14ae06b4447865d0fe6250a0bac33902de334c303816f035a0bb418885e302a505461048339061a181c305817519a504ce3098a54811f0c0442a405f80be11dc25f81b5011d04a60948133044a089c5c2413396ee326a094cc51187e08a45b040999246247c209892081070544041821f03fd020e17d8c4a806715e4019404d958e2a4c0914033879234340194035835a04a2019c035006606b415f8bd6806b00cc04182bf07ce0f2407e8b730b52038404c80350222045407f834b0b9a2e4409983cf03e60914026403581320afc1f38083079203f45b980330b520384588803505ea09145c8810117a90bd60fe83ac806b020c15f83e7079203f45b9809900662c440fe85770aea00d41e7800505ea17340a581331ade0e8c07b83cd18510bd604a82bf07fa10dc21a843102320d2c19082f481330afc1f380830aee0f2407e8b730aea00cc01a85a901c2086c04c8b1503fa0f0c1e7843302322f6a219c005057e17340998d6f029603dc62383a3079b250421e8928878707f411f83ad86c206ca04cc2bf16e616a40708111022a03fc1a585cd08662e5409983cf1aa601361b08098806b0e043a48035043631241c183871896045458a403598560e0c1c38151022a2c42019c3e7057e020c1e480fd0aea2dcc2bb83ad044a086401983810e9232041c1838702a20454592403381060f2407e83ad0432089415f83e716e616a401a84350b9a00cc1e6800502660d2c088814b074500ce0fc850701c200cc3698d2501322e6c07f8b250056013201ac083057e0f9c1e480fd16e60eb40fc8219044a141c2ba85770b5203843a48c81006a0f0c2e68449079a01340198b250da603fc69280991735112649481331ade03dc63f8941087b0ccc45843c382322fc21d6c083057e0f9c1e480fd16e6141c2ba80950aee16a4070844908a210f4015845307fa10dc21a843102321d241a58321075a0e1c02682f4875b324c10f8c7485eb24f449d8855127224a41d684c3029e0f0c351855105ea2502229c2bf07ce020c1e480fd08a210f40158b730892141c2ba85770b5203842e68453009a0f340998b0e88a70e041c483870e92327a026c04d0a4a33b2228c3e7057e2dcc22485750aee16a4088811501fe0d2c2e68133079a2fb4283821f173e07fc272838107061d246494449857e07bc0fd83cd087a044408a8a9306960a142e6443d9656087c59141db8a06076a219cb95186a090461342e5843e08941728bc487930f9c15f828799e20a1a103cc8704962e6a016c02d040d0ede1aa83b6855b1a541564083857e171c04181ad0791109e1b98c58879335dc544812a81070f9c15f8083050d0bee0a8821b187107fe64182191929020e15f83e701fa16fc041840703560404088834505222a1417d81ff18be324459581ed036d0bee61a8c1d162a0bec62340838b8e16fc07e83e7057e03841e4842703560404088834505222a141e78083043630a458882fb83e206da041cc23186e0bec04144278b7e03f41e482bf07ce109a1e4c2bf07ce087c1128bed020204441a28291150a0f22214c407084e087c1128bec884f2f5c205c21b17a9101e5ed8bf1043230021f9c35306aa0fcc01143f9903a237c473832711e90f9e0d683e687df0224109404b8f96012c1cf43e7857e0d2c2bc856f14e20f7e2308091030d0f765bd8b71044a2d621edc08908c10836262820c87af180c2f2860a879f306460d821b18390f361e68c590432317a1e6c225043e3152041cb93184630f461c8c1b009e157404143c9844a087c63d8b2318aa31cc0f6862683ff086463f81ff18b22c940f88626876f) (ReplayFast.packedGroup 6 0xefc132c5f705d9096e0008565045e07b4159822d077e05cc6828ab907aa004c1b641ed826236d411782c103da09940f983a115e232cc5d38ca703ca183c2e783cb129e1e3c6c040f5848a03d2095c1ad025503d662f8c9904b63242078c28f01e2325407a8b3481e303c40798b2a854b173c5548a710cc60404149428f96de03d457f42398aca29c4230808d01d1020614782ae8003000401882a5000234b411c8cf10a3e085c11a857f03e201240708081051e0bac5b740498a4201241d041b38bda15b418c4081836607c462f8c7119322cac0408b6e854b095400041fd80760bba0f8c1f103fa317a11cc2a5000208e428c8d970bee1b42157cc990b56325a147c5b30b7232d20d9c1fd03660a3a0fec1f103f90a9e2648b82847f146411f41fd83fa2c7211fcd2d049506ce15782a70cea346c1988c6f190e32d411f81b285d7317c6388c991656325c24b82ea8663264c213404980922cac5b780f119290a966788000851f2dbc1b08b6284ab15e46784247814a101c07e41e98b6e16c465a412f83d232c2063c4c70a7501d619d8075097204ba045c5e309bd01d62c085630675016e29d812c800301d4045823b00b6091c0008457067d0006123805b01c2022c11d8075047a0a3c14680c7020a040407f833904aa300415286751a360ca40008c6b06e632ca194c5bd12aa22d44ac809f126a2494194885c84ab020c60085bd116a256404f893503b22492123c03300b7022c11d807506be0cc419f818304aa1474042805b048e0e8414c829b053e03f43a7857f0ae615f415d83190a7210fc2338442848f2b141238af48663022c11d8075051a0cc41a2836f1ae61a0a1b7c36f182616cc6004383956e2b8c10c800686bf15e403a808b04760d7c04a8383122e1f4c0b08577122a24440af86c70ace0d644898631121d0e0e0c185770acd0d7e2bc835e86df085c6098b0917d21314600435f81160a34198c0fd052b0d14234408b80ea022c15f82b30aaa0cfa045c07501160e0c198823705820d7c14a81f3068e0dbc1e88c0e870701d404584dd0663160c1608383068609541984583856203f42b0c34909b115366268b8104423212273cc4718fe08845bd44dd811608dc16084e706860a5404284dd07a22b9c27485210d3a050a292c3d10a41139e04582370a1e13741e88581094b158425244dd80ea022c11b82c103e60d361a48c0e83e707cc4aa87e108221074211894b128a370449e41f383e610941a641f385761f8c4a684211b8224fa045c075056a0d241a18c13181a189c5f4407580ea08ec09a808b00ea08ec09a803703f22a6c29281f3158a07ac55b44d98efe2d3203ac07504a50b8601c84dc80eb01d41a484d880eb01d4170436f846e2b9c34142e1846e0dbc0f6408b82220b845ed40758aee15bc2bc80330aea160c11d8a9b026a07e42748ae7006e336403a8a770a9a154c045866b09cd160e2e482528a4b07e409a8a9b15c607ca22bc1830202115a28ecc5f18e2094464c43a58a960e9437541f983f2317c6a98c96826b147409a8c5e8a3704b437544d98bee2cba252c5f70c150bde17b8b08858f0f840088d74840f081c16341f783ee30d459581fb192d125e6498387192d09062528497165507961208524801b14d40f2800c85df359417742498692092215bc2b716110bde5c580eb181d0ade15b8c1081d303a417b436189b20d8457f83731705125e28d8c948727125c60041bd870e1b540de425d84ba205a124cb4d01c62e2a120c24116fe038c5d3424181e203ac5a241838482060a0f9c5f50bf601541c9807883e309240f981f1166d147609a851d186915b63a6874e84a70d24129424d849a0cfa2b5c34319c5135e25384d70a410e0e0e98383123107b61a48be9161207b45ed453998d6320c1288cb28407108c1014383868e0952127c383049d149659a8aff01ce2c0a1c2c53918d5093e1c48b32849b0934127438387060e1459b4259968a2e645d4802f172900ae017852500562bfa0fac1f517d1094e5ed8be903de3042126c253173209345cd425384b2094c62c424f9746319c1278c7e8acf2b9c0428d95015e00fc689455b996a321412b8ba88aab09541a384568a0f014c01c807083eb2d345ed802f8a4a141c2a08d35005d071e0fa81c68a9307840f180191afd07d62a481ef03ea2c52015c50703f633fc0154551964a2ce412b8b028a93313459b81ed18d9066e223819a88af115c5f442558a920954637824d190d152663f8ca904a2319a12ac25b04aa316221dc3fb059610ea2a2c37b0875150e6358b1d01d62e6229cccb304ba2e9a295c6030a1e159a293c23d04f6317c6a98526805b00b45954527809e205a28ec1ed16550bde17b8b6e8a3703ac5cf450d8032004c03b404981ea01220fcc1f903d607cc62641f9983a07e4636450b835a048a284c4d30cf10ee636f86a8810f021c251424184822e6c11f8b98848309041dc40f581ea03bc5bf44a5894a2cd40768b02892f125c5c544e5983a2e5462681db18a1138e1c38c92864b055419244dd8d1201c226ccb83048e2d8a26bc6e30bf9092e0d6872a848b092c63782451755132e046827d00b5012657f80f3009103a60748aff01ca2c0a074c0e901de2d12264c0ef167107f60fe81f118d9131e23985fc854f2c9459c8b1d047e0a9c33a86711a36)) (q (ReplayFast.packedGroup 6 0x80442983a101d20e4c1198345051503ce28782d901cd02be057813101e604340818d070572136407e40f3800200ac2af80af04ea167c2d1837b0f7a03cc1608d07021e071c1a481d2821f01e46c7849d007a0e7a057c02b0002157c05782b90566168c2cf837b0d860bc2057c02b01e6341c12980af045e0d0c158824c815f02bc01580011a0e03f416082690ac1042e5928221162902be01580f31a0e094c1d08237058207cc0578001046e0b0411e810b017a145c290834c82170eec1e983d119562cd40978542815f18ac11b8037015e0f4c1e880ec81e700ac000855f0a1e0804294819f0b3a370415880bc81cf019428d405b83f21464027402b8af200aa013c05b01e6009a027c1f903e200ee01d81ce8057013c1d7802a80fb2d745a881f900fa04a40f685030a4e2e7a015c0010b8603f4073811d14fe2d442ba85c10ad201942af802b01e9041e1a58a71080d03b603c8683093a01641cf40e7809e00dc019862b14ed002e0f88c5f16de325c0058b2a809f095400085bf0b8607c407e85c10abe15d42bb8033009e2d7407887070fba058418c865d05460da43ed824f1651013e0198577000216fc2e181f101fa1704274804f0ace2aa40c18083122e244420d87d2805f2df46348c49005e32b2072c5190a3501f60fc81db16b901de10c8c8080cb0d4c1aa83e680b703b45a240538222101a027c5750abe00ae2cb851a804f2e7c0738c94800300046918001009e08cc10b805300ee07e404080270aca1d3c4aa857f00b6249442e809f029e03940158065020e042a032c053004e01dc040804f042e000411981f912aa15fc2b2874f10ba027c0a7802b00b62494072812b021e0192015c1f9128e130c3f182bb00fa00aa072c1f90102256410b825903320734072824507420cfc0d88209116a24d4162830482430a4c1a2812081eb15940bb404f80a601dc0fc8027000215940c6804f011a0a3c230834b021e0404095404f80a601dc0fc818d004e00042b280810e9e022c07e81f5009e0c6427f853b0a160ddc07a41f5955229c4149418d80a601dc04080270002159442e8925011625643f1818d011a118431a8607157205bc4a88311027e32e41e28bce831b15940c6862b08c20a4c682418d81d208e41498aa8809f2d7404085010a2a04a40c681ed18be32645cf804f04b907b611384e483b3173c2b281d883d705bc23540e581ca0732076cb6f01da2dfa0edc18d025101de03b8001045e0acc68283bf003e0244303808b0ad5016e242805a80ef076c0008d2d0a3208bc03b41db800204c40ba822f004e014c2b281db01160d240f5807903da15ec66383191ab907b62c08075037507ae0e383a104922c220edc001045e009c098817500a615942e781d90af60f4417681ed063204b46ae807883b3160428a82ec804f00046918577004d07360fc8c5f186a00bc64b418d96de2d8c0ed8b4482430f7c1a5410b83ea3042077cb6718f21a2402c819b0962061a015c1f902160a9c01580ef098a2d8a015cb15163a00ac59b410b83f2317c61a802b192d03d6286828e80b711d4241805b0bf901ee1a2825a804f014c03d81f90b9a15e407e857500021594019802714fe047407a862b021618d207ac0330b9a15e42ba856501ea042e0e182ed17960c64096818d07d214ea07ac56508c6083c11c833d0fca1f543ec87d703b21f12013c16100661734013857909d215942ba83190b9e050c176812d0bf214ec289854480f7172c000856500a604c42bc8033056a08b40b98d050c560fdc0e381e50fba1f843e987df08020e12029c0011a46014a03bc1cd002601146cf863480a703d42bf807b00ee048413e8053073a10e4085838f0a5a17dc18040538a1e00041f985f700a6153c375405383d6049c0838052824f06b4093427d80f62de4000812103d61afc2fb82e10da103d603b850f000215942c0812100f607ac07e811d14fe09f407a828f01260244379854f0a1903d62878077000215942c0812100f607ac07a427d89ee008c24f855883d72aa4044823314e20a3c23d8292824301ec0008565045e04c4031817504fa07ac1598121077e05cc17683d50bd20e6a0f5c00100f604c40ba850f0aca022c0f5427d8aca143c2e78a710226181c176816f062217540f5c4ff0a9e01e203bc57900ed03ce07980e5174d06665b78b8316c606642288b4480ef09f42e380010b920a9403d83f303d601da147c56508c23414229834a83d706b40f5427d80ee172403d8001004e03d66a285650c5601e42308d05093e34ac14940278b9e2aa453880370cc6009c149407781fa172403d8001006603d453f811d0066171c1f985c90aca18ac03b84611a0a367c283829284b7061c6a0830e80a7049c0c5805316cd07ae093869100a61a5a0cccb6f16c607ac5ab40778af2159410984590032004c301855300ed03d6044858a80f70a3c12d813500020abc095807b00ca043c1a2829301ea0cfa032c13500020d2c091827d00ca0cfa08ecab715c6089c543407b855e143c2b283a101d20bac2bf8443087e129c2a7839109a204740d9848700f6132c1a585f7033226dc36842eb855e03a404682650c6904ae078812b07410abe13285ce851f00042b285c707e6143c1d2425b8a1e00042b285c9045e04c40318175011613fc2a7852d04b60f1c1fd84410566) (ReplayFast.packedGroup 6 0x134433385351aaa12cc6c84039800200ec00e8a8501d200e424e803d01fa33c453f811d1b2100f62bf85210a3e07dc1d04039888615fc6788549047500b60f2854d0f2e01dc273845b03f60e243078b95105e0f64318883a803b00b401c801d0eb2000200ec001005a09bc01c849b056203f415a826304d6007411e854d09ce116c2d5860f12b2183c2d5861513fe1bfc0dc86b5184e157409d4039805a00e415882b50002007401d804b069200f41e882f6809734b41d08349056d00f61788ae703cd00e601682b101fa0ad4000826f04c609ac00e803b19e201dc2a684e708b616ac3078249108d00b6000803b005a015c3418001007600b401c8031047609dc2bc80570c5618d4038816f0c0e0d3c1884039800200b402b801d0076001457681e70a6e18ac0fe80790d0601c411d849d002a00e401e8277073e17f468e86090096340c31a404b8afe0d8c19d4045808a2dcc1c3806a805b0074016804b009a17341e88001000a00ec2bc816115ce050c246843b096612b425c82fb0de200540ad85f91b3100b6074801d009601342e683fd010208f401d857904aa058407e81f70cba1f545ae87e1005a1ed409f8454809b007402680e91a5a07dc029404d80960074040803b0fc6210c0fb85191b2e348c4088cf108be1f0414881510cba04fc190833d10460b243e7404b8076000429a827b009600040f38011003234c453b823a8097000429a8193003a00ec0258d2d03ee0132029c01d0076013608683a08097000413d85350abe039411d401d803a16fc0ba8322803b00046b88001003a09bc297850f0ab20ac401d81750116331c03a839919e203f4131804b15ce35d2025c1e50f2e116c2d8802f8176210a00ec0010a5e143c2ac80051aea35c400e804d05d219ac017804a809b000401d8d75003a012c1e880cb15cd012e6ba801d0a1e0404163823a808b01bc595403b8066000401d8045009a08dc077811b02262a1408b8aa91a5a00140f1814b05e20eec15b833f0ab6154403e80af03790116159803b80960134696803b008a173408c834b14e2091a025c03b076e0c8a022c001009600ee0268045155234b400081950076081c19f8a85152607da022c04d008a29c468440458002013407f80fd00b60114040809f01ee34b4148833900c2014c0fb406192b224d445a89250bd618041924045808a000202dcd2d0a5e143c2ac849d0116016c0ba84ff0aca0e0c558852f00c217c4255405b8a5e157c02d859c81ff029402640cb8ae615f407f405b89a214d40df80ca805b07dc01682ad00b50136026800105720acc1a480fd19e2152426c404d820a013400041078aca08c428c83c2809b06b40264105800203cc13b8d088203159407fc52f0a3503ce11d8519049503be29a855f04de167a073cdc300222bb2065c19f05aa17d42fd853c815f07a42d58cb280fb32bc5d28257190101de0858afe805b00b45cf406f964a086458a406b989201dc649405b8a0a151c2a083870a462ce2025c3b70a6a157c2ba851a808b0a14684403b8abe14d413982cd09fd00d62398481185d00be1b38142805730ec5258a5907fe297a013c16b097d002e5e384588003009c28c803b000200ac057800b004e00bc696851903e2072c698851f0afe01146af8048805f157c1008529033e167406580d107e20fb4037851f05d1009e00580af0056000401381f9006a08ec2b4828100d6085c2bf85a30f7a2ae41f88059005e1274025402f928e254449f836906b200ba01ac035009f00dc07f8d8e806b013c082810100b2304401a837f127e052c1278c0e809f0e846b6805912aa00d41bf893f029610846588b35070e32aa01ac55f093a06ec3e585330255009e2af82010a52067c14482810b3a0dd41a5823b01960fb42fb847b05d205fc1e985108017009c11f802b004e02bc000855f001600d411d8127023e0d2c13f85a30b3e09cc166819507d610ac37785310d7203bc6af40358056016c0278027015e04540888059069629c425481831232002419c8329181d002e015804f004e0384057800101ce145c2be851504e603f411e803516ba01f42dc800a806b03f401a8119020d039e01380af0a16039c052802681cf00ac01380af0002214c09283d10a15002e00584e31655016602c85bd0b6e325a02dc04f015e016a02ccc950b7232c202aca3d0829013e013802b0002157c2878529033e167421780e6804f02bc01580271a5a013c1d0803101d1013e013851901e602bc027402781e602bc01580010abe07e41d0810d004e01542be857f087e129c22183970d7e016411d862b0256166c2d2812f85c2367a095c1b30bfa178c2b6812c80b300ac07980af03f2009c00083a1021a01542bf843f0afa157c1198183067e166c341801d0a3501562af808b00aa08ec02c862b0421016613f862b0c6a181c0b78311072a0b4a02ac03707a22b9c0384027805602bc07983a1021a0004013812b0466060c19f80af00560e84013800101e6043409582330afa00dc02a80650abe0a2c1a2807101da01640a18aad0632066a095c0790376214c087c3d301d90436074839304820f44290814302fe117a079c0af005600042af82010a52067c2ce849d19aa03cc08681350bea2c6c1f082d50516004400a853d067a056a086c0010abe02bc294802b0b3a067c66a850f01e6))) (q (q (ReplayFast.packedGroup 6 0x358406e86c50926028c05389f110a6130c1b281dd13ea0ff4060405b954a053424981870d22061468b8d2d027a16045ea815d0a1e145c28a8bf917ea07145fe4023802e015400180fd03562db40b4868b00b21b940118187017e00fc34886df013a33e44f880c9033a27d4200808280b3005c0a3405580aa23640d388110d16005c0b481a7000603f40a38187067a00242e78cbf05320d0c5f640578c1205042c0405590f6204402389e5013e23e4323831b07622492023c047102201460d6868a808f000c070808b02de1a2c176800f0bce054c2c085650bc1008e0b684e080430c5c0004017802e011c01084fb09e2000c2c040218066005e0eb83510d7e005c010800309d20f44011857706aa13ec27e835309ee13c46d98d1301aa1d3459f87af0e8a1c54007834a8043000c00b84e90aee0b04011835307a236c413a8064802f070c00180fd002e0084278805103a20d245b2405186a21afc6d9818a809f070c0ff404d96962d341128b4680971dfc6a484d8808f0d441388022807b00f420c882b08da210a022c4b5095e2d0c335403d84c20114525841714b1004636083348007016400182b9035a02946af8adf02d632841a585e90212013a001c5790022069c22e88370152060400182371a860cf40ac800900b215f43058077005234b40eb80ad009600f414d8001008e014422784990d7e0e2c026404792460aa4023403d901e20640378000800705a468981a70bd217e42f985e7132a36cc00183b90a1212846db803c8097016400881a700ee00a422e80a9106e02b42be8573046e012c02a81a71a860cf40ac80090c1611746968077030205a468989951b6601440ab82bb063219ac1dc84a106f60dc42538a7318060a7c492404b8022069c22e82371a860cf40ac857d0c16016403b80291a5a060405480ad0096014402ac4990d7e0d44026405182d2344c0d384d3132a36cc17081570cd60d742fd8b4280971f9430987e2808f30cc1738c8e802315e4008403989861304099401180b2075c2bf804b0022113c24c85e90d7e117c1eb83e5008d004602d805111ea213445987cd11be235c478803900d217ac00886b280a3014402b805505fa053c30988b500c223b202dc0810f910146471885100be22da025c57f03ae016410b804b093217a435f845f07ae0d44023c517008e01361b58573198a0c64059404b8096013440e805102ce016c03888290c8e0cdc039838d075a2862039c9f901a6248a038c60102ce207426688a11122226c03c887902aa17ac16282f30d021a1419b83c119a201fc37b88950756065c061861080b7228c4ab80d314c5014640e8a31147224cc4428a0513c6000407d8069029a123c2f582dd0df6058a026c04d00a2184c196809f02aa17ac47c8647066e0bcc16289f110f606a44924051809a01440a6805b125e0184509405b892623e432380dd06361b141d888fd129101460b38073114a227c10a8078809b01340288613126a01f404f4051926e02bc504404d910e184c444404b899a197440a8445009620cc41088450f7e206440781670c02053424785eb00e20c0c3408685066e0f0403f86a10dee065c028805a809720540268167019a0e3402540cd8f86184c3e04081915e020442540cb97662ffa037c8430ffa01bc3f040af911220940d48a2c811f155c605408191ce23740d488e480e3180416285eb00e20c0a03eca2b0352208a03cc87f0c26220a03bc1c117620b3a038c6810ba20c1a037c1d5053a01ba02cc16f00b20bb403883450dca01d6360844880e30bb4303816f06260c442ea82331972367a037c35b183501ae1ab83cc80c3130c20d863880bf23bc0d487d080b7069430840598c0e266a02bc613109d01563e786130fa1014e3948cd70419000e19e8002809f1194091404d9a9e2092025c8110c26204a00ec41b003901261da83b280570154015404581c2080a013c44d004d003613d800c8053180c014403d88fa017a01cc327065a237a018c5350b990076261809701f1004630283028007347c06640018002000c008826d158d000e0008011158e000c000801104f20074027823a803b00c4001c039002200042bb857900660bfc0018567050d000e01c801100020a0c2bc80fd05fe00cc2bb801d019e01740b086611aea33c427a81f70b9a08ec1c18ab1010a29dc0a181a7092a0054035804501ae056c21680031162250404789311252247c24481648073012401e8d2d0002004401c80cf00ba00143308d750a6e02040fb87e310ba255402587cb086a24fa025c52507a2135c22f8142809300045638010807b00040088279047600e4067805d000a35d4678851f010215fc04f80490a4203c43e58843106a1f04416803b89860c7a01cc001002206b400ec0d9069500460008011003a2a4a016c16f0625004600e803b000200e42bb857900222b9c0f04011807215e407e8001003a00ec00885c90b86172c67883430a920d24273802d0db206da008c039003a00040f08579002200646658d05047500e600e803b007206d4000803b003a00e4542803d1a5a07dc08680590fc500f61e88af90a42129c0a184471b2100e600e803b00022a1401c803d058208d41a482b703a500f60f280590ffe1f8c0fb810719e2039c1034039800200ec00e8a8500720b042bf857d0ae61484253843f06a2) (ReplayFast.packedGroup 6 0x2ac411d80050066038402286071b0901160028015802a004c2b7816f05da3474022405d800a000c69686e91b3d013600f8015091500e601c8229044a086c5ea8d2d169100e65f68223043e2d2c6968bd6801300140148009061a00e42ec802c8073001401480090c0e104a004c3470d160016014804d000a0d0415a8295000500160018d21000a00240004005805201340018087056a08ec558806d006603840268029010e0ad41488085051a017406b80b1012a000c03580051aea19846d88537091600541fc85cd02b60ff46cc819b091200e407c82a1123a22ac196892680db013404382b50052000c01985c10b32020c1fc840f11aa276c19989f6801300a400180751a9a0ad400485c300da08ac047407580ea0894614406d8052000c0198009053201b42e585c30b92023c10f8c891916024c62d83a903de106c2bb892081272a4c5638b2701d62e72047cc2918a6095c1288b97158e307a043c00905c6234c19789d8809f0a840278b5303f62bf2027c22b1726038c5894029809e021c2e783390c0e00a40574087809e000c04380b90032004c00f807302c20522043c16f06720bb459d8d9e809f000c55480a9013a367c0b08cbc809b069c24680030066002414c80e10302134c0018d13009e351401f80950dce01342e585c90aee004453b80b30c1232f431584750906052c133407d9a4208ea01dc6070dba337a018c03b019a152c2cb8031018d00ee2f185e700fa0cac1e74033806600ec0eb880e8077200c2bb88090f7200ec403857502c22024001809f00fe1a1c056808f010e178c0498096810f11a411d8ab1010218240a183cd010d025e1a483430d16037c402408f813e01fc001808f06920ad411680be807700ec3ea408f82c21974343800d0d8e202c04b808e813f13cc04f40cd819a182a014cd270051027e27c807c812f16542c880768013075c004406b9a5a0202004c009136101660c28187007e027a029c1690615002602988c900120162029c0d3006605843fc89af10e2053402989a702ce0af40c8841b02e1014e0698161135e00cc3fc80030aee0bb44d585dd012e014c363815f135201ac4d640d38046184c4da40cf81821a0a063c5ef018d01d610d80748093012400140af815e000a066c60300f900c629780308197184c01140698a7601a2064c21703b1004610b8010818b085c1f7405b842e016a023c217008d000e00180fc8187085c37c40c1842e2b9a05fc21704b5012610b8048817b085c17840bb842e116205cc2170c69018e10b8062816f085c42940b5842e02f2059c21707c502be10b8494815b085c68040a9842e0efa04fc2170189027610b8d048137085c68c4093842e054a02fc217058100860eb800b800603f4000800b146e0c5c011400b8006002c01081d914ce181c0b782ed0bc200b428a83390b02214c360856319ee159c6aa80928043017c00580030aca160428a82ed0041017e005805f004328dc00180fd0042008a02fc00302de367c2f084ef1971002e011800301fa002c02f4075843a08645bd8d2d188d017e0108a368017181c04d800b068e182c03a86d68017063c421804f11e6026c19c89d3016a000c07e829914ce181c0b7800b0bc22bdc3108a5f0b46036c1e4400b8aca0ce400181730612181c0b780fd008a017c0d0808d19f62e7c53d8a950015026e533804f11e6027c19981550bd6063c421860702de0c441618af70c42297c05b82f3066605546d6409393a6297c2d185891086297c21f802f0171020600380810436086455b408195c6087c559406d87ba173c6a6404d809a30045eb85cf00d901ee001843680db087c5f64011807e05f40a086f0801b000c07e8061012a2d442b2807b0696000c07e809d045601841148c37156635ec04a81ad001a2f2c6cf801105d90036006800301fa0274115822900c202545a88b6505a202343158c3317262c4c17c80e30fb100360308095000603f40408b5d013a08ac1148b5101260bfc0068549172630f411e82770b56148c61b834b0c1e185438086ff0c821ad404d81c90a7e0f641c08c390cfe2c4c071806d0f8600cc4524093800603f4030809516a215941ae80a3000603f403080950c562d9455c812e8103000c07e809d045601841148ab31af6090c030800301fa025404e822b045235ec040826516c90206559800301fa2d442b280f50122023404984bf01020482052c7e50fae0ccc02787c48147000c0d6825a813b000c07e809500c22d442b280010133000c0d7825a808b181c0018314802f005c0224081802e14aa03fc017063101f600b84da80f3005c0a24077802e04b2039c01719e901c600b8cd880df005c6634069802e13fa012c0170049019604c808280c3000c678405f80060f6a02dc4eb09da084c00c81e680af097c5698a8f152d015655e8abf097d00be02b8055005e10142078a58805f00bc02bc40300ae1034208883280af100c4188425149d015652f80bb08362942023c5e700ad008e01181d713f9008e43d80550046236402389e5035a016c02f818513fe04f465d405f800605b431a816b056606b400180fd09aa017c00082cf1a1a032c112840a80bf0acc079405b80aa008c46c8047000603f44f281ad10f626cc65f8d610c8e0c6c0c083bf00b612ec0b583bd0a2a017c0c58cfb0095017e00b804713ca)) (q (ReplayFast.packedGroup 5 0x17dc65c8d1d15ee367c00d80470d062aec53580a4803b00a418b801c8053032c407401d9046184c41040158aee001a006c029185208ac00e400991b6184c46b40078006001c015856500120d2405f400b802a0472004c02b0aca001c001802f017e05e41a2800916760bb2004c02b0aca001c04c800300c20004051800d017218ac004862d0a1e145428b81290016016c1ae400b863a002c29082e716b500260158565000e028c00180bf017218ac046809900c200041a2800d07ba00d42e385c116ba00243078039009e00dc49b40398006209401bc317000900d601880a8805f001c001806114fe00ac6cd8d9f031212dc05d402b8056001c03e80028057001c0018349031600ac04d8b2e8057001c1a4804a8053139c111801d89ce2dac10f8b58802b2a0c1128a7c8023020c2db8b72800f000c6968007069200d400882bf0566046c08180290192075c04783f700da00ac00a83a30286052c1bc8078802b12940314011800e0d246968003002a004423784b71aa2016402a40158006030401a800706920d0c14b8d2d08e2134c267847d095e12c4268800100b2359c017802d0b860ad42e485cb000a015c1d38317137e27044e287fb119a124400e4011806e000c00886070c0604dc304800702fa345c1a48d2d002a000c01f804d0c5a145c5908148806f00dc0eb80070692224c00185f7030a030403880430a2a02d436b85cf006a34b40008617008a000c290806b004500de00180070692224c36b804d1a5a36340024035800e000c08980ce802b29cc002400783ae001c0bf8003069600045388038800f000c00385cf011233dc24580150191001e0038035112600dc00181ad0c56122a01ac035000f01ec30485151a5a344c0018041009a06bc0bd8345000e0004016803c806b34b40018041009a030444982ab095606bc0a180348083000c0d68468806b000c176860b0c060b5c16f8005017a18b40f3850f006a0d7429082cb00c900f60028cf305ca00f416d8c330436309201ecbb904362eda003c0c1016e18b401480071ace030c2688041010212fa003c029067600f400080071a2e2bac10d8ad8800f001c10d8ae880ab0174000402f89a212c425684cf005e2be45798055043e2b62022c0451821012e0258002811f09cc05b403d87fa00bc1cc803c80170aec0058945083a1f82042c37d01a20fd203ac0750812107c4f9407593d610344f4406d97ee303c10f8bdc80d701ac10f8be10b5a2f72035cbfb0b5a2fda02ec007043e2a7a022c6a717f22d3c10f8d2d17bd00ce1a4804a8053158c17d85150c5900265c18b5f044a2dd2002c1d70012000c014805d0102) (q (ReplayFast.packedGroup 4 0xbd41a48343030a04dc539806d01be0014402842513c500060eb82f50046063c029802f014e182c0b5823b00020d0c2ee8cf3056600342f48b55010e068c46582f9111223a430d8a3480470bd40118033047500961a481868047075c17a8023156200041a48aa5043e2a82011c0a10796008c016816f17960ce444c402385ea15dc1e883cb07a6009c011860b069200940c08aee804b0d2467980ab014200940eb85f70bf2017c076843d010a19dc014806c80470f2c01e82f48017001c04d8023047629fc005860901762f2c3608048804714540118031007218b2018c60901360f2c0bf80348047008c04d80368047008c2b280768047026c011803f010200c4554403f8046182404d83cf0aee13cc2cb859515522ac40be86ba804715dc304803f013614542e085c7004601040448d928083171c2e084f509e600fc245817d08621aec23f847d156214ec0628aa904ee07aa011c4f308f2113404080230112077c554403d8102128c21440398ae2001a01bc17f0851006e00d8812806b08145778a9f154e0894555402f835a1a42015c7e102721f12014c0750009008e23b844b00d100160028022801b0034273401d821e033a005c00b023a08a41158ab2803701840eb80010006001c2bb8571011600740b7868b0c0e0bb41a483450622) (ReplayFast.packedGroup 3 0x180510001000e00a800906920014001800102de062400582ec800b075c0008009068a0d240308003000e0f4c1e583d102de069c176803b0bee13446be801d074629ac00240098d160002002c02b00ce00842088423148500060018005000202e42e78091004900060308000800b000c0028d21000300040034005800602a405c85cf0032004c00f820b1a8a001c2bd8073001632f4305849900fe056c00b843280030bd4006846905ea0004303800d04760f44301806f0c1212f4017817f000a34cc16f4005834e020c0eb800500360024008800f0846153c4f5400d800212f4303802507a21824017860303ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19205 : (runProg 6 (evenMask 217) (s19205,get4 s19205 0) p19205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  intro h16 h64 h78 h81 h90 h92 h96 h118 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u96 (R u92 Z1446 92) 96) 124)
  have u84 := (R u124 (R u96 (R u92 Z1457 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 Z1458 92) 96) 124)
  have u94 := (R u126 (R u96 (R u78 Z1561 78) 96) 126)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u60 := (R u124 Z3052 124)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s19205 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4825 u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1063,(R Z5654 u91 91),Z1063,Z1063⟩,⟨Z2051,(R (R Z7334 u16 16) u94 94),Z2051,Z2051⟩,(R u45 Z3121 45)⟩,⟨⟨(R u1 Z200 1),(R (R Z4998 u76 76) u91 91),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1190,Z6050,Z1190,Z1190⟩,⟨(R u107 Z2238 107),(R Z7598 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3574⟩,⟨⟨Z381,(R Z5321 u84 84),Z381,Z381⟩,⟨Z1477,Z6725,Z1477,Z1477⟩,Z2522,Z3889⟩,⟨⟨(R (R u78 Z718 78) u94 94),Z5456,(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨Z1837,(R Z7004 u94 94),Z1837,Z1837⟩,(R u118 Z2783 118),(R (R Z4512 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1101,(R (R Z5701 u91 91) u127 127),Z1101,Z1101⟩,⟨Z2067,Z7406,Z2067,Z2067⟩,Z3351⟩,⟨⟨(R u78 Z282 78),(R Z5047 u76 76),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1213,(R Z6236 u16 16),Z1213,Z1213⟩,⟨(R u45 Z2300 45),(R Z7697 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3670⟩,⟨⟨Z398,(R (R Z5344 u84 84) u90 90),Z398,Z398⟩,⟨Z1572,Z6801,Z1572,Z1572⟩,Z2575,(R Z4080 u76 76)⟩,⟨⟨Z774,(R Z5502 u127 127),Z774,Z774⟩,⟨Z1885,Z7115,Z1885,Z1885⟩,Z2836,Z4652⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4893 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1151,Z5792,Z1151,Z1151⟩,⟨Z2100,(R Z7435 u94 94),Z2100,Z2100⟩,Z3439⟩,⟨⟨Z330,Z5216,Z330,Z330⟩,⟨(R Z1250 u84 84),Z6332,(R Z1250 u84 84),(R Z1250 u84 84)⟩,(R u45 Z2330 45),Z3741⟩,⟨⟨(R Z484 u14 14),(R (R Z5389 u84 84) u127 127),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R (R Z1624 u91 91) u127 127),Z6871,(R (R Z1624 u91 91) u127 127),(R (R Z1624 u91 91) u127 127)⟩,(R Z2650 u60 60),Z4232⟩,⟨⟨Z905,Z5534,Z905,Z905⟩,⟨Z1965,Z7203,Z1965,Z1965⟩,(R u118 Z2869 118),(R Z4747 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4952 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1172,(R Z5849 u127 127),Z1172,Z1172⟩,⟨(R Z2206 u110 110),Z7507,(R Z2206 u110 110),(R Z2206 u110 110)⟩,Z3503⟩,⟨⟨Z353,(R Z5254 u91 91),Z353,Z353⟩,⟨Z1316,Z6442,Z1316,Z1316⟩,(R u49 Z2492 49),Z3830⟩,⟨⟨(R Z589 u28 28),Z5423,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1756,Z6944,Z1756,Z1756⟩,(R u118 (R u113 Z2712 113) 118),(R Z4372 u90 90)⟩,⟨⟨(R (R (R Z983 u81 81) u84 84) u91 91),(R (R (R Z5597 u90 90) u91 91) u127 127),(R (R (R Z983 u81 81) u84 84) u91 91),(R (R (R Z983 u81 81) u84 84) u91 91)⟩,⟨Z2018,(R Z7304 u16 16),Z2018,Z2018⟩,(R Z2971 u62 62),(R Z4794 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4830 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1070,(R (R Z5662 u91 91) u127 127),Z1070,Z1070⟩,⟨Z2055,(R Z7345 u16 16),Z2055,Z2055⟩,(R u126 (R u118 Z3189 118) 126)⟩,⟨⟨(R u65 Z226 65),(R (R Z5011 u76 76) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1194,(R Z6068 u94 94),Z1194,Z1194⟩,⟨Z2242,Z7606,Z2242,Z2242⟩,Z3598⟩,⟨⟨Z385,(R (R Z5327 u84 84) u90 90),Z385,Z385⟩,⟨Z1503,(R (R Z6770 u16 16) u94 94),Z1503,Z1503⟩,(R u49 Z2530 49),Z3996⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),Z5460,(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1856,(R Z7056 u16 16),Z1856,Z1856⟩,Z2807,Z4536⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4869,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1109,Z5726,Z1109,Z1109⟩,⟨Z2078,Z7415,Z2078,Z2078⟩,Z3378⟩,⟨⟨(R u78 Z290 78),(R Z5194 u84 84),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1224,(R Z6248 u16 16),Z1224,Z1224⟩,⟨(R u45 Z2311 45),(R Z7773 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3680⟩,⟨⟨Z404,(R (R Z5354 u84 84) u91 91),Z404,Z404⟩,⟨Z1586,Z6812,Z1586,Z1586⟩,(R u113 Z2602 113),(R Z4105 u76 76)⟩,⟨⟨(R u78 Z807 78),(R Z5512 u90 90),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1889,(R Z7140 u94 94),Z1889,Z1889⟩,Z2840,Z4676⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4922 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1157,(R Z5806 u127 127),Z1157,Z1157⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7454 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3464⟩,⟨⟨Z335,(R Z5222 u90 90),Z335,Z335⟩,⟨Z1276,Z6402,Z1276,Z1276⟩,(R u45 (R u43 Z2393 43) 45),Z3760⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5396 u84 84) u127 127),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u96 (R u92 Z1668 92) 96),(R Z6919 u16 16),(R u96 (R u92 Z1668 92) 96),(R u96 (R u92 Z1668 92) 96)⟩,(R Z2654 u60 60),(R Z4256 u84 84)⟩,⟨⟨(R (R (R Z930 u81 81) u84 84) u90 90),(R Z5541 u127 127),(R (R (R Z930 u81 81) u84 84) u90 90),(R (R (R Z930 u81 81) u84 84) u90 90)⟩,⟨(R u118 Z1975 118),(R Z7239 u94 94),(R u118 Z1975 118),(R u118 Z1975 118)⟩,(R u118 Z2879 118),Z4773⟩⟩,⟨⟨⟨Z158,(R Z4960 u76 76),Z158,Z158⟩,⟨Z1178,(R Z5968 u16 16),Z1178,Z1178⟩,⟨(R u43 Z2223 43),(R Z7532 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3521⟩,⟨⟨Z359,(R Z5267 u127 127),Z359,Z359⟩,⟨Z1326,Z6470,Z1326,Z1326⟩,(R u49 Z2505 49),Z3854⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5430 u127 127),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1778,(R Z6962 u94 94),Z1778,Z1778⟩,(R u113 Z2720 113),Z4392⟩,⟨⟨(R (R Z988 u81 81) u91 91),(R Z5618 u90 90),(R (R Z988 u81 81) u91 91),(R (R Z988 u81 81) u91 91)⟩,⟨Z2023,(R (R Z7311 u16 16) u94 94),Z2023,Z2023⟩,(R u126 (R u124 Z2984 124) 126),(R Z4800 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4834 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1091 u81 81),(R Z5683 u91 91),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z2059,(R (R Z7365 u16 16) u94 94),Z2059,Z2059⟩,Z3237⟩,⟨⟨(R u65 Z237 65),(R Z5031 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1198,Z6118,Z1198,Z1198⟩,⟨(R u43 Z2247 43),(R Z7652 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3620⟩,⟨⟨Z390,(R Z5332 u84 84),Z390,Z390⟩,⟨(R Z1515 u94 94),Z6780,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u113 Z2551 113),Z4020⟩,⟨⟨(R Z747 u16 16),(R Z5480 u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1869,Z7069,Z1869,Z1869⟩,Z2816,Z4596⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4876,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u118 Z1128 118),Z5738,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2085,Z7420,Z2085,Z2085⟩,Z3415⟩,⟨⟨Z300,(R Z5199 u84 84),Z300,Z300⟩,⟨(R u96 Z1229 96),Z6300,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u109 Z2321 109),(R Z7782 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3716⟩,⟨⟨(R u1 Z411 1),(R Z5364 u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1590,Z6833,Z1590,Z1590⟩,(R u113 Z2612 113),(R Z4192 u84 84)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5516 u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1918 109),(R Z7173 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u64 Z2848 64),(R Z4708 u127 127)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4936 u76 76) u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1161,Z5819,Z1161,Z1161⟩,⟨Z2175,(R Z7459 u94 94),Z2175,Z2175⟩,Z3489⟩,⟨⟨Z345,(R (R Z5235 u90 90) u91 91),Z345,Z345⟩,⟨(R (R (R Z1302 u81 81) u90 90) u91 91),Z6418,(R (R (R Z1302 u81 81) u90 90) u91 91),(R (R (R Z1302 u81 81) u90 90) u91 91)⟩,(R u109 (R u107 Z2419 107) 109),Z3769⟩,⟨⟨(R u43 Z525 43),(R Z5404 u84 84),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6933,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u124 Z2665 124),(R (R Z4312 u84 84) u127 127)⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R Z5576 u127 127),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨(R u118 Z1985 118),(R Z7262 u94 94),(R u118 Z1985 118),(R u118 Z1985 118)⟩,(R u49 Z2898 49),(R Z4783 u127 127)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4966 u76 76) u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1182,Z6005,Z1182,Z1182⟩,⟨(R u107 Z2227 107),(R Z7569 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3545⟩,⟨⟨Z366,Z5298,Z366,Z366⟩,⟨(R Z1382 u28 28),(R Z6578 u94 94),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u113 Z2509 113),Z3875⟩,⟨⟨(R u109 Z659 109),(R Z5438 u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1784,Z6974,Z1784,Z1784⟩,(R u126 (R u118 Z2768 118) 126),(R Z4444 u90 90)⟩,⟨⟨Z995,(R Z5628 u90 90),Z995,Z995⟩,⟨Z2041,(R (R Z7323 u16 16) u94 94),Z2041,Z2041⟩,(R u124 Z3080 124),Z4806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4844 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1096,(R Z5693 u91 91),Z1096,Z1096⟩,⟨Z2063,Z7398,Z2063,Z2063⟩,Z3322⟩,⟨⟨(R Z268 u14 14),(R (R Z5041 u76 76) u127 127),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1204,Z6148,Z1204,Z1204⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7657 u94 94),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3641⟩,⟨⟨Z394,(R Z5336 u84 84),Z394,Z394⟩,⟨(R (R Z1540 u14 14) u32 32),Z6788,(R (R Z1540 u14 14) u32 32),(R (R Z1540 u14 14) u32 32)⟩,(R u118 (R u113 Z2555 113) 118),(R Z4056 u76 76)⟩,⟨⟨Z755,Z5494,Z755,Z755⟩,⟨Z1877,(R Z7086 u94 94),Z1877,Z1877⟩,Z2823,Z4628⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4885,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u118 Z1140 118),(R Z5746 u127 127),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2096,Z7428,Z2096,Z2096⟩,Z3433⟩,⟨⟨Z310,(R Z5209 u90 90),Z310,Z310⟩,⟨(R u96 Z1241 96),(R Z6316 u94 94),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u109 Z2325 109),Z3722⟩,⟨⟨(R u65 Z446 65),(R Z5382 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 Z1600 96),(R Z6853 u94 94),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u113 Z2617 113),(R Z4208 u91 91)⟩,⟨⟨Z894,(R Z5527 u91 91),Z894,Z894⟩,⟨Z1939,Z7190,Z1939,Z1939⟩,(R u64 Z2858 64),(R (R Z4738 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4946 u76 76) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1165,Z5828,Z1165,Z1165⟩,⟨Z2201,(R Z7492 u94 94),Z2201,Z2201⟩,Z3496⟩,⟨⟨Z349,(R Z5243 u90 90),Z349,Z349⟩,⟨Z1312,Z6428,Z1312,Z1312⟩,(R (R Z2482 u110 110) u128 128),Z3799⟩,⟨⟨(R u107 Z556 107),(R (R Z5414 u84 84) u127 127),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1742,Z6938,Z1742,Z1742⟩,(R Z2677 u84 84),Z4340⟩,⟨⟨Z958,(R (R Z5587 u90 90) u91 91),Z958,Z958⟩,⟨Z2006,(R Z7296 u16 16),Z2006,Z2006⟩,(R u113 Z2937 113),(R Z4788 u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4986 u76 76) u90 90),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1186,Z6012,Z1186,Z1186⟩,⟨(R u107 Z2233 107),Z7573,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3555⟩,⟨⟨(R Z377 u16 16),(R (R Z5315 u84 84) u91 91),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1467,Z6620,Z1467,Z1467⟩,(R u113 Z2515 113),Z3884⟩,⟨⟨(R u78 Z698 78),(R Z5448 u91 91),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u107 Z1819 107),(R Z6983 u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u126 (R u118 Z2775 118) 126),(R Z4484 u91 91)⟩,⟨⟨Z1002,(R Z5638 u90 90),Z1002,Z1002⟩,⟨Z2047,(R Z7327 u16 16),Z2047,Z2047⟩,(R u124 (R u92 Z3094 92) 124),(R Z4813 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4826 u90 90) u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1064,(R Z5657 u91 91),Z1064,Z1064⟩,⟨Z2052,(R Z7337 u16 16),Z2052,Z2052⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R u1 Z206 1),(R (R (R Z5001 u76 76) u91 91) u127 127),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1191,Z6054,Z1191,Z1191⟩,⟨(R u107 Z2239 107),(R Z7599 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3575⟩,⟨⟨Z382,(R Z5322 u84 84),Z382,Z382⟩,⟨Z1483,(R Z6739 u94 94),Z1483,Z1483⟩,(R u49 Z2524 49),(R Z3976 u76 76)⟩,⟨⟨(R (R u78 Z719 78) u110 110),Z5457,(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨Z1849,(R Z7006 u94 94),Z1849,Z1849⟩,Z2787,Z4520⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4855,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1103,(R (R Z5704 u91 91) u127 127),Z1103,Z1103⟩,⟨Z2068,Z7411,Z2068,Z2068⟩,Z3357⟩,⟨⟨(R u78 Z284 78),(R (R Z5050 u76 76) u127 127),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1217,(R Z6242 u16 16),Z1217,Z1217⟩,⟨(R u45 Z2301 45),(R Z7699 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3671⟩,⟨⟨Z400,(R (R Z5347 u84 84) u90 90),Z400,Z400⟩,⟨Z1583,Z6806,Z1583,Z1583⟩,(R u49 Z2576 49),(R Z4096 u76 76)⟩,⟨⟨Z775,(R Z5505 u127 127),Z775,Z775⟩,⟨Z1886,(R Z7137 u94 94),Z1886,Z1886⟩,(R Z2837 u127 127),Z4656⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4894,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1152,Z5797,Z1152,Z1152⟩,⟨Z2101,Z7436,Z2101,Z2101⟩,Z3460⟩,⟨⟨Z331,Z5217,Z331,Z331⟩,⟨Z1254,Z6350,Z1254,Z1254⟩,(R u45 Z2331 45),Z3756⟩,⟨⟨(R Z485 u14 14),(R Z5391 u84 84),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u96 (R u92 Z1656 92) 96),Z6872,(R u96 (R u92 Z1656 92) 96),(R u96 (R u92 Z1656 92) 96)⟩,Z2651,Z4236⟩,⟨⟨Z906,Z5535,Z906,Z906⟩,⟨(R Z1967 u54 54),Z7204,(R Z1967 u54 54),(R Z1967 u54 54)⟩,(R u118 Z2870 118),(R (R Z4750 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4953 u76 76) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1175,(R Z5856 u127 127),Z1175,Z1175⟩,⟨(R u43 Z2212 43),Z7510,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3506⟩,⟨⟨Z354,(R (R Z5257 u91 91) u127 127),Z354,Z354⟩,⟨Z1317,(R Z6458 u94 94),Z1317,Z1317⟩,(R u49 Z2495 49),Z3845⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z5425,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1768,(R Z6950 u94 94),Z1768,Z1768⟩,(R u118 (R u113 Z2713 113) 118),(R Z4376 u91 91)⟩,⟨⟨(R (R (R Z984 u81 81) u84 84) u91 91),(R Z5603 u90 90),(R (R (R Z984 u81 81) u84 84) u91 91),(R (R (R Z984 u81 81) u84 84) u91 91)⟩,⟨Z2020,(R Z7305 u16 16),Z2020,Z2020⟩,(R u126 (R u124 Z2973 124) 126),(R Z4795 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4831 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1084,(R Z5676 u91 91),Z1084,Z1084⟩,⟨Z2056,(R Z7351 u16 16),Z2056,Z2056⟩,(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128)⟩,⟨⟨(R u65 Z227 65),(R Z5025 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1195,Z6104,Z1195,Z1195⟩,⟨(R u43 Z2243 43),Z7607,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3601⟩,⟨⟨Z386,(R (R Z5328 u84 84) u91 91),Z386,Z386⟩,⟨Z1510,(R Z6771 u16 16),Z1510,Z1510⟩,(R u49 Z2531 49),(R Z4000 u90 90)⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),(R Z5463 u127 127),(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1859,(R (R Z7059 u16 16) u94 94),Z1859,Z1859⟩,Z2809,Z4540⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4871,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1112,Z5728,Z1112,Z1112⟩,⟨Z2079,Z7416,Z2079,Z2079⟩,Z3388⟩,⟨⟨(R u78 Z291 78),(R (R Z5195 u84 84) u90 90),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1225 u32 32),(R (R Z6258 u16 16) u94 94),(R Z1225 u32 32),(R Z1225 u32 32)⟩,⟨(R u45 Z2312 45),(R Z7776 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3684⟩,⟨⟨Z405,(R (R Z5358 u84 84) u91 91),Z405,Z405⟩,⟨Z1587,(R Z6820 u94 94),Z1587,Z1587⟩,(R u113 Z2603 113),(R Z4107 u76 76)⟩,⟨⟨(R u96 Z811 96),(R Z5513 u90 90),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1890,(R Z7142 u94 94),Z1890,Z1890⟩,(R u64 Z2845 64),Z4680⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4926 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1158,Z5807,Z1158,Z1158⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7455 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3465⟩,⟨⟨Z336,(R Z5223 u91 91),Z336,Z336⟩,⟨Z1278,Z6404,Z1278,Z1278⟩,(R u45 (R u43 Z2394 43) 45),Z3761⟩,⟨⟨Z512,(R Z5398 u84 84),Z512,Z512⟩,⟨(R (R u96 (R Z1675 u94 94) 96) u128 128),(R Z6920 u16 16),(R (R u96 (R Z1675 u94 94) 96) u128 128),(R (R u96 (R Z1675 u94 94) 96) u128 128)⟩,(R u124 Z2659 124),(R Z4260 u84 84)⟩,⟨⟨(R (R (R Z931 u81 81) u84 84) u90 90),Z5560,(R (R (R Z931 u81 81) u84 84) u90 90),(R (R (R Z931 u81 81) u84 84) u90 90)⟩,⟨(R u118 Z1979 118),Z7240,(R u118 Z1979 118),(R u118 Z1979 118)⟩,(R u118 Z2882 118),Z4778⟩⟩,⟨⟨⟨Z159,(R Z4961 u76 76),Z159,Z159⟩,⟨Z1179,Z5972,Z1179,Z1179⟩,⟨(R u43 Z2224 43),(R Z7533 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3522⟩,⟨⟨Z360,Z5286,Z360,Z360⟩,⟨Z1327,Z6472,Z1327,Z1327⟩,(R u113 Z2506 113),Z3861⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5431 u90 90) u91 91),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1780,Z6963,Z1780,Z1780⟩,(R u113 Z2725 113),Z4404⟩,⟨⟨Z990,(R Z5620 u90 90),Z990,Z990⟩,⟨Z2025,(R Z7317 u16 16),Z2025,Z2025⟩,(R u43 Z3018 43),(R Z4801 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4837 u90 90) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1093 u81 81),(R (R Z5686 u91 91) u127 127),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z2060,(R (R Z7367 u16 16) u94 94),Z2060,Z2060⟩,(R u64 Z3272 64)⟩,⟨⟨(R u65 Z239 65),(R Z5032 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1199,Z6120,Z1199,Z1199⟩,⟨(R u43 Z2249 43),(R Z7653 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3633⟩,⟨⟨Z391,(R Z5333 u84 84),Z391,Z391⟩,⟨(R Z1516 u94 94),Z6781,(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u113 Z2552 113),Z4032⟩,⟨⟨(R Z748 u16 16),Z5481,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1873,Z7070,Z1873,Z1873⟩,Z2817,Z4600⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4878,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u118 Z1131 118),Z5739,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2087,Z7423,Z2087,Z2087⟩,Z3417⟩,⟨⟨Z302,(R Z5203 u84 84),Z302,Z302⟩,⟨(R u96 Z1235 96),Z6302,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u109 Z2322 109),(R Z7784 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3718⟩,⟨⟨(R u1 Z414 1),(R Z5368 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1591,(R Z6849 u94 94),Z1591,Z1591⟩,(R u113 Z2613 113),Z4196⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5517 u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1924 109),(R Z7177 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u64 Z2849 64),(R Z4720 u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4937 u76 76) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1162,Z5823,Z1162,Z1162⟩,⟨Z2176,Z7465,Z2176,Z2176⟩,Z3491⟩,⟨⟨Z346,(R Z5236 u90 90),Z346,Z346⟩,⟨(R (R (R Z1304 u81 81) u90 90) u91 91),Z6420,(R (R (R Z1304 u81 81) u90 90) u91 91),(R (R (R Z1304 u81 81) u90 90) u91 91)⟩,(R u109 (R u107 Z2421 107) 109),Z3793⟩,⟨⟨(R u43 Z530 43),(R (R Z5407 u84 84) u127 127),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6934,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2666,(R Z4320 u90 90)⟩,⟨⟨Z936,Z5577,Z936,Z936⟩,⟨(R u118 Z1988 118),(R Z7263 u94 94),(R u118 Z1988 118),(R u118 Z1988 118)⟩,(R u49 Z2902 49),(R Z4785 u84 84)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4974 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1183,Z6006,Z1183,Z1183⟩,⟨(R u107 Z2228 107),Z7570,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3546⟩,⟨⟨Z369,Z5303,Z369,Z369⟩,⟨(R Z1383 u28 28),(R Z6580 u94 94),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u113 Z2511 113),Z3880⟩,⟨⟨(R u109 Z660 109),(R Z5439 u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u43 Z1789 43),Z6977,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u126 (R u118 Z2769 118) 126),(R Z4452 u90 90)⟩,⟨⟨Z996,(R Z5633 u90 90),Z996,Z996⟩,⟨Z2043,(R Z7324 u16 16),Z2043,Z2043⟩,(R u124 (R u92 Z3082 92) 124),Z4808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4845 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1097,(R Z5694 u91 91),Z1097,Z1097⟩,⟨Z2064,Z7399,Z2064,Z2064⟩,Z3326⟩,⟨⟨(R Z272 u14 14),(R Z5042 u76 76),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1207,Z6160,Z1207,Z1207⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z7658 u94 94),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3652⟩,⟨⟨Z395,(R (R Z5339 u84 84) u127 127),Z395,Z395⟩,⟨(R (R Z1541 u32 32) u62 62),Z6794,(R (R Z1541 u32 32) u62 62),(R (R Z1541 u32 32) u62 62)⟩,(R u113 Z2556 113),(R Z4064 u76 76)⟩,⟨⟨Z767,Z5495,Z767,Z767⟩,⟨Z1879,(R Z7098 u94 94),Z1879,Z1879⟩,Z2832,Z4632⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4888 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1142 u94 94),(R Z5749 u127 127),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2097,Z7429,Z2097,Z2097⟩,Z3434⟩,⟨⟨Z320,(R Z5210 u91 91),Z320,Z320⟩,⟨(R u96 Z1242 96),Z6320,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u109 Z2326 109),Z3724⟩,⟨⟨(R u65 Z449 65),(R Z5383 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 Z1601 96),Z6857,(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2626,Z4212⟩,⟨⟨Z898,(R Z5528 u91 91),Z898,Z898⟩,⟨Z1943,Z7191,Z1943,Z1943⟩,Z2859,(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4947 u76 76) u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1166,Z5839,Z1166,Z1166⟩,⟨(R Z2202 u110 110),Z7493,(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z3498⟩,⟨⟨Z350,(R (R Z5246 u90 90) u127 127),Z350,Z350⟩,⟨Z1313,Z6430,Z1313,Z1313⟩,(R (R Z2484 u110 110) u128 128),Z3800⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z5418 u90 90),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1746,Z6940,Z1746,Z1746⟩,(R u49 Z2693 49),Z4352⟩,⟨⟨Z959,(R (R Z5591 u90 90) u91 91),Z959,Z959⟩,⟨Z2008,(R (R Z7298 u16 16) u94 94),Z2008,Z2008⟩,Z2942,(R Z4790 u84 84)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4987 u76 76) u90 90),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1187,Z6032,Z1187,Z1187⟩,⟨(R u107 Z2234 107),Z7575,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3557⟩,⟨⟨(R Z378 u16 16),(R Z5316 u84 84),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1468,Z6632,Z1468,Z1468⟩,(R u113 Z2516 113),Z3885⟩,⟨⟨(R u78 Z699 78),(R Z5449 u91 91),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u107 Z1827 107),(R Z7001 u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u126 (R u118 Z2777 118) 126),(R Z4488 u91 91)⟩,⟨⟨Z1005,(R (R Z5642 u90 90) u127 127),Z1005,Z1005⟩,⟨Z2048,(R Z7329 u16 16),Z2048,Z2048⟩,(R u124 (R u92 Z3098 92) 124),Z4815⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4827 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1065,(R Z5658 u91 91),Z1065,Z1065⟩,⟨Z2053,(R Z7340 u16 16),Z2053,Z2053⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R u65 Z221 65),(R Z5007 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1192,Z6056,Z1192,Z1192⟩,⟨(R u107 Z2240 107),(R Z7600 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3578⟩,⟨⟨Z383,(R Z5323 u84 84),Z383,Z383⟩,⟨Z1489,Z6742,Z1489,Z1489⟩,(R u49 Z2525 49),Z3984⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z5458,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1850,(R Z7007 u94 94),Z1850,Z1850⟩,Z2795,Z4524⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4858 u127 127),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1106,Z5721,Z1106,Z1106⟩,⟨Z2069,Z7412,Z2069,Z2069⟩,Z3372⟩,⟨⟨(R u78 Z287 78),(R (R Z5053 u76 76) u127 127),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1222 u32 32),(R Z6244 u16 16),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨(R u45 Z2308 45),(R Z7703 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3672⟩,⟨⟨Z402,(R (R Z5348 u84 84) u90 90),Z402,Z402⟩,⟨Z1584,(R Z6809 u94 94),Z1584,Z1584⟩,(R u49 Z2579 49),(R Z4100 u76 76)⟩,⟨⟨(R u78 Z805 78),(R (R Z5509 u90 90) u91 91),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1887,(R Z7138 u94 94),Z1887,Z1887⟩,(R Z2838 u127 127),Z4660⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4897 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1154,Z5798,Z1154,Z1154⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7442,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3462⟩,⟨⟨Z333,Z5218,Z333,Z333⟩,⟨Z1255,(R Z6366 u94 94),Z1255,Z1255⟩,(R u45 Z2334 45),Z3758⟩,⟨⟨(R u78 Z492 78),(R Z5392 u84 84),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u96 (R u92 Z1657 92) 96),(R Z6892 u94 94),(R u96 (R u92 Z1657 92) 96),(R u96 (R u92 Z1657 92) 96)⟩,(R Z2652 u60 60),Z4240⟩,⟨⟨Z907,Z5537,Z907,Z907⟩,⟨(R Z1969 u54 54),Z7215,(R Z1969 u54 54),(R Z1969 u54 54)⟩,Z2872,(R Z4768 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z4954 u76 76) u91 91),Z141,Z141⟩,⟨Z1176,(R Z5859 u127 127),Z1176,Z1176⟩,⟨(R u43 Z2214 43),Z7514,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3517⟩,⟨⟨Z356,Z5260,Z356,Z356⟩,⟨Z1324,(R Z6460 u94 94),Z1324,Z1324⟩,(R u49 Z2496 49),Z3847⟩,⟨⟨Z618,Z5426,Z618,Z618⟩,⟨Z1771,Z6959,Z1771,Z1771⟩,(R u118 (R u113 Z2714 113) 118),Z4380⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R Z5604 u90 90),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z2021,(R Z7307 u16 16),Z2021,Z2021⟩,(R u126 Z2978 126),(R (R Z4798 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4832 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1089 u81 81),(R (R Z5679 u91 91) u127 127),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z2057,(R (R Z7362 u16 16) u94 94),Z2057,Z2057⟩,(R u64 Z3216 64)⟩,⟨⟨(R u65 Z232 65),(R (R Z5028 u76 76) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1196,(R Z6108 u16 16),Z1196,Z1196⟩,⟨(R u43 Z2244 43),(R Z7634 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3609⟩,⟨⟨Z387,(R Z5329 u84 84),Z387,Z387⟩,⟨(R Z1513 u94 94),(R Z6773 u16 16),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u49 Z2532 49),(R Z4004 u91 91)⟩,⟨⟨Z724,Z5473,Z724,Z724⟩,⟨Z1863,(R Z7062 u16 16),Z1863,Z1863⟩,Z2811,(R Z4552 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4872,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1124,(R Z5731 u127 127),Z1124,Z1124⟩,⟨Z2081,Z7417,Z2081,Z2081⟩,Z3395⟩,⟨⟨(R u78 Z293 78),(R (R Z5196 u84 84) u91 91),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1226 u32 32),(R (R Z6260 u16 16) u94 94),(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨(R u109 Z2319 109),(R Z7777 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3707⟩,⟨⟨Z406,(R (R Z5359 u84 84) u91 91),Z406,Z406⟩,⟨Z1588,Z6823,Z1588,Z1588⟩,(R u113 Z2604 113),(R Z4108 u76 76)⟩,⟨⟨(R u96 (R u78 Z817 78) 96),(R Z5514 u90 90),(R u96 (R u78 Z817 78) 96),(R u96 (R u78 Z817 78) 96)⟩,⟨(R u45 Z1892 45),Z7152,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2846,(R Z4692 u127 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4932 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1159,(R Z5813 u127 127),Z1159,Z1159⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7456 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3467⟩,⟨⟨Z340,Z5224,Z340,Z340⟩,⟨Z1279,(R Z6414 u94 94),Z1279,Z1279⟩,(R u45 (R u43 Z2395 43) 45),Z3763⟩,⟨⟨(R u43 Z519 43),(R Z5399 u84 84),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6923 u16 16) u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2660,(R Z4296 u84 84)⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z5572,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u118 Z1981 118),Z7246,(R u118 Z1981 118),(R u118 Z1981 118)⟩,(R Z2891 u128 128),Z4779⟩⟩,⟨⟨⟨Z161,(R Z4962 u76 76),Z161,Z161⟩,⟨Z1180,Z5978,Z1180,Z1180⟩,⟨(R u43 Z2225 43),(R Z7534 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3524⟩,⟨⟨Z363,Z5288,Z363,Z363⟩,⟨Z1371,Z6476,Z1371,Z1371⟩,(R u113 Z2507 113),Z3866⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5435 u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1781,Z6965,Z1781,Z1781⟩,(R u113 Z2726 113),Z4408⟩,⟨⟨Z992,(R Z5621 u90 90),Z992,Z992⟩,⟨Z2032,(R Z7320 u16 16),Z2032,Z2032⟩,(R u124 (R u107 Z3028 107) 124),Z4802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4838 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1094 u81 81),(R Z5689 u91 91),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z2061,(R (R Z7368 u16 16) u94 94),Z2061,Z2061⟩,(R u64 (R (R (R Z3286 u32 32) u60 60) u62 62) 64)⟩,⟨⟨Z247,(R Z5037 u76 76),Z247,Z247⟩,⟨Z1200,Z6122,Z1200,Z1200⟩,⟨(R u43 Z2251 43),(R Z7654 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3635⟩,⟨⟨Z392,(R Z5334 u84 84),Z392,Z392⟩,⟨(R Z1517 u94 94),(R Z6784 u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u118 (R u113 Z2553 113) 118),Z4036⟩,⟨⟨(R Z749 u16 16),Z5489,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1875,(R Z7073 u94 94),Z1875,Z1875⟩,Z2819,(R Z4620 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4879,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u118 Z1134 118),(R Z5742 u127 127),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2094,(R Z7425 u94 94),Z2094,Z2094⟩,Z3418⟩,⟨⟨Z308,(R Z5204 u84 84),Z308,Z308⟩,⟨(R u96 Z1236 96),Z6304,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u109 Z2323 109),(R Z7788 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3719⟩,⟨⟨(R u65 Z434 65),(R Z5369 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1592,(R Z6850 u94 94),Z1592,Z1592⟩,(R u113 Z2614 113),Z4200⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5520 u90 90) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1925 109),(R (R Z7179 u16 16) u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2850,(R (R Z4735 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4943 u76 76) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1163,Z5824,Z1163,Z1163⟩,⟨Z2177,Z7489,Z2177,Z2177⟩,Z3493⟩,⟨⟨Z347,(R Z5240 u90 90),Z347,Z347⟩,⟨(R (R Z1305 u81 81) u90 90),Z6422,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,Z2435,Z3794⟩,⟨⟨(R u43 Z531 43),(R Z5408 u84 84),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6935,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u124 Z2668 124),(R Z4324 u91 91)⟩,⟨⟨Z941,(R Z5580 u127 127),Z941,Z941⟩,⟨(R Z1991 u110 110),(R Z7294 u16 16),(R Z1991 u110 110),(R Z1991 u110 110)⟩,(R u113 Z2928 113),(R (R Z4786 u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4975 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1184,Z6007,Z1184,Z1184⟩,⟨(R u107 Z2230 107),Z7571,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3547⟩,⟨⟨Z372,(R Z5306 u127 127),Z372,Z372⟩,⟨(R Z1385 u28 28),(R Z6590 u94 94),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u113 Z2512 113),Z3881⟩,⟨⟨(R u109 Z663 109),(R (R Z5442 u90 90) u127 127),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u107 Z1815 107),Z6979,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u126 (R u118 Z2771 118) 126),(R (R Z4468 u90 90) u127 127)⟩,⟨⟨Z999,(R Z5634 u90 90),Z999,Z999⟩,⟨Z2044,(R Z7325 u16 16),Z2044,Z2044⟩,(R u124 (R u92 Z3087 92) 124),Z4809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4848 u91 91) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1098,(R (R Z5697 u91 91) u127 127),Z1098,Z1098⟩,⟨Z2065,(R Z7402 u94 94),Z2065,Z2065⟩,Z3327⟩,⟨⟨(R u78 Z275 78),(R Z5043 u76 76),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1208,Z6182,Z1208,Z1208⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7661,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3654⟩,⟨⟨Z396,(R (R Z5341 u84 84) u90 90),Z396,Z396⟩,⟨(R (R Z1544 u14 14) u62 62),(R Z6797 u94 94),(R (R Z1544 u14 14) u62 62),(R (R Z1544 u14 14) u62 62)⟩,(R u113 Z2557 113),(R Z4068 u76 76)⟩,⟨⟨Z772,(R Z5498 u127 127),Z772,Z772⟩,⟨Z1882,Z7099,Z1882,Z1882⟩,(R Z2834 u127 127),Z4636⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4889,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1148,Z5789,Z1148,Z1148⟩,⟨Z2098,Z7431,Z2098,Z2098⟩,Z3436⟩,⟨⟨Z323,Z5211,Z323,Z323⟩,⟨Z1243,Z6326,Z1243,Z1243⟩,(R u109 Z2327 109),Z3733⟩,⟨⟨Z459,(R Z5385 u84 84),Z459,Z459⟩,⟨(R u96 Z1606 96),Z6863,(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2628,Z4220⟩,⟨⟨Z899,(R (R Z5531 u91 91) u127 127),Z899,Z899⟩,⟨Z1950,(R Z7193 u94 94),Z1950,Z1950⟩,(R u64 Z2860 64),(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4948 u76 76) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,(R Z5842 u127 127),Z1167,Z1167⟩,⟨(R Z2203 u110 110),Z7501,(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3500⟩,⟨⟨Z351,(R Z5247 u91 91),Z351,Z351⟩,⟨Z1314,Z6438,Z1314,Z1314⟩,(R u49 Z2490 49),Z3818⟩,⟨⟨(R Z587 u16 16),(R Z5419 u91 91),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1754,Z6941,Z1754,Z1754⟩,(R u49 Z2694 49),Z4356⟩,⟨⟨Z962,(R (R Z5593 u90 90) u91 91),Z962,Z962⟩,⟨Z2015,(R Z7301 u16 16),Z2015,Z2015⟩,Z2946,(R Z4791 u84 84)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4990 u76 76) u90 90) u127 127),Z194,Z194⟩,⟨Z1188,Z6042,Z1188,Z1188⟩,⟨(R u107 Z2235 107),(R Z7579 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3559⟩,⟨⟨(R Z379 u16 16),(R Z5318 u84 84),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1471,Z6719,Z1471,Z1471⟩,(R u113 Z2518 113),Z3886⟩,⟨⟨(R u78 Z702 78),(R Z5450 u91 91),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u107 Z1828 107),(R Z7002 u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u126 (R u118 Z2778 118) 126),(R Z4496 u91 91)⟩,⟨⟨Z1008,(R Z5643 u90 90),Z1008,Z1008⟩,⟨Z2049,(R Z7330 u16 16),Z2049,Z2049⟩,(R (R u124 Z3099 124) u128 128),Z4821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4829 u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1068,(R Z5659 u91 91),Z1068,Z1068⟩,⟨Z2054,(R (R Z7344 u16 16) u94 94),Z2054,Z2054⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R u65 Z225 65),(R Z5008 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1193,(R Z6066 u94 94),Z1193,Z1193⟩,⟨(R u107 Z2241 107),(R Z7602 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3591⟩,⟨⟨Z384,(R (R Z5326 u84 84) u127 127),Z384,Z384⟩,⟨Z1492,Z6758,Z1492,Z1492⟩,(R u49 Z2526 49),(R Z3988 u84 84)⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),Z5459,(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨Z1853,(R Z7054 u16 16),Z1853,Z1853⟩,Z2796,Z4532⟩⟩,⟨⟨⟨Z35,Z4868,Z35,Z35⟩,⟨Z1107,(R Z5724 u127 127),Z1107,Z1107⟩,⟨Z2076,(R Z7414 u94 94),Z2076,Z2076⟩,Z3375⟩,⟨⟨(R u78 Z288 78),(R Z5193 u84 84),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R Z1223 u32 32),(R Z6246 u16 16),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨(R u45 Z2310 45),(R Z7770 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3675⟩,⟨⟨Z403,(R (R (R Z5351 u84 84) u90 90) u127 127),Z403,Z403⟩,⟨Z1585,Z6810,Z1585,Z1585⟩,(R u49 Z2588 49),(R Z4104 u76 76)⟩,⟨⟨(R u96 (R u78 Z806 78) 96),(R Z5510 u90 90),(R u96 (R u78 Z806 78) 96),(R u96 (R u78 Z806 78) 96)⟩,⟨Z1888,(R Z7139 u94 94),Z1888,Z1888⟩,(R Z2839 u127 127),(R Z4672 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4900 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1155,Z5803,Z1155,Z1155⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7453 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3463⟩,⟨⟨Z334,(R Z5221 u127 127),Z334,Z334⟩,⟨Z1275,(R Z6368 u94 94),Z1275,Z1275⟩,(R u45 (R u43 Z2383 43) 45),Z3759⟩,⟨⟨(R u78 Z503 78),(R Z5393 u84 84),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u96 Z1659 96),(R Z6917 u16 16),(R u96 Z1659 96),(R u96 Z1659 96)⟩,(R Z2653 u60 60),(R Z4252 u127 127)⟩,⟨⟨Z908,Z5538,Z908,Z908⟩,⟨(R u118 Z1972 118),Z7227,(R u118 Z1972 118),(R u118 Z1972 118)⟩,(R u118 Z2878 118),Z4769⟩⟩,⟨⟨⟨Z154,(R Z4955 u76 76),Z154,Z154⟩,⟨Z1177,(R Z5865 u127 127),Z1177,Z1177⟩,⟨(R u43 Z2222 43),(R Z7531 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3519⟩,⟨⟨Z357,Z5263,Z357,Z357⟩,⟨Z1325,Z6464,Z1325,Z1325⟩,(R u49 Z2499 49),Z3848⟩,⟨⟨(R u45 Z634 45),Z5427,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1774,Z6960,Z1774,Z1774⟩,(R u113 Z2718 113),Z4388⟩,⟨⟨(R (R (R Z986 u81 81) u84 84) u91 91),(R (R Z5607 u90 90) u127 127),(R (R (R Z986 u81 81) u84 84) u91 91),(R (R (R Z986 u81 81) u84 84) u91 91)⟩,⟨Z2022,(R Z7308 u16 16),Z2022,Z2022⟩,(R u126 (R u124 Z2983 124) 126),Z4799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4833 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1090 u81 81),(R Z5681 u91 91),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z2058,(R (R Z7364 u16 16) u94 94),Z2058,Z2058⟩,(R u64 Z3220 64)⟩,⟨⟨(R u65 Z233 65),(R Z5030 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1197,Z6112,Z1197,Z1197⟩,⟨(R u43 Z2246 43),Z7641,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3613⟩,⟨⟨Z388,(R Z5331 u84 84),Z388,Z388⟩,⟨(R Z1514 u94 94),Z6779,(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u118 (R u113 Z2549 113) 118),Z4008⟩,⟨⟨(R Z746 u16 16),Z5476,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1866,(R Z7065 u16 16),Z1866,Z1866⟩,Z2812,Z4592⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4875 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u118 Z1125 118),Z5734,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z2082,Z7418,Z2082,Z2082⟩,Z3399⟩,⟨⟨Z296,(R Z5197 u84 84),Z296,Z296⟩,⟨(R Z1227 u32 32),Z6298,(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨(R u109 Z2320 109),(R Z7779 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3708⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5362 u84 84) u91 91) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1589,Z6824,Z1589,Z1589⟩,(R u113 Z2605 113),(R (R Z4120 u76 76) u127 127)⟩,⟨⟨(R u96 (R u78 Z819 78) 96),(R Z5515 u90 90),(R u96 (R u78 Z819 78) 96),(R u96 (R u78 Z819 78) 96)⟩,⟨Z1913,Z7160,Z1913,Z1913⟩,Z2847,Z4696⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4933 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1160,Z5818,Z1160,Z1160⟩,⟨Z2155,(R Z7458 u94 94),Z2155,Z2155⟩,Z3488⟩,⟨⟨Z343,Z5230,Z343,Z343⟩,⟨(R (R (R Z1301 u81 81) u90 90) u91 91),(R Z6416 u94 94),(R (R (R Z1301 u81 81) u90 90) u91 91),(R (R (R Z1301 u81 81) u90 90) u91 91)⟩,(R u109 (R u107 Z2409 107) 109),Z3764⟩,⟨⟨(R u43 Z522 43),(R (R Z5402 u84 84) u127 127),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6927 u16 16),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u124 Z2662 124),(R Z4300 u84 84)⟩,⟨⟨(R (R (R Z933 u81 81) u84 84) u90 90),Z5573,(R (R (R Z933 u81 81) u84 84) u90 90),(R (R (R Z933 u81 81) u84 84) u90 90)⟩,⟨Z1982,(R Z7257 u94 94),Z1982,Z1982⟩,Z2893,Z4780⟩⟩,⟨⟨⟨Z164,(R (R Z4965 u76 76) u127 127),Z164,Z164⟩,⟨Z1181,Z5984,Z1181,Z1181⟩,⟨(R u107 Z2226 107),(R Z7536 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3540⟩,⟨⟨Z365,(R Z5291 u127 127),Z365,Z365⟩,⟨(R Z1381 u28 28),(R Z6572 u94 94),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u113 Z2508 113),Z3868⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5437 u90 90),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1782,(R Z6973 u94 94),Z1782,Z1782⟩,(R u126 (R u118 Z2762 118) 126),(R Z4420 u127 127)⟩,⟨⟨Z993,(R Z5626 u90 90),Z993,Z993⟩,⟨Z2035,(R Z7321 u16 16),Z2035,Z2035⟩,(R u124 (R u107 Z3033 107) 124),Z4804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4843 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,(R (R Z5692 u91 91) u127 127),Z1095,Z1095⟩,⟨Z2062,(R Z7374 u16 16),Z2062,Z2062⟩,Z3318⟩,⟨⟨Z263,(R Z5038 u76 76),Z263,Z263⟩,⟨Z1201,Z6140,Z1201,Z1201⟩,⟨(R u107 Z2270 107),(R Z7655 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3639⟩,⟨⟨Z393,(R Z5335 u84 84),Z393,Z393⟩,⟨Z1524,Z6787,Z1524,Z1524⟩,(R u118 (R u113 Z2554 113) 118),(R Z4048 u127 127)⟩,⟨⟨Z750,Z5490,Z750,Z750⟩,⟨Z1876,Z7074,Z1876,Z1876⟩,Z2820,Z4624⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4884,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u118 Z1137 118),Z5743,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2095,Z7426,Z2095,Z2095⟩,Z3432⟩,⟨⟨Z309,(R (R Z5207 u84 84) u127 127),Z309,Z309⟩,⟨Z1237,(R Z6314 u94 94),Z1237,Z1237⟩,(R u109 Z2324 109),Z3721⟩,⟨⟨(R u65 Z440 65),(R (R Z5372 u84 84) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1594 u32 32),(R Z6851 u94 94),(R Z1594 u32 32),(R Z1594 u32 32)⟩,(R u113 Z2616 113),(R Z4204 u90 90)⟩,⟨⟨Z883,(R Z5521 u91 91),Z883,Z883⟩,⟨(R u109 Z1931 109),Z7189,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u64 Z2857 64),(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4944 u76 76) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1164,(R Z5827 u127 127),Z1164,Z1164⟩,⟨Z2178,Z7490,Z2178,Z2178⟩,Z3495⟩,⟨⟨Z348,(R Z5242 u90 90),Z348,Z348⟩,⟨(R (R Z1306 u81 81) u91 91),Z6426,(R (R Z1306 u81 81) u91 91),(R (R Z1306 u81 81) u91 91)⟩,(R Z2457 u16 16),Z3795⟩,⟨⟨(R u107 Z551 107),(R (R Z5411 u84 84) u127 127),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1731,(R Z6937 u94 94),Z1731,Z1731⟩,(R u124 Z2671 124),Z4328⟩,⟨⟨Z957,(R Z5583 u127 127),Z957,Z957⟩,⟨Z2002,(R Z7295 u16 16),Z2002,Z2002⟩,(R u113 Z2934 113),(R (R Z4787 u84 84) u91 91)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4978 u76 76) u127 127),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1185,Z6008,Z1185,Z1185⟩,⟨(R u107 Z2232 107),Z7572,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3553⟩,⟨⟨(R Z375 u16 16),(R (R Z5314 u84 84) u90 90),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1466,Z6608,Z1466,Z1466⟩,(R u113 Z2513 113),Z3883⟩,⟨⟨(R u109 Z664 109),(R Z5443 u91 91),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u107 Z1818 107),Z6980,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u126 (R u118 Z2774 118) 126),(R Z4472 u91 91)⟩,⟨⟨Z1001,(R (R Z5637 u90 90) u127 127),Z1001,Z1001⟩,⟨Z2046,(R Z7326 u16 16),Z2046,Z2046⟩,(R u124 (R u92 Z3093 92) 124),(R Z4812 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4853,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1100,(R Z5698 u91 91),Z1100,Z1100⟩,⟨Z2066,Z7403,Z2066,Z2066⟩,Z3339⟩,⟨⟨(R u78 Z281 78),(R (R Z5046 u76 76) u127 127),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1211,(R Z6234 u16 16),Z1211,Z1211⟩,⟨(R u45 Z2299 45),Z7667,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3656⟩,⟨⟨Z397,(R (R Z5343 u84 84) u90 90),Z397,Z397⟩,⟨(R (R (R Z1545 u14 14) u32 32) u62 62),Z6800,(R (R (R Z1545 u14 14) u32 32) u62 62),(R (R (R Z1545 u14 14) u32 32) u62 62)⟩,(R u113 Z2558 113),(R (R Z4076 u76 76) u91 91)⟩,⟨⟨Z773,Z5499,Z773,Z773⟩,⟨Z1884,(R Z7109 u94 94),Z1884,Z1884⟩,(R Z2835 u127 127),(R Z4648 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4890,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1149,Z5791,Z1149,Z1149⟩,⟨Z2099,Z7432,Z2099,Z2099⟩,Z3437⟩,⟨⟨Z328,Z5214,Z328,Z328⟩,⟨(R u96 Z1247 96),Z6328,(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R (R u109 Z2328 109) u110 110),Z3735⟩,⟨⟨Z475,(R Z5386 u84 84),Z475,Z475⟩,⟨Z1612,Z6869,Z1612,Z1612⟩,(R Z2649 u60 60),Z4224⟩,⟨⟨Z904,Z5533,Z904,Z904⟩,⟨Z1961,Z7200,Z1961,Z1961⟩,(R u118 Z2867 118),(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4951 u76 76) u84 84) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1168,Z5843,Z1168,Z1168⟩,⟨(R Z2204 u110 110),(R Z7503 u94 94),(R Z2204 u110 110),(R Z2204 u110 110)⟩,Z3501⟩,⟨⟨Z352,(R Z5253 u91 91),Z352,Z352⟩,⟨Z1315,Z6440,Z1315,Z1315⟩,(R u49 Z2491 49),Z3823⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z5420,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1755,Z6943,Z1755,Z1755⟩,(R u118 (R u113 Z2708 113) 118),(R Z4368 u127 127)⟩,⟨⟨Z981,(R (R Z5594 u90 90) u91 91),Z981,Z981⟩,⟨Z2017,(R Z7302 u16 16),Z2017,Z2017⟩,(R (R Z2968 u60 60) u62 62),(R Z4792 u84 84)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4997 u76 76) u91 91),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1189,Z6044,Z1189,Z1189⟩,⟨(R u107 Z2236 107),(R Z7597 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3572⟩,⟨⟨Z380,(R Z5319 u84 84),Z380,Z380⟩,⟨Z1472,(R Z6722 u94 94),Z1472,Z1472⟩,(R u113 (R Z2521 u81 81) 113),Z3887⟩,⟨⟨(R u78 Z708 78),(R (R Z5453 u91 91) u127 127),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1833,(R Z7003 u94 94),Z1833,Z1833⟩,(R u126 (R u118 Z2780 118) 126),(R Z4500 u91 91)⟩,⟨⟨Z1044,(R (R Z5649 u90 90) u127 127),Z1044,Z1044⟩,⟨Z2050,(R Z7332 u16 16),Z2050,Z2050⟩,Z3105,Z4822⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19205 ok19205)
