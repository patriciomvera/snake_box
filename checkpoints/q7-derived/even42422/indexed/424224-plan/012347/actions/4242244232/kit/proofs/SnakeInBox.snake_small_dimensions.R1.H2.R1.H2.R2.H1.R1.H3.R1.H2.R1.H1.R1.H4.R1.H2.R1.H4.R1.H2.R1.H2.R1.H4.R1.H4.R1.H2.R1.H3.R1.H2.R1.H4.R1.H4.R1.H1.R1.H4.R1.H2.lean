import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1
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
private def s29364 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 205117) (lf 3589) (lf 3589)) (node (lf 84613) (lf 8954167179147280) (lf 84613) (lf 84613)) (node (lf 14114132549) (lf 29982015556) (lf 14114132549) (lf 14114132549)) (node (lf 64342693) (lf 22027460644) (lf 64342693) (lf 64342693))) (node (node (lf 27017941639) (lf 205711) (lf 27017941639) (lf 27017941639)) (node (lf 50155151) (lf 8950595645378590) (lf 50155151) (lf 50155151)) (node (lf 8389164252630158) (lf 28371355696) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 25166254492750) (lf 13493731358776) (lf 25166254492750) (lf 25166254492750))) (node (node (lf 54862479) (lf 13424770706476) (lf 54862479) (lf 54862479)) (node (lf 17068599) (lf 7050093540704314) (lf 17068599) (lf 17068599)) (node (lf 108231) (lf 7330049980126216) (lf 108231) (lf 108231)) (lf 33356411)) (node (node (lf 7612490269927560) (lf 14595960645708) (lf 7612490269927560) (lf 7612490269927560)) (node (lf 50165407) (lf 8881882610581582) (lf 50165407) (lf 50165407)) (node (lf 113365) (lf 12664263700500) (lf 113365) (lf 113365)) (lf 200969))) (node (node (node (lf 99975) (lf 214345) (lf 99975) (lf 99975)) (node (lf 60640903) (lf 7190414149841944) (lf 60640903) (lf 60640903)) (node (lf 8177645701663940) (lf 15350793013284) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 27577929) (lf 8319476771639332) (lf 27577929) (lf 27577929))) (node (node (lf 44899979) (lf 210303) (lf 44899979) (lf 44899979)) (node (lf 7933290003) (lf 6768204365984812) (lf 7933290003) (lf 7933290003)) (node (lf 30253883081) (lf 16247775352888) (lf 30253883081) (lf 30253883081)) (node (lf 62773969) (lf 16245742149692) (lf 62773969) (lf 62773969))) (node (node (lf 11415071237) (lf 15419380383788) (lf 11415071237) (lf 11415071237)) (node (lf 8471737883) (lf 8881055292500026) (lf 8471737883) (lf 8471737883)) (node (lf 49753) (lf 7331836686534664) (lf 49753) (lf 49753)) (lf 32827965)) (node (node (lf 82587) (lf 17484863044704) (lf 82587) (lf 82587)) (node (lf 17070649) (lf 28355622920) (lf 17070649) (lf 17070649)) (node (lf 30255981217) (lf 12667242704938) (lf 30255981217) (lf 30255981217)) (lf 208149))) (node (node (node (lf 84613) (lf 221525) (lf 84613) (lf 84613)) (node (lf 10488934528992266) (lf 8880500973279256) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 5984586550283113540) (lf 16385209588774) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 65919723) (lf 14316489170986) (lf 65919723) (lf 65919723))) (node (node (lf 10607664651) (lf 14590444349456) (lf 10607664651) (lf 10607664651)) (node (lf 47008405) (lf 8880503657633836) (lf 47008405) (lf 47008405)) (node (lf 42515) (lf 15972899016766) (lf 42515) (lf 42515)) (lf 8813030826419378)) (node (node (lf 109205) (lf 15419384053818) (lf 109205) (lf 109205)) (node (lf 16793237037) (lf 7895481355115584) (lf 16793237037) (lf 16793237037)) (node (lf 42571) (lf 11701385712654) (lf 42571) (lf 42571)) (lf 6885977045520137278)) (node (node (lf 7824008820894862) (lf 8878300876265488) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 11428729413) (lf 29967802382) (lf 11428729413) (lf 11428729413)) (node (lf 117443) (lf 16241729263666) (lf 117443) (lf 117443)) (lf 204069))) (node (node (node (lf 43851399) (lf 197987) (lf 43851399) (lf 43851399)) (node (lf 14645746219) (lf 6556821374921758) (lf 14645746219) (lf 14645746219)) (node (lf 106063) (lf 16246161070122) (lf 106063) (lf 106063)) (node (lf 66444011) (lf 13081412923440) (lf 66444011) (lf 66444011))) (node (node (lf 41754247) (lf 17476664491032) (lf 41754247) (lf 41754247)) (node (lf 8470687271) (lf 7050093003833398) (lf 8470687271) (lf 8470687271)) (node (lf 7755433910044820) (lf 21510512648) (lf 7755433910044820) (lf 7755433910044820)) (lf 31247927)) (node (node (lf 78361) (lf 15419385626688) (lf 78361) (lf 78361)) (node (lf 17062196767) (lf 8951425916250184) (lf 17062196767) (lf 17062196767)) (node (lf 128715) (lf 11427309964308) (lf 128715) (lf 128715)) (lf 64065)) (node (node (lf 30249665177) (lf 8879675265810448) (lf 30249665177) (lf 30249665177)) (node (lf 8036632797480068) (lf 15352399437844) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 27576901) (lf 14319999819844) (lf 27576901) (lf 27576901)) (lf 207153)))) (node (node (node (node (lf 5639) (lf 211265) (lf 5639) (lf 5639)) (node (lf 13838863879) (lf 7189452077160472) (lf 13838863879) (lf 13838863879)) (node (lf 14114132489) (lf 32002359406) (lf 14114132489) (lf 14114132489)) (node (lf 27577895) (lf 16239836553252) (lf 27577895) (lf 27577895))) (node (node (lf 52765321) (lf 205173) (lf 52765321) (lf 52765321)) (node (lf 25546017934) (lf 8880639217540126) (lf 25546017934) (lf 25546017934)) (node (lf 13040393805) (lf 31193878576) (lf 13040393805) (lf 13040393805)) (node (lf 62772943) (lf 7331843128985656) (lf 62772943) (lf 62772943))) (node (node (lf 54862473) (lf 13217242578988) (lf 54862473) (lf 54862473)) (node (lf 50688695) (lf 7894518477127738) (lf 50688695) (lf 50688695)) (node (lf 126687) (lf 12250336224264) (lf 126687) (lf 126687)) (lf 66451187)) (node (node (lf 15480339) (lf 17482170301516) (lf 15480339) (lf 15480339)) (node (lf 66944695) (lf 8952252160589908) (lf 66944695) (lf 66944695)) (node (lf 114271) (lf 16237689075732) (lf 114271) (lf 114271)) (lf 208137))) (node (node (node (lf 99987) (lf 212301) (lf 99987) (lf 99987)) (node (lf 48582281) (lf 8949632767390744) (lf 48582281) (lf 48582281)) (node (lf 8177645701663880) (lf 16247770109988) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 119527) (lf 22295896102) (lf 119527) (lf 119527))) (node (node (lf 74379) (lf 221567) (lf 74379) (lf 74379)) (node (lf 10774259140674578) (lf 8949635451745324) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 54894225) (lf 28374507580) (lf 54894225) (lf 54894225)) (node (lf 32005804240) (lf 16798721298492) (lf 32005804240) (lf 32005804240))) (node (node (lf 18977856170500) (lf 13426115510326) (lf 18977856170500) (lf 18977856170500)) (node (lf 16524801579) (lf 7191381591232576) (lf 16524801579) (lf 16524801579)) (node (lf 45593) (lf 8599298724896776) (lf 45593) (lf 45593)) (lf 34023009005)) (node (node (lf 113301) (lf 7891764060893200) (lf 113301) (lf 113301)) (node (lf 25954185889) (lf 14527762571272) (lf 25954185889) (lf 25954185889)) (node (lf 15491736379552) (lf 16790411339818) (lf 15491736379552) (lf 15491736379552)) (lf 217369))) (node (node (node (lf 69127) (lf 221527) (lf 69127) (lf 69127)) (node (lf 49109675) (lf 7895888303269912) (lf 49109675) (lf 49109675)) (node (lf 11688645605233732) (lf 14524550246442) (lf 11688645605233732) (lf 11688645605233732)) (node (lf 62772939) (lf 12667216490538) (lf 62772939) (lf 62772939))) (node (node (lf 9505144613903882) (lf 17339223439376) (lf 9505144613903882) (lf 9505144613903882)) (node (lf 64320165) (lf 8951009841290284) (lf 64320165) (lf 64320165)) (node (lf 108179) (lf 16797534316612) (lf 108179) (lf 108179)) (lf 34021435093)) (node (node (lf 14433815) (lf 17480968371258) (lf 14433815) (lf 14433815)) (node (lf 21732014455354) (lf 8881056097806400) (lf 21732014455354) (lf 21732014455354)) (node (lf 114397) (lf 13488094214158) (lf 114397) (lf 114397)) (lf 17557085609182)) (node (node (lf 50676383) (lf 7893825645210640) (lf 50676383) (lf 50676383)) (node (lf 5840189336398889988) (lf 15350787246094) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 118467) (lf 14318389207096) (lf 118467) (lf 118467)) (lf 200999))) (node (node (node (lf 3359904263) (lf 201065) (lf 3359904263) (lf 3359904263)) (node (lf 14645746213) (lf 8949358694788126) (lf 14645746213) (lf 14645746213)) (node (lf 14918915599) (lf 16795916888106) (lf 14918915599) (lf 14918915599)) (node (lf 66444005) (lf 26324531248) (lf 66444005) (lf 66444005))) (node (node (lf 7258857692533894) (lf 12528168758302) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 5588619561984085014) (lf 8879680366084150) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 48729) (lf 16239307053064) (lf 48729) (lf 48729)) (lf 64868023)) (node (node (lf 9857674860046344) (lf 17480969944128) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 11197297584796702) (lf 7473270497516620) (lf 11197297584796702) (lf 11197297584796702)) (node (lf 25475669) (lf 6485626654315540) (lf 25475669) (lf 25475669)) (lf 199555)) (node (node (lf 22051) (lf 8950593766330384) (lf 22051) (lf 22051)) (node (lf 27037191) (lf 29973626916) (lf 27037191) (lf 27037191)) (node (lf 28625445) (lf 16248977021032) (lf 28625445) (lf 28625445)) (lf 202035)))) (node (node (node (node (lf 69253) (lf 198981) (lf 69253) (lf 69253)) (node (lf 10351222038742022) (lf 8878301950007320) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 5912387943877871624) (lf 15347303339044) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62771943) (lf 13491047004196) (lf 62771943) (lf 62771943))) (node (node (lf 11279883) (lf 213369) (lf 11279883) (lf 11279883)) (node (lf 31993711758) (lf 8881876168130590) (lf 31993711758) (lf 31993711758)) (node (lf 13040393745) (lf 32804497456) (lf 13040393745) (lf 13040393745)) (node (lf 122599) (lf 16243326221372) (lf 122599) (lf 122599))) (node (node (lf 13380115) (lf 14044990838828) (lf 13380115) (lf 13380115)) (node (lf 48590489) (lf 8880230658773050) (lf 48590489) (lf 48590489)) (node (lf 126615) (lf 13074970474504) (lf 126615) (lf 126615)) (lf 66975467)) (node (node (lf 79499) (lf 17345008171086) (lf 79499) (lf 79499)) (node (lf 98881) (lf 15343537888264) (lf 98881) (lf 98881)) (node (lf 48671) (lf 22053681188) (lf 48671) (lf 48671)) (lf 215313))) (node (node (node (lf 9703941) (lf 213327) (lf 9703941) (lf 9703941)) (node (lf 61174437) (lf 7472301445513240) (lf 61174437) (lf 61174437)) (node (lf 28089931) (lf 28363481126) (lf 28089931) (lf 28089931)) (node (lf 61197001) (lf 14315952306214) (lf 61197001) (lf 61197001))) (node (node (lf 88721) (lf 13423421184016) (lf 88721) (lf 88721)) (node (lf 49112723) (lf 7472304129867820) (lf 49112723) (lf 49112723)) (node (lf 30253882001) (lf 31703737916) (lf 30253882001) (lf 30253882001)) (node (lf 124531) (lf 8390123883911230) (lf 124531) (lf 124531))) (node (node (lf 55913107) (lf 17343528368182) (lf 55913107) (lf 55913107)) (node (lf 33738815147) (lf 8880231464079424) (lf 33738815147) (lf 33738815147)) (node (lf 59093705) (lf 12665895809038) (lf 59093705) (lf 59093705)) (lf 34022746332)) (node (node (lf 10069198377858070) (lf 6555170228419600) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 50691232) (lf 16246152157192) (lf 50691232) (lf 50691232)) (node (lf 58981) (lf 25543343152) (lf 58981) (lf 58981)) (lf 213279))) (node (node (node (lf 10231303) (lf 221531) (lf 10231303) (lf 10231303)) (node (lf 61691531) (lf 8952244107526168) (lf 61691531) (lf 61691531)) (node (lf 62233291) (lf 14525355555882) (lf 62233291) (lf 62233291)) (node (lf 8812479994762410) (lf 14316489177130) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 38084231) (lf 13423423281176) (lf 38084231) (lf 38084231)) (node (lf 32797451428) (lf 8881878047178796) (lf 32797451428) (lf 32797451428)) (node (lf 6128983214411523140) (lf 16799286225004) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 66448101)) (node (node (lf 40185479) (lf 13770118172736) (lf 40185479) (lf 40185479)) (node (lf 8740697655) (lf 8954173621598272) (lf 8740697655) (lf 8740697655)) (node (lf 113307) (lf 16374323247118) (lf 113307) (lf 113307)) (lf 8989227831901374)) (node (node (lf 30249665183) (lf 7894100523119632) (lf 30249665183) (lf 30249665183)) (node (lf 27567426181) (lf 29972572180) (lf 27567426181) (lf 27567426181)) (node (lf 120483) (lf 25543343164) (lf 120483) (lf 120483)) (lf 208167))) (node (node (node (lf 9290325648739332) (lf 200045) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 62216869) (lf 7050089782607902) (lf 62216869) (lf 62216869)) (node (lf 6020685853485732878) (lf 24717848624) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 66443949) (lf 31972685872) (lf 66443949) (lf 66443949))) (node (node (lf 10884489743) (lf 13765814292510) (lf 10884489743) (lf 10884489743)) (node (lf 25683650215) (lf 8880504999811126) (lf 25683650215) (lf 25683650215)) (node (lf 36375) (lf 11288263542792) (lf 36375) (lf 36375)) (lf 61033)) (node (node (lf 9857679021582344) (lf 14595423774792) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 34276212411) (lf 7895895282591820) (lf 34276212411) (lf 34276212411)) (node (lf 32815701) (lf 8315214016566292) (lf 32815701) (lf 32815701)) (lf 204035)) (node (node (lf 87715) (lf 7895474912664592) (lf 87715) (lf 87715)) (node (lf 60661447) (lf 55394352) (lf 60661447) (lf 60661447)) (node (lf 62247653) (lf 11704335356964) (lf 62247653) (lf 62247653)) (lf 214327)))) (node (node (node (node (lf 99973) (lf 206149) (lf 99973) (lf 99973)) (node (lf 48057991) (lf 8878989144779800) (lf 48057991) (lf 48057991)) (node (lf 28104297097) (lf 15349182394404) (lf 28104297097) (lf 28104297097)) (node (lf 64872167) (lf 16377276037156) (lf 64872167) (lf 64872167))) (node (node (lf 79499) (lf 221561) (lf 79499) (lf 79499)) (node (lf 40815056912) (lf 7471616935095340) (lf 40815056912) (lf 40815056912)) (node (lf 13040390673) (lf 16385212734514) (lf 13040390673) (lf 13040390673)) (node (lf 66969323) (lf 16244131530812) (lf 66969323) (lf 66969323))) (node (node (lf 47003283) (lf 14594746656812) (lf 47003283) (lf 47003283)) (node (lf 50688665) (lf 8950874281383994) (lf 50688665) (lf 50688665)) (node (lf 23374409) (lf 16236078462984) (lf 23374409) (lf 23374409)) (lf 8954181570909370)) (node (node (lf 49102491) (lf 17345813477460) (lf 49102491) (lf 49102491)) (node (lf 8740696625) (lf 14522662278152) (lf 8740696625) (lf 8740696625)) (node (lf 114335) (lf 22322116646) (lf 114335) (lf 114335)) (lf 199957))) (node (node (node (lf 18106885) (lf 211285) (lf 18106885) (lf 18106885)) (node (lf 31186832548) (lf 7472851201331224) (lf 31186832548) (lf 31186832548)) (node (lf 61710027) (lf 29974100006) (lf 61710027) (lf 61710027)) (node (lf 28628523) (lf 8316590822030374) (lf 28628523) (lf 28628523))) (node (node (lf 105133) (lf 13770105589776) (lf 105133) (lf 105133)) (node (lf 8527424342803602) (lf 7472853885685804) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 54891153) (lf 32002333756) (lf 54891153) (lf 54891153)) (lf 65923827)) (node (node (lf 40184453) (lf 13768902611002) (lf 40184453) (lf 40184453)) (node (lf 17205014647962) (lf 7895343916161088) (lf 17205014647962) (lf 17205014647962)) (node (lf 48733) (lf 16239308625934) (lf 48733) (lf 48733)) (lf 130687)) (node (node (lf 25677872783) (lf 8947707548285968) (lf 25677872783) (lf 25677872783)) (node (lf 101059) (lf 29972569102) (lf 101059) (lf 101059)) (node (lf 6381115388755739682) (lf 31717382192) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 220447))) (node (node (node (lf 39654023) (lf 215393) (lf 39654023) (lf 39654023)) (node (lf 8200149547) (lf 7470927861274654) (lf 8200149547) (lf 8200149547)) (node (lf 58038981) (lf 14527771484202) (lf 58038981) (lf 58038981)) (node (lf 12815647313021004) (lf 16790399776810) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 54338191) (lf 14182424550424) (lf 54338191) (lf 54338191)) (node (lf 32797444244) (lf 7260786921075766) (lf 32797444244) (lf 32797444244)) (node (lf 32940337861) (lf 10188748761096) (lf 32940337861) (lf 32940337861)) (lf 126583)) (node (node (lf 41758343) (lf 14182435036224) (lf 41758343) (lf 41758343)) (node (lf 17062723127) (lf 7895482428857416) (lf 17062723127) (lf 17062723127)) (node (lf 114331) (lf 14315164835860) (lf 114331) (lf 114331)) (lf 65121)) (node (node (lf 50676369) (lf 7190825392963600) (lf 50676369) (lf 50676369)) (node (lf 8036632798268098) (lf 29969375252) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 8530729332999330) (lf 31717382204) (lf 8530729332999330) (lf 8530729332999330)) (lf 207147))) (node (node (node (lf 9293625259201028) (lf 209261) (lf 9293625259201028) (lf 9293625259201028)) (node (lf 62740135) (lf 7894514719031326) (lf 62740135) (lf 62740135)) (node (lf 32132404879) (lf 55343152) (lf 32132404879) (lf 32132404879)) (node (lf 122479) (lf 16248963387440) (lf 122479) (lf 122479))) (node (node (lf 9575653213215752) (lf 15419376713758) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 8668024526163094) (lf 8881054755629110) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 114393) (lf 7329775102217224) (lf 114393) (lf 114393)) (lf 30724665)) (node (node (lf 7610840062175368) (lf 17344202864712) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 66945727) (lf 8952251086848076) (lf 66945727) (lf 66945727)) (node (lf 66437853) (lf 15962810114068) (lf 66437853) (lf 66437853)) (lf 208131)) (node (node (lf 10280714512909316) (lf 8881049655355408) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 10890808901) (lf 55394364) (lf 10890808901) (lf 10890808901)) (node (lf 64346853) (lf 7330053738222628) (lf 64346853) (lf 64346853)) (lf 202041))))) (node (node (node (node (node (lf 5637) (lf 201023) (lf 5637) (lf 5637)) (node (lf 117413) (lf 6766277536267288) (lf 117413) (lf 117413)) (node (lf 10890807817) (lf 29985161296) (lf 10890807817) (lf 10890807817)) (node (lf 60132005) (lf 13078728564772) (lf 60132005) (lf 60132005))) (node (node (lf 52761223) (lf 209263) (lf 52761223) (lf 52761223)) (node (lf 62750375) (lf 7473126884546590) (lf 62750375) (lf 62750375)) (node (lf 8389164117101710) (lf 29981968432) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 25168269071438) (lf 14318368225336) (lf 25168269071438) (lf 25168269071438))) (node (node (lf 21647138441) (lf 13425307579436) (lf 21647138441) (lf 21647138441)) (node (lf 14970393) (lf 7190831030108218) (lf 14970393) (lf 14970393)) (node (lf 126675) (lf 18269364232) (lf 126675) (lf 126675)) (lf 32831035)) (node (node (lf 79387) (lf 15420594372684) (lf 79387) (lf 79387)) (node (lf 66944699) (lf 8952251355283534) (lf 66944699) (lf 66944699)) (node (lf 66435789) (lf 7331013663420436) (lf 66435789) (lf 66435789)) (lf 201993))) (node (node (node (lf 75403) (lf 216393) (lf 75403) (lf 75403)) (node (lf 48582309) (lf 7471889128649752) (lf 48582309) (lf 48582309)) (node (lf 7614145052117128) (lf 15352403632164) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 27576905) (lf 8390120394250276) (lf 27576905) (lf 27576905))) (node (node (lf 53288587) (lf 211867) (lf 53288587) (lf 53288587)) (node (lf 15450533427) (lf 7471891813004332) (lf 15450533427) (lf 15450533427)) (node (lf 54894281) (lf 29980392508) (lf 54894281) (lf 54894281)) (node (lf 62771921) (lf 16383181627452) (lf 62771921) (lf 62771921))) (node (node (lf 18969802318852) (lf 17477875334188) (lf 18969802318852) (lf 18969802318852)) (node (lf 16525326907) (lf 8881879926227002) (lf 16525326907) (lf 16525326907)) (node (lf 25473561) (lf 8177086256685064) (lf 25473561) (lf 25473561)) (lf 32823869)) (node (node (lf 79509) (lf 17488612752508) (lf 79509) (lf 79509)) (node (lf 17070641) (lf 29966235656) (lf 17070641) (lf 17070641)) (node (lf 15491736383696) (lf 22858987562) (lf 15491736383696) (lf 15491736383696)) (lf 211225))) (node (node (node (lf 100997) (lf 210263) (lf 100997) (lf 100997)) (node (lf 10492234943190562) (lf 8950869717981208) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 11687544482993220) (lf 28364529706) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 62248651) (lf 15965762904106) (lf 62248651) (lf 62248651))) (node (node (lf 4165213703) (lf 14594739316752) (lf 4165213703) (lf 4165213703)) (node (lf 64317093) (lf 8950872402335788) (lf 64317093) (lf 64317093)) (node (lf 109267) (lf 16247776925758) (lf 109267) (lf 109267)) (lf 125557)) (node (node (lf 77335) (lf 17342315427898) (lf 77335) (lf 77335)) (node (lf 16794286637) (lf 8880643780942912) (lf 16794286637) (lf 16794286637)) (node (lf 42523) (lf 12663457341454) (lf 42523) (lf 42523)) (lf 34291445439)) (node (node (lf 7824008685366414) (lf 8948669620967440) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 13578312261) (lf 15349176627214) (lf 13578312261) (lf 13578312261)) (node (lf 117411) (lf 24738035768) (lf 117411) (lf 117411)) (lf 207141))) (node (node (node (lf 52240007) (lf 200035) (lf 52240007) (lf 52240007)) (node (lf 8200149541) (lf 6767927609027614) (lf 8200149541) (lf 8200149541)) (node (lf 10892383815) (lf 16247771682858) (lf 10892383815) (lf 10892383815)) (node (lf 62248653) (lf 16242520911920) (lf 62248653) (lf 62248653))) (node (node (lf 27824823943) (lf 17480959458328) (lf 27824823943) (lf 27824823943)) (node (lf 8470160935) (lf 7190830493237302) (lf 8470160935) (lf 8470160935)) (node (lf 8600134121530516) (lf 21510518792) (lf 8600134121530516) (lf 8600134121530516)) (lf 66973427)) (node (node (lf 3361483273) (lf 17343120734272) (lf 3361483273) (lf 3361483273)) (node (lf 17062194719) (lf 8881881805275208) (lf 17062194719) (lf 17062194719)) (node (lf 104091) (lf 11427313110036) (lf 104091) (lf 104091)) (lf 32817729)) (node (node (lf 7894515137982608) (lf 8950044010512400) (lf 7894515137982608) (lf 7894515137982608)) (node (lf 101959) (lf 15972888006676) (lf 101959) (lf 101959)) (node (lf 27576869) (lf 16244145182788) (lf 27576869) (lf 27576869)) (lf 208177)))) (node (node (node (node (lf 9735) (lf 215361) (lf 9735) (lf 9735)) (node (lf 20210784158726) (lf 7259820821862424) (lf 20210784158726) (lf 20210784158726)) (node (lf 5912387943877872708) (lf 32807665780) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 29150791) (lf 16789594464292) (lf 29150791) (lf 29150791))) (node (node (lf 52769417) (lf 207221) (lf 52769417) (lf 52769417)) (node (lf 31993713830) (lf 8951007962242078) (lf 31993713830) (lf 31993713830)) (node (lf 10892384785) (lf 31730751536) (lf 10892384785) (lf 10892384785)) (node (lf 122603) (lf 8599305167347768) (lf 122603) (lf 122603))) (node (node (lf 54870673) (lf 13426112888876) (lf 54870673) (lf 54870673)) (node (lf 94903) (lf 8879680902955066) (lf 94903) (lf 94903)) (node (lf 114327) (lf 7330599735944200) (lf 114327) (lf 114327)) (lf 66451179)) (node (node (lf 15480331) (lf 17482178690124) (lf 15480331) (lf 15480331)) (node (lf 34275683999) (lf 8954176305952852) (lf 34275683999) (lf 34275683999)) (node (lf 49759) (lf 8599300335509524) (lf 49759) (lf 49759)) (lf 197903))) (node (node (node (lf 6836920372497540) (lf 215373) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 61174439) (lf 7050088977301528) (lf 61174439) (lf 61174439)) (node (lf 8177645701662856) (lf 16385209064484) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 61198025) (lf 12666679619622) (lf 61198025) (lf 61198025))) (node (node (lf 88715) (lf 11221713563664) (lf 88715) (lf 88715)) (node (lf 10774259677545490) (lf 7050091661656108) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 30253882057) (lf 29985120316) (lf 30253882057) (lf 30253882057)) (node (lf 62511312) (lf 16386939738172) (lf 62511312) (lf 62511312))) (node (node (lf 40184467) (lf 14182432414774) (lf 40184467) (lf 40184467)) (node (lf 8471209515) (lf 7261750335934528) (lf 8471209515) (lf 8471209515)) (node (lf 59093717) (lf 8390116636153864) (lf 59093717) (lf 59093717)) (lf 34021432029)) (node (node (lf 29569922196) (lf 8876926486720528) (lf 29569922196) (lf 29569922196)) (node (lf 25953923232) (lf 14311929716744) (lf 25953923232) (lf 25953923232)) (node (lf 15491735330976) (lf 23932724272) (lf 15491735330976) (lf 15491735330976)) (lf 218393))) (node (node (node (lf 3936775) (lf 210267) (lf 3936775) (lf 3936775)) (node (lf 61692587) (lf 8881050729097240) (lf 61692587) (lf 61692587)) (node (lf 11688645606021700) (lf 15349183967274) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 62772907) (lf 8316179042037802) (lf 62772907) (lf 62772907))) (node (node (lf 9505144613903878) (lf 17343518406672) (lf 9505144613903878) (lf 9505144613903878)) (node (lf 64320149) (lf 7895890987624492) (lf 64320149) (lf 64320149)) (node (lf 109141) (lf 16248993536104) (lf 109141) (lf 109141)) (lf 66448115)) (node (node (lf 14429703) (lf 13769684058147) (lf 14429703) (lf 14429703)) (node (lf 21732013667372) (lf 8951424842508352) (lf 21732013667372) (lf 21732013667372)) (node (lf 113363) (lf 14312731080718) (lf 113363) (lf 113363)) (lf 17557085600958)) (node (node (lf 59064991) (lf 8878988071037968) (lf 59064991) (lf 59064991)) (node (lf 5840189336935760900) (lf 15352397864974) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 118435) (lf 15967656661048) (lf 118435) (lf 118435)) (lf 202023))) (node (node (node (lf 9802355207) (lf 207209) (lf 9802355207) (lf 9802355207)) (node (lf 45438629) (lf 6768202486936606) (lf 45438629) (lf 45438629)) (node (lf 14918913551) (lf 16797527500842) (lf 14918913551) (lf 14918913551)) (node (lf 62245581) (lf 27938289712) (lf 62245581) (lf 62245581))) (node (node (lf 74257) (lf 13425303909406) (lf 74257) (lf 74257)) (node (lf 25684176563) (lf 8950049110786102) (lf 25684176563) (lf 25684176563)) (node (lf 45591) (lf 16789062871048) (lf 45591) (lf 45591)) (lf 17487962426550)) (node (node (lf 9857679021583380) (lf 14045667956808) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 25954186935) (lf 7895482965728332) (lf 25954186935) (lf 25954186935)) (node (lf 25475661) (lf 11702191019028) (lf 25475661) (lf 25475661)) (lf 199939)) (node (node (lf 26147) (lf 7895337473710096) (lf 26147) (lf 26147)) (node (lf 54366919) (lf 29974151206) (lf 54366919) (lf 54366919)) (node (lf 30722629) (lf 16798732839016) (lf 30722629) (lf 30722629)) (lf 205107)))) (node (node (node (node (lf 71301) (lf 200005) (lf 71301) (lf 71301)) (node (lf 93863) (lf 8948670694709272) (lf 93863) (lf 93863)) (node (lf 28104298121) (lf 28362956836) (lf 28104298121) (lf 28104298121)) (node (lf 64869095) (lf 14315683870756) (lf 64869095) (lf 64869095))) (node (node (lf 11286027) (lf 214393) (lf 11286027) (lf 11286027)) (node (lf 8737020433) (lf 8952244912832542) (lf 8737020433) (lf 8737020433)) (node (lf 13040392777) (lf 32807643184) (lf 13040392777) (lf 13040392777)) (node (lf 66969295) (lf 16380765699132) (lf 66969295) (lf 66969295))) (node (node (lf 39660179) (lf 14179340426284) (lf 39660179) (lf 39660179)) (node (lf 99001) (lf 8950599403475002) (lf 99001) (lf 99001)) (node (lf 8670640303869078) (lf 13487288907784) (lf 8670640303869078) (lf 8670640303869078)) (lf 66975419)) (node (node (lf 95899) (lf 17482438736974) (lf 95899) (lf 95899)) (node (lf 8740698681) (lf 15344343197704) (lf 8740698681) (lf 8740698681)) (node (lf 115423) (lf 14315704852516) (lf 115423) (lf 115423)) (lf 216337))) (node (node (node (lf 18092549) (lf 215375) (lf 18092549) (lf 18092549)) (node (lf 61164169) (lf 7894513913724952) (lf 61164169) (lf 61164169)) (node (lf 20747787) (lf 29974093862) (lf 20747787) (lf 20747787)) (node (lf 119497) (lf 15965226039334) (lf 119497) (lf 119497))) (node (node (lf 105105) (lf 13425300239376) (lf 105105) (lf 105105)) (node (lf 63796915) (lf 7894516598079532) (lf 63796915) (lf 63796915)) (node (lf 54893201) (lf 31730751548) (lf 54893201) (lf 54893201)) (lf 30729779)) (node (node (lf 40184453) (lf 17480967322678) (lf 40184453) (lf 40184453)) (node (lf 33737762475) (lf 8950600208781376) (lf 33737762475) (lf 33737762475)) (node (lf 59093657) (lf 21512091662) (lf 59093657) (lf 59093657)) (lf 34022742236)) (node (node (lf 10069198377858062) (lf 6766276462525456) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 25953923232) (lf 16247762769928) (lf 25953923232) (lf 25953923232)) (node (lf 54887) (lf 26348652592) (lf 54887) (lf 54887)) (lf 215327))) (node (node (node (lf 10235399) (lf 207763) (lf 10235399) (lf 10235399)) (node (lf 8245948021818506) (lf 8954168252889112) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 54893253) (lf 15349989276714) (lf 54893253) (lf 54893253)) (node (lf 121453) (lf 15965762910250) (lf 121453) (lf 121453))) (node (node (lf 27821153927) (lf 13425302336536) (lf 27821153927) (lf 27821153927)) (node (lf 32797451412) (lf 8952246791880748) (lf 32797451412) (lf 32797451412)) (node (lf 6128138514200037396) (lf 9776435043336) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 66448085)) (node (node (lf 48050839) (lf 14044585826368) (lf 48050839) (lf 48050839)) (node (lf 8740697631) (lf 7473132521691208) (lf 8740697631) (lf 8740697631)) (node (lf 114387) (lf 11703824700436) (lf 114387) (lf 114387)) (lf 65149)) (node (node (lf 42283665) (lf 8879262948946960) (lf 42283665) (lf 42283665)) (node (lf 28641168005) (lf 14522665423892) (lf 28641168005) (lf 28641168005)) (node (lf 124611) (lf 26348652604) (lf 124611) (lf 124611)) (lf 197931))) (node (node (node (lf 9293624183622660) (lf 203117) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 31720821924) (lf 7190827272011806) (lf 31720821924) (lf 31720821924)) (node (lf 6020685853485730830) (lf 28368203824) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 62233261) (lf 32779565104) (lf 62233261) (lf 62233261))) (node (node (lf 10884489737) (lf 13770109259806) (lf 10884489737) (lf 10884489737)) (node (lf 25683650199) (lf 8950873744513078) (lf 25683650199) (lf 25683650199)) (node (lf 60951) (lf 7329637663262728) (lf 60951) (lf 60951)) (lf 60985)) (node (node (lf 21649238665) (lf 15420049113160) (lf 21649238665) (lf 21649238665)) (node (lf 50691767) (lf 8881057708419148) (lf 50691767) (lf 50691767)) (node (lf 32815693) (lf 12251944214548) (lf 32815693) (lf 32815693)) (lf 205711)) (node (node (lf 91811) (lf 8880637338491920) (lf 91811) (lf 91811)) (node (lf 54365831) (lf 58540080) (lf 54365831) (lf 54365831)) (node (lf 64344805) (lf 6485628801799204) (lf 64344805) (lf 64344805)) (lf 219447)))) (node (node (node (node (lf 71303) (lf 209221) (lf 71303) (lf 71303)) (node (lf 60649127) (lf 8949357889481752) (lf 60649127) (lf 60649127)) (node (lf 31325522569) (lf 28362962980) (lf 31325522569) (lf 31325522569)) (node (lf 62770855) (lf 16789594470436) (lf 62770855) (lf 62770855))) (node (node (lf 87691) (lf 199555) (lf 87691) (lf 87691)) (node (lf 40818991632) (lf 7893829403307052) (lf 40818991632) (lf 40818991632)) (node (lf 28105874121) (lf 29978818616) (lf 28105874121) (lf 28105874121)) (node (lf 66969319) (lf 16381571008572) (lf 66969319) (lf 66969319))) (node (node (lf 7400970914441363) (lf 15416273426467) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 95803) (lf 7895480549809210) (lf 95803) (lf 95803)) (node (lf 45653) (lf 16373517940744) (lf 45653) (lf 45653)) (lf 129661)) (node (node (lf 49100435) (lf 17483244043348) (lf 49100435) (lf 49100435)) (node (lf 17071673) (lf 15347295998984) (lf 17071673) (lf 17071673)) (node (lf 115297) (lf 16240118650918) (lf 115297) (lf 115297)) (lf 202005))) (node (node (node (lf 70277) (lf 212309) (lf 70277) (lf 70277)) (node (lf 31182112904) (lf 8880226095370264) (lf 31182112904) (lf 31182112904)) (node (lf 54367883) (lf 15350793537574) (lf 54367883) (lf 54367883)) (node (lf 29152811) (lf 12667215437866) (lf 29152811) (lf 29152811))) (node (node (lf 14041896522884) (lf 14044983498768) (lf 14041896522884) (lf 14041896522884)) (node (lf 48588453) (lf 7895066353897516) (lf 48588453) (lf 48588453)) (node (lf 59089553) (lf 32804497468) (lf 59089553) (lf 59089553)) (lf 64349875)) (node (node (lf 55915157) (lf 13770116599866) (lf 55915157) (lf 55915157)) (node (lf 8809174868251802) (lf 8880506341988416) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 47699) (lf 16789064443918) (lf 47699) (lf 47699)) (lf 33355375)) (node (node (lf 7821947101064334) (lf 6767238535206928) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 102083) (lf 15346492262414) (lf 102083) (lf 102083)) (node (lf 118501) (lf 31985818672) (lf 118501) (lf 118501)) (lf 198949))) (node (node (node (lf 43848327) (lf 217441) (lf 43848327) (lf 43848327)) (node (lf 14642600491) (lf 7893140329486366) (lf 14642600491) (lf 14642600491)) (node (lf 62233285) (lf 15352405205034) (lf 62233285) (lf 62233285)) (node (lf 12815647313020972) (lf 8316591358901290) (lf 12815647313020972) (lf 12815647313020972))) (node (node (lf 41754251) (lf 14594741413912) (lf 41754251) (lf 41754251)) (node (lf 93751) (lf 7894105623393334) (lf 93751) (lf 93751)) (node (lf 32941386437) (lf 10188751906824) (lf 32941386437) (lf 32941386437)) (lf 65143)) (node (node (lf 48053911) (lf 14594341644352) (lf 48053911) (lf 48053911)) (node (lf 17062723103) (lf 8880644854684744) (lf 17062723103) (lf 17062723103)) (node (lf 108235) (lf 16239310198804) (lf 108235) (lf 108235)) (lf 65089)) (node (node (lf 59064977) (lf 7261194137665552) (lf 59064977) (lf 59064977)) (node (lf 7473132551373956) (lf 28358768660) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 117349) (lf 31985818684) (lf 117349) (lf 117349)) (lf 198961))) (node (node (node (lf 38081159) (lf 197999) (lf 38081159) (lf 38081159)) (node (lf 50157199) (lf 8879677144858654) (lf 50157199) (lf 50157199)) (node (lf 8389164252632262) (lf 24934448) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 17074804303) (lf 16799258171440) (lf 17074804303) (lf 17074804303))) (node (node (lf 18702447682056) (lf 17343522076702) (lf 18702447682056) (lf 18702447682056)) (node (lf 8668436978551958) (lf 8881879389356086) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 111303) (lf 8314937528044552) (lf 111303) (lf 111303)) (lf 53817)) (node (node (lf 7612490269928596) (lf 17481633430600) (lf 7612490269928596) (lf 7612490269928596)) (node (lf 34276212383) (lf 8954175232211020) (lf 34276212383) (lf 34276212383)) (node (lf 115421) (lf 16237689069588) (lf 115421) (lf 115421)) (lf 209815)) (node (node (lf 20079518696452) (lf 8951418400057360) (lf 20079518696452) (lf 20079518696452)) (node (lf 14112034373) (lf 58540092) (lf 14112034373) (lf 14112034373)) (node (lf 62245573) (lf 8174478674646052) (lf 62245573) (lf 62245573)) (lf 198973))))) (node (node (node (node (node (lf 9733) (lf 205119) (lf 9733) (lf 9733)) (node (lf 45435525) (lf 8877339877325848) (lf 45435525) (lf 45435525)) (node (lf 11964549641) (lf 31730778220) (lf 11964549641) (lf 11964549641)) (node (lf 29151847) (lf 14315683864612) (lf 29151847) (lf 29151847))) (node (node (lf 38081157) (lf 218023) (lf 38081157) (lf 38081157)) (node (lf 62738063) (lf 8880501778585630) (lf 62738063) (lf 62738063)) (node (lf 107089) (lf 27939086384) (lf 107089) (lf 107089)) (node (lf 25168269069390) (lf 16242520913976) (lf 25168269069390) (lf 25168269069390))) (node (node (lf 28093784719) (lf 13217241782307) (lf 28093784719) (lf 28093784719)) (node (lf 17068569) (lf 7261199774810170) (lf 17068569) (lf 17068569)) (node (lf 108183) (lf 14311925768200) (lf 108183) (lf 108183)) (lf 33355323)) (node (node (lf 8140299) (lf 17344731347020) (lf 8140299) (lf 8140299)) (node (lf 34275686047) (lf 8954175500646478) (lf 34275686047) (lf 34275686047)) (node (lf 113357) (lf 13488899520532) (lf 113357) (lf 113357)) (lf 204041))) (node (node (node (lf 83595) (lf 221513) (lf 83595) (lf 83595)) (node (lf 43862665) (lf 7894101596861464) (lf 43862665) (lf 43862665)) (node (lf 8177095005538440) (lf 15972892200996) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 24753131276360) (lf 8601226628356132) (lf 24753131276360) (lf 24753131276360))) (node (node (lf 44906123) (lf 217471) (lf 44906123) (lf 44906123)) (node (lf 10770410849977362) (lf 7894104281216044) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 28105872017) (lf 28371355708) (lf 28105872017) (lf 28105872017)) (node (lf 62247633) (lf 16248963387452) (lf 62247633) (lf 62247633))) (node (node (lf 9716662359303172) (lf 17480964701228) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 8202774059) (lf 8952248670928954) (lf 8202774059) (lf 8202774059)) (node (lf 45641) (lf 8317823746088968) (lf 45641) (lf 45641)) (lf 32815677)) (node (node (lf 82581) (lf 17488621141116) (lf 82581) (lf 82581)) (node (lf 17068593) (lf 15349980363784) (lf 17068593) (lf 17068593)) (node (lf 7931769028452512) (lf 13491876431914) (lf 7931769028452512) (lf 7931769028452512)) (lf 213273))) (node (node (node (lf 51718789) (lf 214359) (lf 51718789) (lf 51718789)) (node (lf 10492233063875594) (lf 8880638412233752) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 11688643994620996) (lf 29975142442) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 62248619) (lf 16240641859626) (lf 62248619) (lf 62248619))) (node (node (lf 10611335695) (lf 15415078076432) (lf 10611335695) (lf 10611335695)) (node (lf 64317077) (lf 7895478670761004) (lf 64317077) (lf 64317077)) (node (lf 108227) (lf 16385215880254) (lf 108227) (lf 108227)) (lf 32827989)) (node (node (lf 8139287) (lf 17343529416762) (lf 8139287) (lf 8139287)) (node (lf 21723960603692) (lf 8951012525644864) (lf 21723960603692) (lf 21723960603692)) (node (lf 38427) (lf 19074670606) (lf 38427) (lf 38427)) (lf 34291441343)) (node (node (lf 42286745) (lf 6556819495873552) (lf 42286745) (lf 42286745)) (node (lf 11428727301) (lf 28357195790) (lf 11428727301) (lf 11428727301)) (node (lf 120551) (lf 13081438616632) (lf 120551) (lf 120551)) (lf 208165))) (node (node (node (lf 6977933276680327) (lf 209251) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 14642600485) (lf 7260508821941278) (lf 14642600485) (lf 14642600485)) (node (lf 10892383759) (lf 16383600024618) (lf 10892383759) (lf 10892383759)) (node (lf 62248621) (lf 16379960389680) (lf 62248621) (lf 62248621))) (node (node (lf 54337159) (lf 11841668929566) (lf 54337159) (lf 54337159)) (node (lf 15988452903) (lf 7261199237939254) (lf 15988452903) (lf 15988452903)) (node (lf 8600133718083732) (lf 13490527963144) (lf 8600133718083732) (lf 8600133718083732)) (lf 66973415)) (node (node (lf 7656974857) (lf 17343530989632) (lf 7656974857) (lf 7656974857)) (node (lf 11193036841708574) (lf 8952250549977160) (lf 11193036841708574) (lf 11193036841708574)) (node (lf 128667) (lf 11702187873300) (lf 128667) (lf 128667)) (lf 49729)) (node (node (lf 18979) (lf 7895062595801104) (lf 18979) (lf 18979)) (node (lf 20746823) (lf 16247765915668) (lf 20746823) (lf 20746823)) (node (lf 30726757) (lf 15970877886544) (lf 30726757) (lf 30726757)) (lf 197939)))) (node (node (node (node (lf 9739) (lf 219457) (lf 9739) (lf 9739)) (node (lf 20217230544418) (lf 7470927055968280) (lf 20217230544418) (lf 20217230544418)) (node (lf 5911824443228325896) (lf 15346766466084) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 29150759) (lf 12666411184164) (lf 29150759) (lf 29150759))) (node (node (lf 7047339141565572) (lf 203659) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 31988468878) (lf 8881051534403614) (lf 31988468878) (lf 31988468878)) (node (lf 13040393801) (lf 31733897264) (lf 13040393801) (lf 13040393801)) (node (lf 66969319) (lf 13494536666172) (lf 66969319) (lf 66969319))) (node (node (lf 14315164081288) (lf 13767023562796) (lf 14315164081288) (lf 14315164081288)) (node (lf 48590489) (lf 8950049647657018) (lf 48590489) (lf 48590489)) (node (lf 126663) (lf 12662653087752) (lf 126663) (lf 126663)) (lf 66451131)) (node (node (lf 81563) (lf 14596229081166) (lf 81563) (lf 81563)) (node (lf 66944671) (lf 8954177916565600) (lf 66944671) (lf 66944671)) (node (lf 48719) (lf 11704364717092) (lf 48719) (lf 48719)) (lf 206095))) (node (node (node (lf 68101) (lf 216397) (lf 68101) (lf 68101)) (node (lf 61165193) (lf 7190826466705432) (lf 61165193) (lf 61165193)) (node (lf 104011) (lf 14522670142502) (lf 104011) (lf 104011)) (node (lf 61197001) (lf 13078997006374) (lf 61197001) (lf 61197001))) (node (node (lf 105099) (lf 13420736819216) (lf 105099) (lf 105099)) (node (lf 49114803) (lf 7190829151060012) (lf 49114803) (lf 49114803)) (node (lf 54893257) (lf 31193878588) (lf 54893257) (lf 54893257)) (node (lf 62509264) (lf 16799258171452) (lf 62509264) (lf 62509264))) (node (node (lf 40184467) (lf 15419383005238) (lf 40184467) (lf 40184467)) (node (lf 25684698795) (lf 7472856570040384) (lf 25684698795) (lf 25684698795)) (node (lf 56994505) (lf 11703823127566) (lf 56994505) (lf 56994505)) (lf 17419646130396)) (node (node (lf 81439) (lf 8947295231422480) (lf 81439) (lf 81439)) (node (lf 50691256) (lf 15352396292104) (lf 50691256) (lf 50691256)) (node (lf 52837) (lf 24738033712) (lf 52837) (lf 52837)) (lf 220441))) (node (node (node (lf 10228231) (lf 212315) (lf 10228231) (lf 10228231)) (node (lf 49108619) (lf 8951419473799192) (lf 49108619) (lf 49108619)) (node (lf 54893259) (lf 28364535850) (lf 54893259) (lf 54893259)) (node (lf 65918635) (lf 13079533877290) (lf 65918635) (lf 65918635))) (node (node (lf 38084235) (lf 17476662393872) (lf 38084235) (lf 38084235)) (node (lf 64309909) (lf 8881053413451820) (lf 64309909) (lf 64309909)) (node (lf 15727897109) (lf 16386432490600) (lf 15727897109) (lf 15727897109)) (lf 64349909)) (node (node (lf 40185491) (lf 13769707917376) (lf 40185491) (lf 40185491)) (node (lf 21732014455340) (lf 8881880731533376) (lf 21732014455340) (lf 21732014455340)) (node (lf 113355) (lf 15962004813838) (lf 113355) (lf 113355)) (lf 17557083503806)) (node (node (lf 30241275545) (lf 8949356815739920) (lf 30241275545) (lf 30241275545)) (node (lf 28642218693) (lf 15972886433806) (lf 28642218693) (lf 28642218693)) (node (lf 124651) (lf 16242534570040) (lf 124651) (lf 124651)) (lf 204071))) (node (node (node (lf 3359904261) (lf 209257) (lf 3359904261) (lf 3359904261)) (node (lf 31855040165) (lf 8879264827995166) (lf 31855040165) (lf 31855040165)) (node (lf 6020685853485732934) (lf 28366627888) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 62245549) (lf 31165806640) (lf 62245549) (lf 62245549))) (node (node (lf 6581132809) (lf 13216058474526) (lf 6581132809) (lf 6581132809)) (node (lf 24878343847) (lf 8880230121902134) (lf 24878343847) (lf 24878343847)) (node (lf 42567) (lf 5992631513925640) (lf 42567) (lf 42567)) (lf 31255145)) (node (node (lf 5047131659050690568) (lf 14183098522696) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 50691771) (lf 8880645391555660) (lf 50691771) (lf 50691771)) (node (lf 32817757) (lf 6907839122527252) (lf 32817757) (lf 32817757)) (lf 201607)) (node (node (lf 84643) (lf 8880499899537424) (lf 84643) (lf 84643)) (node (lf 60658375) (lf 28364587050) (lf 60658375) (lf 60658375)) (node (lf 30722597) (lf 16799269709932) (lf 30722597) (lf 30722597)) (lf 210231)))) (node (node (node (node (lf 75397) (lf 202053) (lf 75397) (lf 75397)) (node (lf 85639) (lf 6556820569615384) (lf 85639) (lf 85639)) (node (lf 29180138181) (lf 29973569572) (lf 29180138181) (lf 29180138181)) (node (lf 61198023) (lf 15964957603876) (lf 61198023) (lf 61198023))) (node (node (lf 19682827) (lf 215971) (lf 19682827) (lf 19682827)) (node (lf 20899323729936) (lf 8954169058195486) (lf 20899323729936) (lf 20899323729936)) (node (lf 10891858449) (lf 28366633010) (lf 10891858449) (lf 10891858449)) (node (lf 130799) (lf 14319978842172) (lf 130799) (lf 130799))) (node (node (lf 47000211) (lf 14182429793324) (lf 47000211) (lf 47000211)) (node (lf 50688665) (lf 7473130642643002) (lf 50688665) (lf 50688665)) (node (lf 111193) (lf 14311925774344) (lf 111193) (lf 111193)) (lf 65922747)) (node (node (lf 41760403) (lf 17482447125582) (lf 41760403) (lf 41760403)) (node (lf 8740698673) (lf 15346490689544) (lf 8740698673) (lf 8740698673)) (node (lf 114383) (lf 16239850215460) (lf 114383) (lf 114383)) (lf 220433))) (node (node (node (lf 9710085) (lf 216399) (lf 9710085) (lf 9710085)) (node (lf 61174409) (lf 8879676339552280) (lf 61174409) (lf 61174409)) (node (lf 54368971) (lf 15349182918694) (lf 54368971) (lf 54368971)) (node (lf 120427) (lf 16240104994854) (lf 120427) (lf 120427))) (node (node (lf 88709) (lf 13216054804496) (lf 88709) (lf 88709)) (node (lf 63792787) (lf 8879679023906860) (lf 63792787) (lf 63792787)) (node (lf 59089609) (lf 31703744060) (lf 59089609) (lf 59089609)) (lf 6669628066400871474)) (node (node (lf 78485) (lf 13219146793018) (lf 78485) (lf 78485)) (node (lf 17205419664538) (lf 7262025213843520) (lf 17205419664538) (lf 17205419664538)) (node (lf 56988313) (lf 13490529536014) (lf 56988313) (lf 56988313)) (lf 17419646130396)) (node (node (lf 10069198377856014) (lf 7469963909544976) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 50688160) (lf 16385201724424) (lf 50688160) (lf 50688160)) (node (lf 58983) (lf 27959271472) (lf 58983) (lf 58983)) (lf 217375))) (node (node (node (lf 18632199) (lf 211297) (lf 18632199) (lf 18632199)) (node (lf 88621) (lf 6767240414255134) (lf 88621) (lf 88621)) (node (lf 58041037) (lf 14526160865322) (lf 58041037) (lf 58041037)) (node (lf 16805844557) (lf 16240641865770) (lf 16805844557) (lf 16805844557))) (node (node (lf 41755279) (lf 13426107645976) (lf 41755279) (lf 41755279)) (node (lf 16792295131284) (lf 8954170937243692) (lf 16792295131284) (lf 16792295131284)) (node (lf 6128983214411523092) (lf 7328125834763272) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 64342741)) (node (node (lf 41758355) (lf 14044996081728) (lf 41758355) (lf 41758355)) (node (lf 17062723131) (lf 8880507415730248) (lf 17062723131) (lf 17062723131)) (node (lf 114379) (lf 21513658388) (lf 114379) (lf 114379)) (lf 33356385)) (node (node (lf 50676377) (lf 8949631693648912) (lf 50676377) (lf 50676377)) (node (lf 30791801541) (lf 15347299144724) (lf 30791801541) (lf 30791801541)) (node (lf 124579) (lf 27959271484) (lf 124579) (lf 124579)) (lf 199979))) (node (node (node (lf 9293625257364484) (lf 204141) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 50157223) (lf 7261196016713758) (lf 50157223) (lf 50157223)) (node (lf 32132931275) (lf 29978816560) (lf 32132931275) (lf 32132931275)) (node (lf 34019330733) (lf 16243326221360) (lf 34019330733) (lf 34019330733))) (node (node (lf 18702439554056) (lf 14044987168798) (lf 18702439554056) (lf 18702439554056)) (node (lf 33201942195) (lf 8880642438765622) (lf 33201942195) (lf 33201942195)) (node (lf 6165082517612825622) (lf 8314800089090056) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 60009)) (node (node (lf 24872563337) (lf 15420057501768) (lf 24872563337) (lf 24872563337)) (node (lf 34276212407) (lf 8951426453121100) (lf 34276212407) (lf 34276212407)) (node (lf 59095765) (lf 12664262647828) (lf 59095765) (lf 59095765)) (lf 206083)) (node (node (lf 20072002503684) (lf 8951006083193872) (lf 20072002503684) (lf 20072002503684)) (node (lf 8106588688450694) (lf 29977296946) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 61196997) (lf 11704338502692) (lf 61196997) (lf 61196997)) (lf 198969)))) (node (node (node (node (lf 75399) (lf 211273) (lf 75399) (lf 75399)) (node (lf 48057991) (lf 6768201681630232) (lf 48057991) (lf 48057991)) (node (lf 29180138121) (lf 29973575716) (lf 29180138121) (lf 29180138121)) (node (lf 8671741968485542) (lf 8316590553594916) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 104075) (lf 201607) (lf 104075) (lf 104075)) (node (lf 20899323729936) (lf 8878991829134380) (lf 20899323729936) (lf 20899323729936)) (node (lf 30253883085) (lf 15349992946744) (lf 30253883085) (lf 30253883085)) (node (lf 66969295) (lf 16793889441852) (lf 66969295) (lf 66969295))) (node (node (lf 76309) (lf 15416291016748) (lf 76309) (lf 76309)) (node (lf 8471737907) (lf 8880642975636538) (lf 8471737907) (lf 8471737907)) (node (lf 23374361) (lf 7331424369671176) (lf 23374361) (lf 23374361)) (lf 32831037)) (node (node (lf 49100427) (lf 17347415701600) (lf 49100427) (lf 49100427)) (node (lf 17071665) (lf 28355616776) (lf 17071665) (lf 17071665)) (node (lf 25475665) (lf 22858981418) (lf 25475665) (lf 25475665)) (lf 205077))) (node (node (node (lf 51712645) (lf 214357) (lf 51712645) (lf 51712645)) (node (lf 31186832520) (lf 8950594840072216) (lf 31186832520) (lf 31186832520)) (node (lf 8247326714725514) (lf 15352404156454) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 28087851) (lf 22832767018) (lf 28087851) (lf 28087851))) (node (node (lf 73231) (lf 14178127485968) (lf 73231) (lf 73231)) (node (lf 48588437) (lf 8880228779724844) (lf 48588437) (lf 48588437)) (node (lf 7895689420968080) (lf 32807643196) (lf 7895689420968080) (lf 7895689420968080)) (lf 65924851)) (node (node (lf 76421) (lf 14182433463354) (lf 76421) (lf 76421)) (node (lf 8740173357) (lf 8950875086690368) (lf 8740173357) (lf 8740173357)) (node (lf 47691) (lf 11289068849166) (lf 47691) (lf 47691)) (lf 33349183)) (node (node (lf 7824008820896918) (lf 7470925982226448) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 104131) (lf 14522663851022) (lf 104131) (lf 104131)) (node (lf 120549) (lf 32791128112) (lf 120549) (lf 120549)) (lf 199973))) (node (node (node (lf 52236935) (lf 220075) (lf 52236935) (lf 52236935)) (node (lf 8199099941) (lf 8878302755313694) (lf 8199099941) (lf 8199099941)) (node (lf 62241485) (lf 15971283161130) (lf 62241485) (lf 62241485)) (node (lf 12814616116631596) (lf 23906509872) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 27824823947) (lf 15419375140888) (lf 27824823947) (lf 27824823947)) (node (lf 8470687283) (lf 8879268049220662) (lf 8470687283) (lf 8470687283)) (node (lf 32939281045) (lf 7328538151626760) (lf 32939281045) (lf 32939281045)) (lf 60983)) (node (node (lf 48049799) (lf 14594751899712) (lf 48049799) (lf 48049799)) (node (lf 8471211551) (lf 8951013599386696) (lf 8471211551) (lf 8471211551)) (node (lf 128723) (lf 11289874155540) (lf 128723) (lf 128723)) (lf 33342017)) (node (node (lf 59081377) (lf 7472300371771408) (lf 59081377) (lf 59081377)) (node (lf 8036082504795268) (lf 29969381396) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 28627557) (lf 32791128124) (lf 28627557) (lf 28627557)) (lf 201009))) (node (node (node (lf 27015844487) (lf 201071) (lf 27015844487) (lf 27015844487)) (node (lf 62750379) (lf 8950045889560606) (lf 62750379) (lf 62750379)) (node (lf 7825252091006094) (lf 58488880) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 17074802255) (lf 16241715607602) (lf 17074802255) (lf 17074802255))) (node (node (lf 38084233) (lf 17480961031198) (lf 38084233) (lf 38084233)) (node (lf 94777) (lf 8952248134058038) (lf 94777) (lf 94777)) (node (lf 126681) (lf 11700577260552) (lf 126681) (lf 126681)) (lf 13237448400220216)) (node (node (lf 7612489329617032) (lf 17481641819208) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 50165431) (lf 8881057976854606) (lf 50165431) (lf 50165431)) (node (lf 58043085) (lf 16375128547348) (lf 58043085) (lf 58043085)) (lf 222127)) (node (node (lf 10280714512909316) (lf 8881874289082384) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 9816541705) (lf 25543353918) (lf 9816541705) (lf 9816541705)) (node (lf 62245541) (lf 8315216164049956) (lf 62245541) (lf 62245541)) (lf 199997))))) (node (node (node (node (node (lf 17925) (lf 209815) (lf 17925) (lf 17925)) (node (lf 85543) (lf 6767239608948760) (lf 85543) (lf 85543)) (node (lf 14112033289) (lf 31733923948) (lf 14112033289) (lf 14112033289)) (node (lf 27577927) (lf 15964957597732) (lf 27577927) (lf 27577927))) (node (node (lf 40178309) (lf 214387) (lf 40178309) (lf 40178309)) (node (lf 62750351) (lf 8950870523287582) (lf 62750351) (lf 62750351)) (node (lf 10892384841) (lf 29985120304) (lf 10892384841) (lf 10892384841)) (node (lf 66969323) (lf 16379960391736) (lf 66969323) (lf 66969323))) (node (node (lf 42279561) (lf 13217267744812) (lf 42279561) (lf 42279561)) (node (lf 21449081646104) (lf 7472306008916026) (lf 21449081646104) (lf 21449081646104)) (node (lf 114375) (lf 16236078456840) (lf 114375) (lf 114375)) (lf 66976507)) (node (node (lf 15482395) (lf 17344739735628) (lf 15482395) (lf 15482395)) (node (lf 50163359) (lf 8881883415887956) (lf 50163359) (lf 50163359)) (node (lf 129757) (lf 14313536387092) (lf 129757) (lf 129757)) (lf 206089))) (node (node (node (lf 99979) (lf 211277) (lf 99979) (lf 99979)) (node (lf 61165221) (lf 8879264022688792) (lf 61165221) (lf 61165221)) (node (lf 8177644761352328) (lf 16246159497252) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 61198025) (lf 11704606938150) (lf 61198025) (lf 61198025))) (node (node (lf 53302923) (lf 219519) (lf 53302923) (lf 53302923)) (node (lf 10774259678340642) (lf 8879266707043372) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 59089615) (lf 29981968444) (lf 59089615) (lf 59089615)) (node (lf 62511336) (lf 16386402865212) (lf 62511336) (lf 62511336))) (node (node (lf 18977855382532) (lf 13218609922102) (lf 18977855382532) (lf 18977855382532)) (node (lf 8202769947) (lf 8954172816291898) (lf 8202769947) (lf 8202769947)) (node (lf 23368217) (lf 8388192490790920) (lf 23368217) (lf 23368217)) (lf 16807942717)) (node (node (lf 113313) (lf 6765864145661968) (lf 113313) (lf 113313)) (node (lf 11263474171670576) (lf 14311926571016) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 15491736383648) (lf 16240655521834) (lf 15491736383648) (lf 15491736383648)) (lf 214297))) (node (node (node (lf 51726981) (lf 217431) (lf 51726981) (lf 51726981)) (node (lf 10492234942923786) (lf 8951007156935704) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 11688645606021706) (lf 14523744937002) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 65920747) (lf 12254899627050) (lf 65920747) (lf 65920747))) (node (node (lf 9505142734590982) (lf 15419373043728) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 48581269) (lf 8880641096588332) (lf 48581269) (lf 48581269)) (node (lf 124627) (lf 16247778498628) (lf 124627) (lf 124627)) (lf 13097123365570644)) (node (node (lf 14430743) (lf 17479754382394) (lf 14430743) (lf 14430743)) (node (lf 11126791401141292) (lf 7895893671979072) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 6237280849675981850) (lf 12663458394126) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 34290392767)) (node (node (lf 42286737) (lf 7049400708787216) (lf 42286737) (lf 42286737)) (node (lf 5840188786643076100) (lf 29967808526) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 124647) (lf 13493755480120) (lf 124647) (lf 124647)) (lf 197927))) (node (node (node (lf 70153) (lf 199017) (lf 70153) (lf 70153)) (node (lf 14645748269) (lf 8878989950086174) (lf 14645748269) (lf 14645748269)) (node (lf 14919441935) (lf 16385210637354) (lf 14919441935) (lf 14919441935)) (node (lf 34019333805) (lf 25517652016) (lf 34019333805) (lf 34019333805))) (node (node (lf 54345359) (lf 13423424854046) (lf 54345359) (lf 54345359)) (node (lf 5588619561984091158) (lf 7894517940256822) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 45651) (lf 14315161690120) (lf 45651) (lf 45651)) (lf 66973367)) (node (node (lf 9855475836790792) (lf 17480559688768) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 11197297584796726) (lf 8954174695340104) (lf 11197297584796726) (lf 11197297584796726)) (node (lf 8811378329097370) (lf 6274520420209684) (lf 8811378329097370) (lf 8811378329097370)) (lf 197891)) (node (node (lf 20003) (lf 8880225021628432) (lf 20003) (lf 20003)) (node (lf 20745735) (lf 28363014180) (lf 20745735) (lf 20745735)) (node (lf 28625477) (lf 16795511613520) (lf 28625477) (lf 28625477)) (lf 199987)))) (node (node (node (node (lf 4650039322884967428) (lf 222127) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 20217226609670) (lf 7893139524179992) (lf 20217226609670) (lf 20217226609670)) (node (lf 5912387943877872648) (lf 14522669618212) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 27037223) (lf 13078728570916) (lf 27037223) (lf 27037223))) (node (node (lf 71179) (lf 211321) (lf 71179) (lf 71179)) (node (lf 31993713806) (lf 8951420279105566) (lf 31993713806) (lf 31993713806)) (node (lf 10892382737) (lf 32002333744) (lf 10892382737) (lf 10892382737)) (node (lf 62770895) (lf 14319173532732) (lf 62770895) (lf 62770895))) (node (node (lf 75283) (lf 13770112929836) (lf 75283) (lf 75283)) (node (lf 50688695) (lf 7191380785926202) (lf 50688695) (lf 50688695)) (node (lf 102039) (lf 7331012052807688) (lf 102039) (lf 102039)) (lf 66975475)) (node (node (lf 79507) (lf 15420862808142) (lf 79507) (lf 79507)) (node (lf 8950050334534814) (lf 58500656) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 65119) (lf 22053675044) (lf 65119) (lf 65119)) (lf 211217))) (node (node (node (lf 5509637) (lf 210255) (lf 5509637) (lf 5509637)) (node (lf 48581257) (lf 7261195211407384) (lf 48581257) (lf 48581257)) (node (lf 20748875) (lf 15347303863334) (lf 20748875) (lf 20748875)) (node (lf 119525) (lf 13491315439654) (lf 119525) (lf 119525))) (node (node (lf 74373) (lf 11841665259536) (lf 74373) (lf 74373)) (node (lf 48064147) (lf 7261197895761964) (lf 48064147) (lf 48064147)) (node (lf 59089613) (lf 31197024316) (lf 59089613) (lf 59089613)) (node (lf 61984976) (lf 16799526607932) (lf 61984976) (lf 61984976))) (node (node (lf 76435) (lf 17341778556982) (lf 76435) (lf 76435)) (node (lf 25684694683) (lf 7895069038252096) (lf 25684694683) (lf 25684694683)) (node (lf 56994457) (lf 21512085518) (lf 56994457) (lf 56994457)) (lf 34022746348)) (node (node (lf 10069194215795726) (lf 6414432739015696) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 25953923232) (lf 15972884860936) (lf 25953923232) (lf 25953923232)) (node (lf 54885) (lf 41973808) (lf 54885) (lf 54885)) (lf 210207))) (node (node (node (lf 18616839) (lf 215387) (lf 18616839) (lf 18616839)) (node (lf 61699755) (lf 8881875362824216) (lf 61699755) (lf 61699755)) (node (lf 53843653) (lf 29975148586) (lf 53843653) (lf 53843653)) (node (lf 61707947) (lf 13491852310570) (lf 61707947) (lf 61707947))) (node (node (lf 21378702983) (lf 17480957361168) (lf 21378702983) (lf 21378702983)) (node (lf 24742807700) (lf 8951422158153772) (lf 24742807700) (lf 24742807700)) (node (lf 15725791765) (lf 16798749354088) (lf 15725791765) (lf 15725791765)) (lf 34021427925)) (node (node (lf 41759383) (lf 13769684059712) (lf 41759383) (lf 41759383)) (node (lf 97855) (lf 8952249476235328) (lf 97855) (lf 97855)) (node (lf 128733) (lf 16236883769358) (lf 128733) (lf 128733)) (lf 17556546632894)) (node (node (lf 30241275537) (lf 6768200607888400) (lf 30241275537) (lf 30241275537)) (node (lf 30789702341) (lf 16385203297294) (lf 30789702341) (lf 30789702341)) (node (lf 120515) (lf 16792290388024) (lf 120515) (lf 120515)) (lf 207143))) (node (node (node (lf 9804456457) (lf 199021) (lf 9804456457) (lf 9804456457)) (node (lf 62216875) (lf 8949633572697118) (lf 62216875) (lf 62216875)) (node (lf 6020121941324106766) (lf 29977240624) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 66443981) (lf 31703726128) (lf 66443981) (lf 66443981))) (node (node (lf 10876100105) (lf 13426109218846) (lf 10876100105) (lf 10876100105)) (node (lf 33201943223) (lf 8950598866604086) (lf 33201943223) (lf 33201943223)) (node (lf 60999) (lf 11288260397064) (lf 60999) (lf 60999)) (lf 31255097)) (node (node (lf 9857679021583368) (lf 14183106911304) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 25954186911) (lf 8951014136257612) (lf 25954186911) (lf 25954186911)) (node (lf 24422989) (lf 7330051590738964) (lf 24422989) (lf 24422989)) (lf 203659)) (node (node (lf 85667) (lf 8950868644239376) (lf 85667) (lf 85667)) (node (lf 52792967) (lf 29975199786) (lf 52792967) (lf 52792967)) (node (lf 26511909) (lf 11429460593700) (lf 26511909) (lf 26511909)) (lf 213303)))) (node (node (node (node (lf 83589) (lf 204101) (lf 83589) (lf 83589)) (node (lf 118439) (lf 7893826718952472) (lf 118439) (lf 118439)) (node (lf 31327621829) (lf 15348377084964) (lf 31327621829) (lf 31327621829)) (node (lf 61197991) (lf 16239836559396) (lf 61197991) (lf 61197991))) (node (node (lf 73355) (lf 219513) (lf 73355) (lf 73355)) (node (lf 40818991660) (lf 6767929488075820) (lf 40818991660) (lf 40818991660)) (node (lf 13040392721) (lf 15350796683314) (lf 13040392721) (lf 13040392721)) (node (lf 122575) (lf 15969252575292) (lf 122575) (lf 122575))) (node (node (lf 47001235) (lf 14591657289772) (lf 47001235) (lf 47001235)) (node (lf 94873) (lf 8880505536682042) (lf 94873) (lf 94873)) (node (lf 25473621) (lf 15961199507464) (lf 25473621) (lf 25473621)) (lf 65918651)) (node (node (lf 41760395) (lf 15421668114516) (lf 41760395) (lf 41760395)) (node (lf 17071677) (lf 15346759126024) (lf 17071677) (lf 17071677)) (node (lf 130783) (lf 22322110502) (lf 130783) (lf 130783)) (lf 198933))) (node (node (node (lf 18098693) (lf 221519) (lf 18098693) (lf 18098693)) (node (lf 24739661960) (lf 8950045084254232) (lf 24739661960) (lf 24739661960)) (node (lf 61709003) (lf 28363487270) (lf 61709003) (lf 61709003)) (node (lf 29153899) (lf 16789862905894) (lf 29153899) (lf 29153899))) (node (node (lf 105093) (lf 13426105548816) (lf 105093) (lf 105093)) (node (lf 32664020627) (lf 8950047768608812) (lf 32664020627) (lf 32664020627)) (node (lf 30253879953) (lf 31733897276) (lf 30253879953) (lf 30253879953)) (lf 64875251)) (node (node (lf 55915157) (lf 13426116558906) (lf 55915157) (lf 55915157)) (node (lf 17205419660442) (lf 7473131447949376) (lf 17205419660442) (lf 17205419660442)) (node (lf 15422343712920) (lf 14315163262990) (lf 15422343712920) (lf 15422343712920)) (lf 34021169372)) (node (node (lf 5155429569463331854) (lf 7892176377756688) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 35395) (lf 16797518587912) (lf 35395) (lf 35395)) (node (lf 58987) (lf 31180509232) (lf 58987) (lf 58987)) (lf 218399))) (node (node (node (lf 37556871) (lf 213345) (lf 37556871) (lf 37556871)) (node (lf 6588487205) (lf 7189452882466846) (lf 6588487205) (lf 6588487205)) (node (lf 62235341) (lf 15350794586154) (lf 62235341) (lf 62235341)) (node (lf 16805829165) (lf 16378081343530) (lf 16805829165) (lf 16805829165))) (node (node (lf 27824824975) (lf 14044985595928) (lf 27824824975) (lf 27824824975)) (node (lf 32795871380) (lf 6768205708162102) (lf 32795871380) (lf 32795871380)) (node (lf 6128982939130169364) (lf 5991532002289672) (lf 6128982939130169364) (lf 6128982939130169364)) (lf 17350255036628)) (node (node (lf 48049811) (lf 14182024780864) (lf 48049811) (lf 48049811)) (node (lf 8740695583) (lf 8950876160432200) (lf 8740695583) (lf 8740695583)) (node (lf 128735) (lf 21513664532) (lf 128735) (lf 128735)) (lf 33356353)) (node (node (lf 59064985) (lf 7050087903559696) (lf 59064985) (lf 59064985)) (node (lf 30789700229) (lf 28358762516) (lf 30789700229) (lf 30789700229)) (node (lf 100003) (lf 31180509244) (lf 100003) (lf 100003)) (lf 203051))) (node (node (node (lf 9293625259201030) (lf 207213) (lf 9293625259201030) (lf 9293625259201030)) (node (lf 44912271) (lf 7472302250819614) (lf 44912271) (lf 44912271)) (node (lf 32132931215) (lf 21788720) (lf 32132931215) (lf 32132931215)) (node (lf 8882779749193900) (lf 16245742149680) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 18702447682062) (lf 14182426123294) (lf 18702447682062) (lf 18702447682062)) (node (lf 8668436978558102) (lf 8951011183467574) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 111315) (lf 11425702497288) (lf 111315) (lf 111315)) (lf 59961)) (node (node (lf 6484940155332744) (lf 17344194476104) (lf 6484940155332744) (lf 6484940155332744)) (node (lf 50691743) (lf 8881882342146124) (lf 50691743) (lf 50691743)) (node (lf 59095757) (lf 19879976980) (lf 59095757) (lf 59095757)) (lf 207763)) (node (node (lf 20079520533026) (lf 7895887229528080) (lf 20079520533026) (lf 20079520533026)) (node (lf 102985) (lf 29978869816) (lf 102985) (lf 102985)) (node (lf 61196965) (lf 6696735035905060) (lf 61196965) (lf 61196965)) (lf 201017)))) (node (node (node (node (lf 83591) (lf 213321) (lf 83591) (lf 83591)) (node (lf 60649127) (lf 7049676660438040) (lf 60649127) (lf 60649127)) (node (lf 31327621769) (lf 15349987703844) (lf 31327621769) (lf 31327621769)) (node (lf 119401) (lf 8317827504185380) (lf 119401) (lf 119401))) (node (node (lf 40705675) (lf 213919) (lf 40705675) (lf 40705675)) (node (lf 91699) (lf 8949360573836332) (lf 91699) (lf 91699)) (node (lf 54894285) (lf 15352408875064) (lf 54894285) (lf 54894285)) (node (lf 62773993) (lf 15970863194172) (lf 62773993) (lf 62773993))) (node (node (lf 11415071251) (lf 15416273438252) (lf 11415071251) (lf 11415071251)) (node (lf 8471737899) (lf 8951011720338490) (lf 8471737899) (lf 8471737899)) (node (lf 25473609) (lf 8316586795498504) (lf 25473609) (lf 25473609)) (lf 32828013)) (node (node (lf 42284693) (lf 17347424090208) (lf 42284693) (lf 42284693)) (node (lf 8740172337) (lf 29966229512) (lf 8740172337) (lf 8740172337)) (node (lf 12391577405141072) (lf 12254925841450) (lf 12391577405141072) (lf 12391577405141072)) (lf 206101))) (node (node (node (lf 76421) (lf 217429) (lf 76421) (lf 76421)) (node (lf 31186831496) (lf 7473126079240216) (lf 31186831496) (lf 31186831496)) (node (lf 105037) (lf 15972892725286) (lf 105037) (lf 105037)) (node (lf 62773995) (lf 13079533871146) (lf 62773995) (lf 62773995))) (node (node (lf 4165213707) (lf 14182422453264) (lf 4165213707) (lf 4165213707)) (node (lf 64320179) (lf 8950597524426796) (lf 64320179) (lf 64320179)) (node (lf 43603) (lf 15350799829054) (lf 43603) (lf 43603)) (lf 65922739)) (node (node (lf 55913093) (lf 15418170064954) (lf 55913093) (lf 55913093)) (node (lf 16794286651) (lf 7473268886903872) (lf 16794286651) (lf 16794286651)) (node (lf 47643) (lf 11426507803662) (lf 47643) (lf 47643)) (lf 17076903487)) (node (node (lf 7824008820896910) (lf 7893138450438160) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 100933) (lf 15347297571854) (lf 100933) (lf 100933)) (node (lf 124645) (lf 23932729394) (lf 124645) (lf 124645)) (lf 202021))) (node (node (node (lf 39657095) (lf 221537) (lf 39657095) (lf 39657095)) (node (lf 14641550885) (lf 8948671500015646) (lf 14641550885) (lf 14641550885)) (node (lf 8318658068976836) (lf 15972893773866) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 12815647311435820) (lf 24711819312) (lf 12815647311435820) (lf 12815647311435820))) (node (node (lf 54337163) (lf 17343520503832) (lf 54337163) (lf 54337163)) (node (lf 7664854567) (lf 8949636793922614) (lf 7664854567) (lf 7664854567)) (node (lf 8600134121530564) (lf 11703821554696) (lf 8600134121530564) (lf 8600134121530564)) (lf 33353271)) (node (node (lf 6414433838244998) (lf 15418975371328) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 17062196791) (lf 8881057171548232) (lf 17062196791) (lf 17062196791)) (node (lf 108187) (lf 5992770563492884) (lf 108187) (lf 108187)) (lf 64097)) (node (node (lf 30241272465) (lf 7894512839983120) (lf 30241272465) (lf 30241272465)) (node (lf 8036632260609156) (lf 15350788818964) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 30724709) (lf 16243339876414) (lf 30724709) (lf 30724709)) (lf 203057))) (node (node (node (lf 40178311) (lf 203119) (lf 40178311) (lf 40178311)) (node (lf 62740111) (lf 8880226900676638) (lf 62740111) (lf 62740111)) (node (lf 8389164252632206) (lf 29980392496) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 25168269071462) (lf 13081412925496) (lf 25168269071462) (lf 25168269071462))) (node (node (lf 42279567) (lf 12530072972332) (lf 42279567) (lf 42279567)) (node (lf 8739122713) (lf 8954172279420982) (lf 8739122713) (lf 8739122713)) (node (lf 111255) (lf 11700580406280) (lf 111255) (lf 111255)) (lf 128635)) (node (node (lf 7612490269928584) (lf 14595952257100) (lf 7612490269928584) (lf 7612490269928584)) (node (lf 34275686071) (lf 8951426721556558) (lf 34275686071) (lf 34275686071)) (node (lf 66435797) (lf 12251946837012) (lf 66435797) (lf 66435797)) (lf 198921)) (node (node (lf 88741) (lf 8952243033784336) (lf 88741) (lf 88741)) (node (lf 14112034313) (lf 29980442686) (lf 14112034313) (lf 14112034313)) (node (lf 64342725) (lf 12666410131492) (lf 64342725) (lf 64342725)) (lf 203069))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3844e691844637d9a1d0cec33a0cd8055003cee615d99f23b984626918c1216e9a020f49a163b78faa3b68f921069dfa17199aa68e800e31d850e693400f68599f216e9a020f48ee61189a463048ede3ea8eda3e4841a1719a3a77e99aa107809243e8fa63b48fb61a4800e682850e693853234081d623086960744edf67c8ee61189a4630485ba680800e3b783d212184822db8012006841e78685553b9c5ba67c9a020f4800e68797523b99a1616f841a3e48eda3ea8fce68a864a1538b6e1214ee76879a0a3f5975216e99f2680800e68a85866948ee66928c723939e223b48ff61a64ee711e8d3e6939a0a16e9a1e784800e68099f25d48c763b99e230f48f8e3e9841e0048489784c74a682575367c8c1a6938b6616e9a020f4800e5d484861229e360489e2268e57536879e1267c85ba68083d23ea8eda3e484160049752685858637b9a51784c5ba6878b6667c8c1a69385c268e9a020f4800e7848ed23e9848a0489e21784da1e67c85be6859a2a1619a523fd9e311a4de121a49e7978cda0a1cf800e79c5e137848fa63b48ff66829a1e1a49a1668a873e161800e79d5e13784811e16e99f268083d200384821229e362d98c7668e9dfa78ada4e788c50e66a5e131a49a160039a0a3e38ed23fd85761619a1e68a873e79d469304785ba68083d200386923e48eda3ea84823b7c64a68a4693047975216e99f268083d20039a0a1069dfa16d85be17199aa6879a3a06d850e6938c761228fa63ea8fae3b48eda3b78fb643e8fd214b8cfe1c88e721c786361a4575316e99f268083d20038b662da8c121229a463ea8fae1188eda3b79a1e3e48fd216f9e12105500731d9a4d3f2ce4e6924ecf3b3801d16eda0a16e9a1e3f28fd71cf9a293f2cfca68e9ea20f38fca68e85ba687800e68284f666a9e4e3b54ee73b48ee53f2cfca3b48f8e16e9a1e7a999f211384f23564fcb0039a0a3b9cfb614b4ee30cd8669153c3ce16f854d3b5dea60289a3a788841d16eced632585b93b5c46216e8c8a35445bb16e83fe18d83da04d84a51b2ced600745bb79e85ba1a446970dc99cd1a4c44667c83ce164858e69499ba359822215545bb11199f21189a463048fce3b68f9205f4187393869505fc3ce106841e17180a268e84f666a400f6829e8612a9a0a0f6975268a84b21339a02692813632284a618d87c2690800e1db8692694859a164858666e9a1e685873e0f5822278a99f213a84ee68e99aa16e854a3f28fce3f58ed23b68ee63ed90063b885361b2817e061801d78ac3d616f854a3f38eda3e49ea61069a3a788cc1a13e9a4d1a4c4aa68a9a0a1339a4a12c9a0232283da04d84a618d97521f09a4200386926878446118857616399f22129a1666e83ce78a9e311a4c13632283da12986361a48ed23e38fca7a29a161969a3a7a99e2267c5ea70f385c2106841630680a269384fe66a5e231139e217a2c3d63599ea61534693682873e04d8c8a0f684a618d8ff63908691003c002002800e01b99ba16685821639a526859a1e35985563f38eda3e48df2691844e67c85be10547c3020877222d87c233b82823699e897a9c5ba16f9a3a7a8c4ea67c5e9f79285357a6c9962679a427a5c7727a4c8b61f05e8f1db8bd626787957a2c7721f08cee78b8afe29689c578ccd660889e321555e872fe9a4a1339a297a0d1363f25e7f1ca863e1a25e7b15d9a153d6c2de3becefa3d65117363824e3bb9115397ce5e2a78e6d79dda2a6949e73390869979bc0c62895e6b1dc87c1799c50668e5e6332d852e43890f344e8fb93bdcef643c5e5f44d8f8d796cede3e550cb2dc8ef64325e573209e533218acd793c52e792cf8e44d8fb5791c2ba17d5e431d1852d78fc74a14b5e3b44e8fa978dc63e68a5e333f28ed23cb824d78bc7720238c061ee5e2b265899e6909e271dc808e30187bd788cdf26914f3f0f384193bbceee3cf5e1f44d8fa5786cf92785d13a3f35e130058551783ca5a782cb02271502b4469029781d0e6780d11a3df5dff327814e1294b4b2ba8a562d25dfb0f480a21075df73c79df34518f5d77bc9ea3d9912a4225deb0268c121075de70538acd778cd762f98dad777cd1e2ec5ddb2c98b423a48ac223d5047442904525bcb26298896e2d2419f0679dd70c68375766cb2a7665dd364199022895dcf2898ace35e8bb23888dd5772c672771ce2e38a8bb1215c32e015484b21589f62125dc31dc89ba2ff87c176fcc923238acd76eca6a0be5db70c783220155db342b9daf44f907576ac85e2215da721d89053a1cb2e2898e862b3427718b82760be5da33869d9f124866d766c7d62405d973898e99764cb262558aee2d15d8f3868e69762c86a22f5d870b7914f3d791463d143033db90ba45342ef0c089fe0bb4ceb31c8cb5333ccce33a8bb1760c3320de5d7f045884d75dc6ae75d4a7318b82f9274c97e2748a7226a5d7b0c6837975dc2920d85d732b5892e2215d6f04c813a2b35d6b0f4863e1215d670f283f1) (ReplayFast.packedGroup 6 0x7c295597b1cb2e7d9501f1f59ec53cad01e3ca4f230b39ed63c8505f451905d0b8ceb64e142cf0b889d60b3439b2bc8b260e69f357dbcb2e7db50fb26190f97dcceb65695f6f34a8e997dacace3969ee633788797d9ceb255b5f633379d897d7cb063995d9b2519d997d6cd9a2ec5f573739f172cb9f157d4ca9e2a886697d3c97e36289a9271cda62715f4b06882197d1cb267cd5f432c99f017cfcb2e3838dce1ba8e95783c9867835f3b01d81753f6d1463f65f372998b4d78acb0278a4d3334c9f297b2cb0e0c99eca16583557ccc3267c65f2f1f29087451908627a5f2b3718dca2ec5f2714f85cd782c9867825f232c9896a2988b457c7c26a7c6cb0e0d5506b44290697c5ce0e3a55f1303782dd3fdcda63fd5f0f18a82ed7c2cd261f5886a23d5f0718a87697c0c9762d45edf1bd8b323899ede3a55d832cc870a7605eff2638acd7bedd6e0155ef725489017bccaee2578b457bbc9e20b45eeb1e09bc17b9ccc23858e591b7cb321b75ee328f89322cf5edf2848a221b7c6de760503326190313dcd01e3dc4fe344a8fe17b6d0b27b5d12a3d35ed32c39ec97b3caf27b2ce1a3985ec734988f57b0cb2e1bd837a2b28e95693c28e1ae9ec13d7da4e3d75ec32918b160c39ea60d85ebf3888e1e2ec5ebb2cb8e261c28ea17adc9862be89c57acc9862715b8b6e2873e6d85e9b0ad9e9926fc98626f5eaf2c38e597aac3b62d35ea745382d57a8c28a7885e9b0e39d797a4cb2e1c68d2a3a75e8b3839e872bc8e6179ecb0e3995e77156866979ccd0e3468bb1693d14642a419f0ac819d42eca3a25f9a4d406d0ba40651434519141799ce1a78dcb063378e6578cc26a0d55e2b09b83553b5c49e2ec42671bf8ed5095c2660958055784cb267845e232c886a60c38361784caf62d35ddb2089dc341d9d6b44f903d41ed12a41e5a4f26a82d6692d07644f8f4968ed07644f8f61682d0ba3db5a032bc8b4d2d2cb262d259f32918b3d0fcc0720fc59ab2968b0227050fb2be879a2704fa71828a520b74f8f0398edb3e391363bf4ed738986973738e9505fc00e6799a0a3b6864e05f9a3a6829a2a1ca8ed61a54f5742e8f553e5c73a14b4f7f2d68b5e33f4ed705f9a3a0299a1618e9a292dbcf9639e911a43f8cfd05fc00e67983ca05f99f213a85061409a0a6809a4e66a84ae4448fae4468f7e193417f68a817e680800e67984ba05f90fa680417f0299a1600399e613e9a0a6938c1a05f8f8e44d8f763b6864d029c00e67983ca0299a1e692864e3dd91363e38fa667c8b6e68e9d6a68084f63b599a975acb6e68e8fa667c9a4a43ec64e3dd913600399e643e8faa78a575301f80553e9cb6e68e9a4a1938f7644d8fa600399e60f284ea14185025d49a01692da0a00399e63b6c4c668a4b6f0299a1e68287323b6800e67983e60f28b6e6809a466928bd2132852e3f283ed691cc8a04d84de1294b6f0299a1e682873200399e612b8b6e19350f33ee852d3f2d0f23de4edb0299a1e00399e668286363b69a3a1cc9a2a1319a45106c5c230684193b6c63600399e668283ca1969a0212b864e3dd91363e98fca00399e66829a0212b864e3dd91360f285063b699f1694c14a2b35a471a5864d5d5cc823b950fb31d90f95d4da4e66a911331d9111193c00e67983ca1934fab02883ca3ea841e2d68b660fb8fde4444fab0f28f8e3e4913644e8f763ea83ee2d79111193c3ee15e83ea2f49a521939a495d3c9f627e9dd9400d1024005113048848943ecc1a78850332ba89c5106c3ca10650072c38e613fdcafe3984fdf7878f753f5d0a640c4fcf7978f753f2d0061214ee722888ba2b34ed31f6885131ec89e2b3499b1f78055194c76e2678791029da0a029865268280a600399e613a9a3a68a84c631e46930488691194da0268a800e67984ae1948f7644d8fa6266812266a850a1409a4e68e8d8f31d9d6931ec6521ca8b6f3de90f214b499b00399e613183ca122869231d863e7999a4d029da0a02991363dd9a2a194c00e67984c615e857e694464f2fc800e679805a01c806a69099ba1dc89ba7a4457b0f28bda0fb40a767c9a0a17e853e0f9800e67983ca3e38fa615e857e66e9a2a694806a13183ea3df911a4398ed23b99a023b6865218f864e3f28e4200399e60f2806a0fa8f8244091122f697565d38fce1228b662db8c7a106841e36380a636e899a1738a8e3f7913e4264fcf00399e62f683ca004841e2da8c123639a462678be269080867a64fcb00399e62f69a0a1319a4a3938ce93b9c00e67983ca6829a2a131806a0fa8f7e44690e62f68fce3258c8a3f28ee53f3da2a00399e60f29a0a131806a0fa8f7e4468ffe4398bda04d84a61379a4a3938ee613e9a3a1ca86993b9da4a6938edf31b8cb53b4c00e67983ca68284c666e806a0fa8f7e4468ffe67c86363b68ed26804edb3e98f8e12184822d980121074ed318d865a68e872a1a246973df911a3ff86891a4c3ca12b84810fec3ca2f183f916ec08a770400f)) (q (ReplayFast.packedGroup 6 0xed95665038a5205f86ca376913a44d90b2410912a0a08b027ac89ca296877e5558df6208513b0839a1d376c17e50383b65598dda0b2912a0a08dee6c54ddb1b2817e503838e52a828a2c883b65598a520a09136376912b3699fe9376d0b24109b062c089967ac9d1627289fa296877e555912a2778dda20546cb503838e52a828a0ed956629485fa26082de1b282d5260d40e7b590b244d46cb05f823a1b2955617e8b02265940e0e394aa0a28b220ed9566294861654b8dba44d90aa42c89824298dfa3619eb227289fa1df912944ddf6e2b68ad63ac956a5569fda55b512b42a90b2410898220587ca3ac8ebe557956e55a8d263bbce0e3a4498301781d61ff9086260990a093853a3bb8fc11b2c3b65598a5a1b248db21788d91b2c9c67fa417f503838e52a828a2c883b65598a52075956205f897e2b480ce2cf90aa42b90b276b9ed61b2912a7e389aa0b5877e0198d8a3778606421952e1f1809e1fe80e65558f0221288463de8ffa27e89fe0fa869a7099b0e160844e17c512b03395622b4897e5038a520b2912a36189a21df913655587fa4218ebe36e956a7fc952d44dcc66212512b08e9562745899e74485b2059910d1b2d40e29483b655995622b48b3e42c9ed642a9df225f817e0e394aa0a28b2217e82d6185952e36e9086027830a1f28ebe5578eb255a956e1a2ce0e7e5430b503805e0a281d6484920a1b280e60c28f023c383623fe8fc21ae868a14a9cd5449c08a1ee511b2fa87b1443c4061009e6905fc20e05f46cb017823e03986ca3c0510b2ba8b4d441c0ba28951030ab805541dcb1a41d50f731f9ddd1f0c4e21f050e312c9e7d407c94640750db2ca9ef5431cb167b843f32f783f13b7cb267aa45532ee8edd09dca5e09d43672c88365105c3ce10543d70f58551155c3d6155454b0f58549107c3ce107448b0f48489120c3d212044870f48485123c3d2123478f1db878d1e4c76e1e447971db879526bc97e26b43ef0f283ed237cb1a23749ab25f89a9268c97e268436f2c8836d0d7cb220d7436b2c883693a0cb1e3a048e72c688e5236cb1a23648e32c688e10fdc3ca0fd43eb0f283e93cdd11a3cd4f074468f053fcd11a3fc509b44e90991b2d13a1b2502744e90253fed13a3fe4f3344e8f313ded13a3de50c344e90e1416d10a4164f274428f2535ad12a35a4ef344a8ef1429d12a449508f44f908d414d13e41450934519091403d00e44150a340390d940dd00e40d4f1b4298f193c3d0a63c3500b44090093ced1023ce4b7344d8b713b3d1363b3509f44d90f53c5d1363c54d6b4438d692dcd0c22dc509b4318b712a3d0a22a350974278a8d424d0962a3508f4268a8d27ad08e27a508b42489e93bcd08a27a401f3bc801d108c3ce10860170a483632c883617dbca462cfcb162cf5e8f0c6838a0a7837975dcb2275d5dd73839f6d66ac98666a5a032cb9a01769c06e7a351130f49111067cb320675d972cc9dd5685cb2e76559e72ca9da51ecc7721ec47bf1dc87bd360c98e360423726482352d4cb262d44b4f2c98b4d2d1cb262d149cb26189c9270c986270487b1de88791edc7721ed47bb1dc87b923ecb2a23e4b572c98b551fac7761fa44a70f884a523fcb2a23f48f72ca88f5240cb2a24049072ca89053a8cb2e3a84e932cb8e913a6cb2e3a6400f00399e5029c0a668545730f985710e0cb320e05d7b2cc9d790ddcb320dd437b2cc83790dfcb320df4e972cb8e953a7cb2e3a75a470f89a4577fc3e277f5d932989d91804cb2621a8d2e23d5f032bd8b260ed9f01802c39680282dd0e1cb320e1600f2cb8d2a1c48e9d802c28a52a5f630c3869e7ee5f0b2cb9f097b6c16655659f30a2828e52a9e9a54b50770d78a8a237494b1f5894a2144f4f0a389a72918b160b79eda67c42cf2b4897e2918b160b38f4a3d3913e44a907642c89a667c877e1e0890a246955a7d8955d801ce6e7ec5ff348392163ac956e2cb8e0e3739ff17a6cb2e1c59e997b1d5667b19fe9800c28e1745fff2449b917fecd9e3649e711a5ce0e1a55ec77b19f6648392163838b0e7fdce6e7f98e657b1dec67d9920e4858e0e7fcce923838b0e39b8e627fbcd9679c5feb3af9569098cb020d5827e0989fdd271cb0226182822715fe73309f2939bccd23688e6d7f8df1a097827a7f7c1520155fdb3839e357f5ceaa55b5fd326799217bccb267bc5fcf1f29daa2069d6b75a90517f2ddc22055fc755a9fc33af95657efcaee24e88bd7eecb220a283617edded60b75fb33858e122ec5faf2a89fab2b28e69410d12a410501b3349fa93dbcf6e406874d0e7caf20e75fab3308bb17e9caf27c85f733b29f717e8ce0e7e7c71a7db5f9b2c99a013f4d11a3f4439f2c9839e7c05f972cb8d263a48a1a06c9ef57e4cca639946972cc87161a55f8f25f89a57e2ccde5565f87217888d7e0d05e3c75f7f1f2955d7dec3da1684eeb00790a63ba5f373869f357ddc28a0b55f371c19f6d099cb2e0995f0b242892224b955e) (ReplayFast.packedGroup 6 0x6f39ab1451d14626a5bcf410881d42fc822207899e7bb4dd32988b4d003cdd200390be5589bce7df956575adfb66ac5bcf42f95622618dd22c39fea555817e4dd920e4858b360f18b320c69bce4318ad63ac955a55b8cde7915bcf05f8b360f1831a5039fea5558a4e4dd80de003890a75a50bf5039fea5558a4e05f9376037800e24290be559895e2538396556955e52a87821f2818a0a2881a4109ab142fd40e7fa9556293817e4dd80de003890a2cd8ad22cf83c642c90be0c69bcd374d56a5039fea5558a4e05f9376037800e2428dd25588b023af95662d0894e0e5955e52a87ca062828a6ac90427b5881a0b4877e08e89c1374cae23629fc25039fea5558a4e003890a05f9376257894e0e5955a55794aa1e087ca062828a268907a6ac443710d8dd230e5feb003896a7fa8b0e559940e291890a256955a2b58b3e42b9052251955e217888e3298e667fcce0e7d95feb55a800e25a9fc17f5c07a0465fcb033884d7dfcb422715ef702b81197bac28a41dc18a41d5ee33898e957b6ce963a4869e33c836a2389a4341a8f69550dfb22b3455f22b8175003c00e157912a7b69fa605f95422bc9556558955a1e0940e05f93760378e6e1ec9bca6905edb003855e44a9d732bc9fa63379e3639b8ac222f80861ef55432bc912a7e995564dd892a247955a5578cde21a88be02187be54bcbfe3974d1375b817527ac9ea411881d1fcc87234488f5157d56a003817e4dd940e2bd8a527b6955603787f2556892a2b98b462959562362878215789a237d90823bea0091fcd40e05f93767b69556037800e2bd8a520e594aa0a28b2255a8ea62d1956e27d8a5675c956225f8ae23629ee254b8266550830e0d78f623d98f6a76b9ed63c989a20b78de63bc87f207a5ee3294828a2c88dba0298f46421a0127df5d7305e9d717b6c00e7aacaf67c85e7f0cc838575cc18a557886a34e88fd157c82277089a10abc2ae1575ab33d9906641d400f05f937650395666ac9556037893275c955a79f9bca0035e7f05f93762b590c642c9ed641090ae76b893250380de2918782208881a26889e237c82dd75cd56605f9ab25559fc62c383c60c68b3248392163379d7255889863ac956e791ce0e2b38e5a21b8d9e7fe9ddf7ca8e9175cc17e4dd893250380de0c68a462b490c675ad0b242f9bcf7b58f2a6f35bcb01d817600d81196acd5666f2955a2b5940e291817e4dd892e2cf90be3ca90b27b590ae4148c660f1831a6ac884a0339bcf029952e6f3817a07a5bcf0ad83861c59f656f2cc667f18cde3575bc305f93767c29f6523cddbe23c88796acd55a2b5817e4dd877e0219d7276a8176216955e04b99bb1f588f9440dfb278d464f24c95567c29fd5029c28e18182dd003d562029800e19382823e099ba3ce822201a824d252c7ca237417f7c0817d0aec2ba440417f05f890a5598166556892624495565578112319894a2128a5a0219e6a2fd8d5d67cde6a2fd8bfe39a4edf1e09f8e220830b416907d05fc30a25d817d376cade1e09fca7e346cb0a08dad0a1c81675a888106bcaf63b7417f0c2817e503956637690aa41786ca0a189e20a3828a54b94aa3ac956e1c58dce0e0837a05e81ae2b2955e6ac8ea11b2d40e5598a460c28dda42c9ed61b282d6181952e7fc9fc51b2d40e55986ca67c9f656c9c2aa01546cb08e940e559830a37690aa77c817e1b2952e6c994aa7a69f656c9d40e05f95660c28dda42a9df208e86ca54b861648392167f19f1a0c183620578eb21a79db655b8dce44d46cb3af86ca7c695696acccf22394b4b0a1828a76594a91b2c3060c9831a55094aa1ae83610c2c17e0c28b4a5589b266ac86ca2bc8aee55a955a3629bce16e9bc21e09556311ca622d546cb05f8b520c2c30a05f9ab21b28c450c2c6ca558940e0c2817e483921608e82ca67380f60428112181952e76d9bca27f8152015855f15782356f2cb022709eb20599b932ff87b91b2d5665038a466c9830a2b48b3e42b9dae1b25b27265830a05f940e0b299ce042811255581666c95b6b21a88f56c9d55a1ed9ee90c2c17e0c29b172bd8b510c2c17e559830a6ac9b16311c282558430b0c2817e0759b92673846a11781126f29b266da9556311806a14edd663f28539260c85e237430b05f89820c295620a09ab1745ca8a237498305f823a26094aa7f1831a7c6498350382c608e830a55880ce559817e2c09d1255089822b59ed9744c3260d549835038a462cf90aa77c817e0c3835e05e82190c2d56605f830a52a831a2609b172b4940e2919b922cf90b27b582d60a3861654b498308e9f1a7fa430b5598ad2265897e5038a462c5817e0a29b922cf898242a90b20b59df2185952e36e8ef2059815e027955a0c287821fb87b66f05b070aa8235692ddc22065a1f2208ca6397590b3838e99484ca622d1520b2fa87b9451da4a0b4513f109852144ec42617d513710c9e4544acaea2958b45376df6e2b58966556417f085817d1b2cdee26a417f))) (q (q (ReplayFast.packedGroup 6 0x274c28a7a99fb9022c08a79a49af03789a51fdc97e27489ae44782da3d18efa42191321fd511f1fe880e421911e37e5fc70379fc5524ca36294949126acade26a4c2b30a8c262896077414888d81ccade223830a26a40d32f980d181bccde338817581ac28e0b55f8f1e09f8d819cdb636e95f9818c7827d9605f2538b51816c95e2d45feb78e8fb966ac7d625188511e9c3267fa427f1e9827e66a60573688e5d814ccde4dd604f3499b69812ce8233c8d4d3d7cf5e80c601f2c18cde22f5ffb1b582417f2c0260464edf28c8edd5d5c14201540d32f88e5d007d0ca034801d027c00e0ee809d569c94e55dcd2e3564a472a68b45027c00e0278a464dfc61280e4a470e48a4654c9756507937e52d9536569828a36f86c61819fee5529ec63d99ed63f880a617480ce037840e189957631984795d5d7563ac94255d5d7563ac959d5d5d7567f29fee8078ad22c3a0327fe890a78d8cde2b08e5e22f8d861df89a241c9df23ac953e2c59551807d0aa77c86261d6869e7ee830e3ac95517f2ceb27f25fef3869ed21b69fed7fee03224b8eb25615fef0c9866a15fa0355d5ceb25d5559734b893e23f558b68795737fb8e9154cc6f24dec6261d6523f7fe8b0e3838e662fc8b2e0c986e2685866e7c58c7e0f88a067ca92371de8acd303cc0e48d4f573008dad027c09e3d59237568912f3a995a53d5c09e303cebe3ac95a9219c62611e409f003809e373800e1ba861f34a8e9d090c61e1d6409f027941e3af9421027c39202794b63af94b9027ca462c8828a0278242565937e568953655d897e2b8860636e80de36282de3d18f4a3d5908676b912e26887f71fd8df9090c09e0a28866566937a55c95322b68241219c28a0ec8ad28078ebe55e953a090c9320378606269409f0a28b222cb8a461fba04a48d923e56595a254d897e2b8860636e8d8a42e824208fa042552830e3818b163d88f6676b908e4299ed63bc89a22168dfa0b7809e4078bc2303958a3128866428801d812e04a3af9599812cb2e0eca01e8108ebe553953a2c59df242aa03224b8922560958e21a901d811c69e1d660431b8a03f34a9a1580ec6e61d660371b6875980ccad22cf602f34988f580acd263a760273088be62ec60237af8e91807cebe4e0601b1098471804c40611c4c630c98e1a79d4c573158c622ec600b10a846d7fece0e4015ff331f8bb17face2619a49e706289e62385fe70c3835d7f2c39252f5fab062835d7e4cb0a2b35ec70c3a0095d5c3b24e1541b21b8b0a22f83425d54a477b1941a29195957b1ca3a28b941d4dfc3b24df5e1340d8f894dec3b24de400f7b1800e2999e1200383ae7b15eaf3a48e9633c869e7ab88e50cbc32e06e83757e2c18a2525f6b268830a2255f672b79daa0c289a17c2d0924135eaf41b8f720d94ddf377835d791ddf20d95dd72ff87b1762cc6625a88516f0ce263a85a4b1f588f5687ccd27f959cf217909155bc9fa28882f1559c0861ed55630628365557c7ca236555b0e1955706d81c201554ab7ea9f19503ddb60d550771f290754ddc93e76252173019e69483c92e2cf510b06281e940fc59e77885b139ad06a42d4e5b26a9dae42b8b3d377c9e22374b4b7e4888d2c5c6ba0c3a015279ca8a0d7464f29591090b3c0b611c417f3868e65003c00e05f9376503864e2c3a0120b39fa65558b4e2d480de295890a257894e558955a5578ade1e087ca2179a4a2068d8640f905268742cf193a0122c3817e4dd940e483921655982ce2c589fa296955624c8b4a0c18aca0c694aa3ac956e3a489e67fe8ad67e28e592d2d56605f93760b38b16296955624c940e03789fa27c864e003920e4859f662618b0e3838e927fe8d267ab9f6a3508036009811a6734b170b389c619342cf55995620b38a6e6f08ad2503864e8048b3e42b9dae2c583060c694aa3ac89e655b4b170b389f227b8ad205f864e8048b0e0039fea26a9f8e361877e39a9ff279142cf2b4817e4dd940e193a0120b383060c694aa3ac956e27989327c29555279c28a2cf90aa77c9dd61a783610b3c17e4dd82ce24c9bc255542cf7fa8ad225f940e193a0120038b3e42a90ae42c9dae7b589aa7e38d861df9f1a09e82ce5558b162798dde0b542cf05f93765038ad2193a0122cf90b242b9dae26a9ed64108b0e03782ce37c90bd2c5c17e5038b16193a0122c3800e3198e6a05d812e2d290860b487c67f24e6b337895a22f8ac239a6013294940d776c7822b79dda7e3600b1b09fb97fac64e003823a7c65e472c39f1a01f8d1155ac0861ee464f55a9e46242800e1939b16559464f05f864e4dd5e47003940e7918a2a28e8a46558910a5595e4755a800e79195622c08ebe5598a562d35fc70a2818a0b49fc37b59ab17edc1c67655eef04b8175791d56a7bb8ae20038d8a79195567f18af62d49a4b257894e556955e1e087ca69289a1791c00e7915f7f288837966ec94666e5eef003817e4dd940e0379556791dfc2311c96a3115bcf1f2818a) (ReplayFast.packedGroup 6 0x2cb88ce234990e18e86c21ae818a5f982164e6463b5c798fa1a784aa2cb8b3218e94d21a8a16518ec64618e864231b8b122cc86be39f8cfa4748b7232e8cb62b98e4e35a909556ccbd20fb8f8a3bd8f863c38b2e2cc95b239e94dd56ccb2e5f9963656c818a4e286c64ea55b32ca8b2e58f86c656c563731b8bd22ca8b26075820e085973e643806202580e62338cba2499635120c2e60ff84aa63e84e6622863e5f28f767979e1e363991e12184822d98012048841e5e0850a61957cb0f28a0e2848a1627c83f20fa857a774806a64988b616e97b15d9d7665f299a266389ba849581b43898715cac0a210742e70ff972a0b9981a6158d3e139581b60884aa31d982e1c8983a139982a610983e6069776048983284d581b1c88c762ca8b3204b85026068c1a61281d60748092793841d612e13614a801284c584333c8b2a2cc869e363851e1459e1e04b80c23ed81d2075852960bd82e33c8b2a2cc851e145812e030a16a074582f6088b2e2cc982a612983a6108636192871e178982d612d81a306982a12a8b2e2cc983a61086361d1871e16d9e4e3cf58436088c7612a84867878fb6790983960cc1e23529845438cc1a1074ffb083847d0b9c3fe612972a60884aa857983a60a82e65f498321d4983e3e590e23fe8fb960ccdf660c42e70ff98520b983fe2c98b32058862e0f197d10b9c16a058815605c982a60e98321cf984a2ca8b262cc847211f842a07497765f483c60b9811616c897a2fc98461ee81e285c984185dc12e074617320093ad857cca6139601b185a01944ec61644e572b0ff84aa137983a614982a5caa15d85bc0a2798cc12107572b5ca981a13c84ea6158e7a60f572b5ca977685c985613e983e1caa16e2d68b663919e6185ccc1a85b572b04d8b2a2cc84f613f983e615872a306852e3ef9e5a107809202681d207e972985bc0a21079e5e3ed9e4185ac1fe5f4615f0ff982a137985260e813612a8a122cb8a162cc8492857a16a61584fa13c983e606872a53e862617d983217094d185acb2e2cc983a12a8c6e85a981a13a983e1caa1674de94f9858cc0a33f615f60a985260e81362ca8b2e857963e859985631ba16a60684ee5dd818a23397d285893a985acb2a2cca169859cb2a2cb963e60a84fa13f84f260f97761ca818a58697d24ea8626083846d857d85260e8b2a2848b2e285a16661584fa13f84f260f977660686ba1ca80a21059e5e3ed852a062968a85795ed859c1362ca8b3231ba166606a16b3068cfe43f909e7968fb6107853202480a207581d25dd61672ca8b2e13a84ee109983e5dd86ba57b97d206288ce4e6a1630859845857c61217d615b16485f180cca2e80c6157312a1534288fa1853c0ae074614b2ac8a920d5613784d8529851c06275961437818cb984fde2e1ee807a11f613b20c9e2d84ddfea1226133792841d84bc7ca24688dd84acd1e1f888f52becafa21a893e33587aa22f55432c19541849c8362fa807a1ef61230eb8c45442c9164425f6b28c9f69847c07a2fa88361ee608b09b89c154bcbf654b5c87249a0896fddbf67299c2a12b9cd96fddc8612c84c66fd5c8770384ba721422b16c822a15c611b3839e79701dc7e70184ba7335c3b846a11e70e84ce707611f13184ca748611b7019cea1349ccd396ca2e3964f5f28b8f5d845c93a2d161130f09f99843c10e842c0fe0154c273098dd5841c8e2840ca7a2cf60ff3a68e9e3729ebd66acc6666a60fb0f783da11d60f7349895235660f31a78cf268560cf24fa0cd81de07642b4a833da906a3d98b2206287ca3bc8a8223760e708ea0e5333ccce39960ef319885183ac42e30e60e734a8e9e3a689fa3728a9e2709eb22ff9ebd21dc87601550fb29690f90b5c28e7b58fe20b585ce08e853e08d60e33218879837c23601560db01f808627060d73488519098ddb609848570aa83820df82b221560d37ca8e9d066c19a0688055042c10a03d8055833cd2621a8d5a23d8c523178a1a8084d333a58d323a660cb24c89ad831c9463498d59830cc4a4288f89822c7821f28ad282260bf3198d5982ecac222f60b70cc837d82ccbc67598fce107564f044964d7f7c15e7f75e1305a80556c1de121e3432b0ca9b050aac2aa75e60af0c6835582ac3b21d860a731280e6435cf0e43560a35c48ea65c3609f21788e1826cce23995d8b2989d896c9c2b26c949632bb896151cca3629294717b0e0962d389fa27f9ec1825caa22a786f67df86f63a5609301d9ef57cbcb1a7cb608f34a8d4d822ddaa7d99056205d04237a8815816caee81649eb2c687ca27a49632588b51821ca5203780a5820ca5203380a581fc0ce2115a0b0c7887a2b34fe76828fe57dacade1e09f69805c1da69d5ea70a49ea68055fc71f29fc581ec4a613f8e223a8564f3198972212549336e8db657f513344c964e3ac964544ccea63af9649447c4ae13284c672a44bf12e84be73747ff29094911fdc97e1fd90724209dae4218efa44882da1ff8df9)) (q (ReplayFast.packedGroup 6 0x122571f4b48eb24b044432e4844201556d702d80ae146563753b878253855b34dc86a64ea54cb06297711a4cb2e2cc869253282e6049c12653e54cb1a48b2e2cc94c657594c31b095ad474c57a2cb8b265a88eb25a6509715d86693f7cc6e32e4fd32ac8aae79d4fab2a489f216085867ac4e7f3f38641022c08a63e872663a4d8f10b84711a4cb321a488d31ad86b21aa94c11a4cb2e2cc869256f86a653446932cb8b321a886ae537441710598fd191c7421d198e9170cb262cc826a0f145bb5fd87465f9448b64d874a63e42e71b186be535418702690e1049c6ba58640c31708f3d016c122122400b0ff82e6061800a01684aa01883ea3dd9e5e7878f7a3ee8126030458b026842115ecb2e2c98eb614aceca3b09719105c746651412714c81da04984fe13d9972662872a14b4127790978d030c0ce0f284aa13981260308416120cd3e11d44172cb8b3265c9882026841610785b62d9848618d863e1919989030cb2a2cc848204b80c207481d6142850214a99721ca9989120cb2e2cc848265c979e076869214a8636192863e1c8993266285e21c74483350853207681e65e5412762798ce34f98be77a985e141850a629977e1ca81da14a405b00281860b983fe01684e612a812663399725da84aa04a979e3ea98822cb8b32116999a2f183ee3dd8f7a7878fba1a48636192863e64c998a178864504acb2a2cc8129049cb2a2cc8d3e04998be5d7848204a9799120cd3e6578faa61f850612099823ed863e7878691049cbc60fb8f763de9e1e3ee81265cd974615e97223ea86925cb863e141974915ec52e1ca850e5d241272ca8b32350812604ac12e04a41272f183ee3de8fba14b8bc60fb8f7a3ee8125120c50a350852e049c53207585b9016c4de00281860b984aa15e8f7a3ee84aa16284aa14b805a1c884aa2cb8b32124812615e873e3dd8fd239f9e5e13d871e13e979e16d8481049d97213e9945016c7222c98b321ca808a0499745002c1860b984aa2ca8b32234800a04d805a162852e36381d213d80ae5d2872a5d14d8f0b9818623484aa00284de016858a14b87222c98b321248d8e4748fde1ca808a049c1265fd4fdf14b87224258fdd474c7225d1872a425c73e3f44fdf61c84ea6514d8f3638fce15e4fd32cb8b262cc8e7e13a871e61a97d618683c539fcb262cc97fe5d2812664e4d8f33c8b2e2cc840e3068f3e14885b6191c71e1c8852d15ec3ca0fc83ea0fb857a01a8bc62f4864516ec5ba33ed78e078995516ec7222c98b321cf85ba0789772049978516ecb262cc980664f81270ba83c5022c72a1cc9935016c4aa04d88d216280620fa8f767978b2a2cc852e14c81da1d1978e07484ee0249819002c2e606188d20ff84aa139800a3dd8f867979e1e4278fd6016808a0498b2a2cc85ba14c81d607681e65e5812e074809203090e261e4c1731d848916ecb12162c1d614c41270338a0e27c8846352884d022c4aa02280722f78ca6234858a1fb8d8e049458b12a858a1e384aa1628b2a2c985320758b1216e891e24c8ce65b54b132ca8b2622b897916ecb2a2cc85b9162cb2a2c98b3221f8532075897a16285bb62d975a31d91121229796047a14d162cb2a2c9892e245892a5ac412b07ea14d049c08a1fb87921e3897e2b7858a31d9112121848a04a81262c48a0e27c85ba24289bb319884116ec88e413905e4248e0a3418cfe30588dd162d89e5cd98be14b873e11a9895022c5ba31d98ad016c00a02188b62fd9e961ee87ee0168d8e022400b0fa800a0fb408b2fd808622d87ba0228c767a58f763e09e1e3ce848a001858a0a089b9016c7ee363808a31d80620168fde0fa408b62f8cfa0224d8f2f18c0a83083ed016c7ee01883ea3e08f863e28f3a3c390a20168bc635acc0a312405b01698be33ec82e62d8b630798531016c7ee265848a016801203981e60a097c620b97c116ed8ae65391121228d8e5e4801265f90e21409875162c08622d9e961ee8996016808b5cd883662f405b122801a093400b2f68bc62f78b622d78bb60168006002806201a808a1228fae3f485ba65397be664858a64b864a15545bb22d87ba26e85ba667a11e5db49bb5c988365f148d30f284aa3ef8fb67809e1e0fc83ea0fb8006018806a2ed8b5e2f18bda2f48646137848a022d8ae5ea98d622d89ba02246475d99995061c1860b983fe12a98fe19184e662297ca3dd9e5e78788d2647850614398663ea9781234cc76444848a5e0801214090e2619464706198fe0b984aa137991a2f483ee3dd9e5e13d84ea13e9782619991e190c0a243841872ac8aae1a79d9e061463b1898471120c0a2105418712082e612a98fa137991a2f483ee3dd8f82797900218e986619085c263a864617198de15f818664946472cb8b321af86ba1a8862653e46433cf841630680a264784fe5e0463b12a84de6468bd20fb8f763e28ef60f28b2a2cb8b3213c84ee647978210995b218e864254586be53246432ca8b2e1b086ba57b463b) (ReplayFast.packedGroup 6 0x25bcaf625b4b132958b11153c3ae1535867299a111617c3a27b0419f0e3819d615ce1a3fd487724088fe1f98875614c31a0e28355612cdca3719ebe79c8e9923ccace051c14623c496f0ed896d611c5b21678d7636b4dfb36e860637e583f24b889642da03160ec7722c098330a089c160acebe3b292c91cadb8a1c9872a6d658230ec87695eccb025ec581b1dc877a7ef581715c85a5604ca562ba89bd603ce322b354ab2c3828236994a9601caca39958033198d4d5fdc9665ef57ef1898769197c65e2b357eb24a9f695f9ca6a1dc87763199d7d5dacdce5da54cb2c3877a26294c95f5ce1a2b355631b095615f1c93e5efc7721dea01d5ecca5e82257a33838b2e1de898a2c3831a2b3579f2b58912217a07680c50b741690b55e1ceca3ac92d15e0cce239757770c38f5d5dccb02270576b0a98a253d7cf5e0d8572f2c394cb38683262b3512f1b687613f4d2aa1e092b93eaccf230f8d4d2c4caea27045ef1c19ee1170cc223238bb1153caf67d1408b17b812a1da808a17b812a0ea8769022c00a2c4808a2ab809e3fd85c21534b1317b812a0ab8a922a9c7c21d64a932a48aa662784c66084aa712c979d2a4d8fa60a84ba62247c31b69a4517bc62604a45c32cb8b263af912d153cb2e2c995aa3ac95a1105da4614742ff008803605d42af10582ae13184d264642af60a84ce614412b0ab81290b5c0862fd9e950abc00a022800e0ab82fe63e982a12e84d262282d664642ff002808a00382ae0bf983a12c84ce60882d661442ff002808a00382ae13184ae105989e0b5da461be8fd104ac2d6002808a00382ae1a485ee17082fe045812a2ca8b26056897a15387c23ac93be59c864724a965d0bfca1627c976a0bf45c32c98b325cb412b002808a00382ae1a485c22a9865a17b85620f982d62ac8b262858b322a489f204a846e10a8646015807e0be83c60d5412b0f982ae002808a0038b2a2c98b3201d812a3ea80564ac92c2477916e532892206283c660c97825dd81162c4911d3eac2ae002808a0038b262cc97712a9c00a022800e0ab869217b85c215985620f982d62ac8aae2c98b325e1866e2a981361278faa01d80565dcc0fe5cbc3c615e4fab11f846e30b842a2ec80562f9807e16c46932cb8b321c786925e145ef022815e17b85c20f9856205486460154aa72cb8b324b491de1b1925117bc2d60ab80f680245c30b582ae002808a003859e2a985ee13a846e170820e15e45c30ab800a022800e17085790b5c2ae002808a003857a18b85fa0ab800a022800e2c98b320f1834a05782160598152191854e1f08faa5cb97720b5578760f994613198fd5cbcb2a2c995ca57389125714fab2ca8b262cc94ea53c891253947c32ca8b2e2c9969e5a2891259e42d70228ab22c98a1636f86c63ac92be519805629482d66018f665d99611153d7c661142af0228ab22838b2e2c98a162cc83da100854e0ab862e15d858e111845e0f1823607f815203297a10abc402101800a022800e1f082ae2a985863ea972e63e989e12d996e7a59856612572f5cb988a63597aa13398c67a5985e62b572f12c84c25ec99266469e966179905354cd223458bb10abc54e1f084020028ab22cb8b3204d97d6354871e5e182ae5ef4d535f5800a15387c204d84a63259a462c98a162cc89f235483c60be844a5cb4d5307f8216148844e35457d715387c210083da601808a2cb8b2604d97865e8d71e01557872c98a162cc89f25dc83c603f82f95dcc20e07f98192a9caae2ac8672002808a0038a122cb8a162cc85ee5e185f21c747c30d2854f101800a022800e2a997e65fd84b213397de6038c8a69187c218d97a25fba14a160859a5fa85ee60584ea13e84f635997d660497721539e1a19057a3600808a2a489f216385925e889c2605985f267984917bcab22ab866a17b5787002808a0038ab22ab8b2e2cc867217b84261c745ef2848a1617b869263f978665158575ee997a267994d612cb2e2c998435a58eb25a3583361198b612e99555ffd3aa1ae93995f4d61a3ac9611122c25e015408b02284895dfc50611e573f0f983e219c457b5f997f613197d1022c62e1c88b262cc977e0228ab22ab8a0e2a489f2059815205785ba0d2820e08581fe601981a15e8e623fd857e3689e6a19c88460f8805660c973e5ff990e1d199555cfd73e1d1974560cca0e2848a1627c9dd21d1994d60bc3ce77a57ff20197fd606ca0e285842a03258072ac8a1615882355ffcb2a2c992de4b589124ba57cb3f383f55f1d90e1319955022c7222cc8b2e022848a5f0c6161c757bf0f884a62e780555e7c4ae60e577f0f185b9105d96e63e84ca60e408b1c8808a5df84155e6c456354578713384b25e1577f1858691022c08a5df57975d283f55e4ceca59257876619a46629577f65198fe1cf9939121cc76121576f35985555dac5c20be57670c39fb95d7ca4a721575b3cc8f015d2cf0e3e1572f04a85215c8d34a3ac933d191cb2e2c9971d122c646)))) (q (q (q (ReplayFast.packedGroup 6 0x21f9e7688d83b23838b0e3b2a2261a28e66862a243329979d88dc87e79d83a63b283b23ac946e04495d60a292ce5e18b0e5a58e6e88d8ac23869fb2586830e1ae8f5e242891284a968988dceb20ec8eca5a58b0e39b92ce5e190063998d963298cc22ec81fe5e7968a43d90db1f890d9044c3b2044a00e88d623f88da23b3b295733838b0e78d8e664aa92a655c62373ac8eca0599679044c3b28038eb23b28ebe5a8887e0449e77369828279d8e5d044cebe3ac8eca5a88ad62909696044966624987822cf90ae4149dae8758d863978ca622262333138849044c87e185811188bc92624496625a19f962b0901d7beca0a0a89ef90c0c3020db622b2fd9e69889ce0e4ae92b67fd62230c9973d887c062511cbd20fd43ef2f483ed50bc602182942d510d00e3e843375119441096c25a0cd46af0a486ae0da621b3de83f5534c6b653462172598d55884c6a61ad96257d0caf27d047271c987326d759870579985883c72a6e854ab05982823699e7652a620b06c8d2e43662071f2890e20662031c19a1587fcbf62fc89bd844c3fe12484e5761ca1a27e8c66844592f0a29d860d741130448c6664b964d87ec0ae01561830a2829250c591f588a18258b43370cd991d87dc8a655961f306295e977dddf60d958832c09881558c30e55861ef05e836587acaf674461e775b8879831c782831955d69cc18a69c61e35d38d262538a9a2a788f62868e91557c90e557590f2b8990d877ca022b361db18289d1791cbb2331886e1278ca1404de4640454c325c8d5d1b1c6c653060c7831a1cd875c78287361d3217a199873ca362b789a1872ce0e7fd61c784d9f29870d9962b361bf1359e1986ec4aa34446ff37386fe6f042a70a986220be61b70a981161889db986ccda23658bb186bc94e44a61ab34b88fd665ce26665866e869cc9e21e61a32459da9867ddc62b3619b24588dd7e2c92a2179f89865ca063a4603f1c1a03d40cca5640c499b1dd899944dc94e564489318591350c2c30a22461931df8b116e4ca568369b91863cc52353618b38392ae4ac9ff5861ce0e45a916e7fd5f6377c9f61860c782590600f373a00d77dddf607b574f349894e817974e2d149db2c889d985fcdce3a449db217818a245997e0d789da85ed08e3d86173414877e2205d6b1f29d6985acd2a146616721780f17fdcb0e7fd5573687957164fc42664f584716c8bf2611615f10a8475852c1a210a9a461465ff77fd98cd55cce0e2c38e6e55c900584dcdaa78261333ba8f9d845ce0e82661130448851831d06a41f48db217905e42489da23660c383096121ad9649830c6a61b0969d822cc3611e580f2e98b9e1de980d81ec6267f8482f20c882e64b601f3508e91511c782511601b54b87b17f8c3ba1da422b08a85a17efcbe211f5f8f2de8b7e38c5e772c089ca7839e7655a5f4f2dd8dd573ddd5a73d84c67125b9329590326e48b11667c3462b3489732284a5222c88a29e88951b8c6e26678b4d482c82e482590f28d9f4d10cc9fe27e85f264384317ddcd7238c47df1f7810621357ff06288dd4e2d7fe1b086c64e25f0f7c39b997d5cb7a2e68dad7c3dab60b299d17b8c28a7ea45e717a85e6289598f2c085926635ec33738e9d7a5c9f22b35e772fc8bf6272544b1a09449790c7de2145e2b1b8a0a9786c13605d5deb2c0998f783998d779cbf236b5d9f3499d9d1f9c7e62415ddf3838e65776cb022b35dd334b81b223f443310c8055768c1ca0155d9f407a0c62b088723169ddd5ddc6ba5dd42cf0b3847d75fd6be03793f1722ccca2ec42cf0b38119721c3fe8065b8b109970a34b8521690cd263839ff63a45a0b32b888d668c5fa1d658b725198b50acc31a75e837e04b82b1667c9fa7b8599b0ea826a7c3410309a8a5e6359e2a0409db5665cb2e3899de619b59931819f75663de2e272598b0f6859d09bca5e09b598776d9fe1660c43211e54d31ab86a656f48d323494d2537597f217818a0d79a42237597b1a9828a5d9914e3e958332bd8a5660c59731c49f55657cc523179ebd271ca56271594f70484be72259471c18e260c99d9d64fc61664ec3fe11b59371dd898a28959330118992682592f443847d649d7b22979b9209b591f158991b0a68235643c3e60f785f1641dcd2739899e6bb54d31a994d163fc8522118bea79a58d75ec8b02297826e2ffa0da1ee58cf38398c734a8e9162fc31e0f985722e99db503cc97e2b7908d03bc0ee00080f162dcd2e69242f316c859e35d8571040c2a204082f162bc62e0bb426f09b9e09629c26a18b82f55d4df1a0979751622cb020c998830a08355318df3201f8e1a768866e12681751bec6fa318587f2bd8a560a09eb11c3c2b61c39d7961ecade7e342b30ac822601554d31a886aa5345877050a079051ca9a0514dfb28c9dd9376ca3237646b32948df9110c3de11042e71ac82e5396cad239658732f183ed12fc4ae12f40a729480a561acaee84554732949471407cb2e40743f30f283f1) (ReplayFast.packedGroup 6 0x2b5882e2c0836250094a644c892e0a2830e2cf90aa77c905e2c597660d78c5a57f869e05e9b890d8cad629083624e9944e4a2928624b828a2cf90aa42c9df24179ed6231963a3499d9e58880de02995ba37386ea3a748c74a1928a7e2818a27996220da8cf22968c661a78e9e353a1fe61243632b5830e231892e2cf90aa77c905e2c58362316c85e29dc18a37748c72b5919246588c624989124f39d9e4f948c72cf90aa77ca00e2c5939520bc2d222183aa0448eb23af8b3620b940252991324df8a7520bcad621f8ebe29088c64e9944e4a29286590892e2cf90aa42b90b21899df24179dae4109ed620b963a767991e58889a20378dea42f482f0a2887e7e2818a7ba89e6588836a1f18cf2319869e3a78d5a27e8dce20b884e82095b9231cad60c38c5a231892e2cf90aa77c8b160d8c3620a2a1825228dce1baa0290d8c35e0d8817a1a7a00e57a8d26187c61e3a68a1a2b08905231c30e46491964d593f24f9828a76793ce24991d22314c5b0c38ad621789122cf90aa77c905e2c588c6062a19a278835d231e00e4e542d322183aa0448eb23af8a422cd88c650094a644c96f60a2830e2c28c5a42d930a5c2886a24f8afa84a8de65b380de0b48f660d7817a86a42d34d293464109ed60b782d237d823a20788221f1877e1fc9f5a272530b0a28eb23af8a42062835e3da9df2269906a42a8cf27db8a7a84b925f5b390c7256a0bd42dc9325b38de70d290f9316c30e3ac83aa3af94a60a28112500971629d8c5a3d78d9b1a78241316ceb23af892224c970a5b3886a62d4a773ac8ebe5c5830e0a295fe52486062c586ba3d98f5e7b58fe224c80a61749d7e5b348c780388c622183aa0448ebe8608a764f6962e52095e22c586ba1818dba3d99ed63f880a617480ce037840e42d96a929dc8860ea81123af925e29d95ea4f9963a5228b160a08f6643e9ed682196b529dcebe04488860ea925e366a1822908a760628de627e8db231690c657695ba2a09fe5431c18a431944e58880de1f29fc202950c72908b162a090c62c58f663f89ed642986ba18180a669385d2033823a1039eb6361862611e8c3e1ac4de73af811222183aa860925e3668a760628a42316930a576943256e80de0c3835e64b8de62a0530b0628c5a22183aa3af8a424c2944e18196220379d694c2c18a2908b163da9df241a90aa8418cf280b50c7316947529dca422c893a64e58b1636e828277c8f7243e90aa4f38b3e1f28a764224d9b36690c5497d8fe286a04d431ca424f9963a52289320c396b643e95ea1ae860608e9ea5366c92224693ce316c28243e48c780388c5269cf6a77c906a42aa105231c8860ea81123afa18223193da58b95e24c3930a5b9830e1ae8f5e24889325b69d9e5aa48c73af88860eaa18204488c64e5925e49895ba57c830e269a03242a9df2833a1f20d749a7248893257a8d9a57648c73af88860eaa18204489a637f977628698fe3168dba3af8a422ce88c643194895ddc8860ea81123af9d868138c5b5dd88c2316a0ee4e99642062a032811d0aa77c8626811836983bc60636e8a420c38b161ae8f5e3d993f27b58fe22a080a61749d7e5af5d8737f8dba3af8a422ce88c68139d86522604f349a02f1bc8e9d761c60636e93e658e89322c586ba5ad8f667b58fe202985d275fc0ce10390b73198865231cb2224893a64fc830e2c5897e3d88f663bc88c642349a73af88860eaa18204498c628698fe2698c5b51386ba42d49a728698fe0448ebe31689a65dd58ff21a893e80b577758e97765be51d31ae8f5d269c60628689fa29089a64fc9642062830e64b80ce4749d7d269c60628689fa36e8a422c8897e2b4a03226990aa0339df24218b161f29622474cc662568851316ca1a0448ebe2428c5a81390c5316c90a0448ebe248891a46493ce4658a1a28189fa2c28b2e0d08ace21b889e7ca8c5a21050c72428a1a27e93e658e89322c596b63d99ed602980ce83b50b75139356525948a0c389223d748870448eb23b28ebe2908b360d693c20f196a2585888659d892e2b58b3e42a9df22c590b5221cebe3ac8eca5a8888642de00e574501f2b4a03243189225989686366c86a40748870c38ebe3ac8eca5a892c660a8a422c8829236e8b161ae8f6677c826a42a88865a48a5e09b90fa84d8d9a5989e72431893229d8a823bc96861f1893e6da48872c8897e3d78ef224289221f1a04e5a141133b28ebe0eca18a044816659d41130448ebe0e9a18a0ec8eca5748eb25a892c6474946a60a88862618b0242d832638985ee2b38dc627e828284d9f2a79c82163218d5542dcad65858b1677c90aa88b9f6d221c3b20448eca3afa18a5748dba0e9a1823ac96a24748a422c8969225fa2360c98e2617b89fa2818a1a2218a9a88f9686244a03242a90861f2966225c9d85221c3b25a48ad621f8ace216820e085815e63f9662249878280c90b6221623f254a02d88dd6160c386ba88b8f5d889c86e7ca618b86283b288f618b)) (q (ReplayFast.packedGroup 6 0x9b9fb25a5a12a60f843b1e08946599435f2908ad62cf90ae4148b0e3998e623298d86222877e5ec96963969f6a08ea1b659942a71ea8eca0908eb2586830e04493c60d68b360f18266290892206288c659e9e36385815a05c834a129843a2c5835e0d995d6278869e0a990aa41788e633c842614542a72488eb23b2a0325a597b21e6877e0a9966510eddf210590aa1f2a03259990fa5a542a71f289223ac8eca2908b3e80c8a7a5a5a12e2979066410881a03382a5105cf6a77c906a42aa10223742df2caa12a22142430999fee1ea82662c381123ac882e090919e46693ea2ca843a0ea87aa0448eb2090935a20b93ea4ea919a46782662c38a424f78ad60b78ac2105890a84aa005105cb3e42a9df22c589a65d942df0448eb209087aa4f78ad60ea935a20b93ea466919e0998b0e2908e663988cd233082de24289264f48d9643d8bb23138d590b7c28a4ea830e2cf90aa77c8d2e5d9835e1a7817a105424320b82660ea87aa2c38eb209094524a3929258f8b2a0b7843b3379e3621a893e4dd8aba2b28a590b7ceb258f8a4258c8ad624b8b3e42c9ed60b78ac210e937e56f443b02980de62d96250b7ca4258c892e2b58b3e42c9ed642b905242a9df258f8b0e3998ca62238a8a21687d605e99ba366962682195bd090c82e09983aa1ea8b0e3ac8a420c388da2ae8aae2b08aca38582423378e5e361816e05681720d284a629f828a10e890a2ce893222f877e54b88ca26890724209df23be835e7ee81de1a799a20b748cb5ef88ca84a95424bd90fa4cd4a7f337948e47191c224f9376296e12a54b954110eccde3978e122b28ac22ab8aba0c38a5a05e95964c9932a29f8b167ee95ee1a782ba1d68512176843a8374a7f77c90aa80c8cde5bf93264ca8d9e5508d528634a5b0a28cde0d78f6a77c8f2642a81ea80c80de232893e26bcd2e35548cb5ae90fa5bf424329f88da2b08a5a05e824252391c64708d2e24187e27ec8cd20348d4d090c30e0a288ca2c59fba1a78afa2b5824257b99ba1d695de17e89ad2bec2425794a5b0c38a421f594862b58b3e42a9df22c58a5a0d947d7290828a1f5835d236de362368a7f242892e24c96de5ab8c6655d48db2c38e663308ce20c38a7e05e88da2c58afa366948e34b86e62ca851e77f84a624183228774d9b3669fb92bed4367ee869e4de4a7f0c388da2c5835e0d9828a296c69e0909435236de36232ca421f5ddf242a8b3e80c8ad61f5482f09983aa1ea8b0e0448eb22908b2220b93aa4d6830e0a28a5a37f8ac223693de3378e5e361834a29f890a2ce891a22f93d21df90fa4fd897e268907277c9092232835d29fc28a4ea830e36993f63d7869e0909389236cdfe0a2830e466919e2c88ad621789122cf90aa42b9df223680f22c5835e7ee8cf24fd939a05e869e148843e7ec8cd23678e5d296c30e78d93de2b589122cf90aa77c8b167ee89a7366939920bc2660ea87aa2c38eb229089220628a5a514828a2be882e33789a60d78a7e2a28b3e42a905e279a12e33c9626316c95a355482f290828a062892220b96312bec92278d8e6658c8ca62b5885e81d8b3d296c18a09983aa1ea8eb20c38afa2968cde3978d8637789a63668365269ccde2488a422698c5a33ca18d377c30e0628eb23778b160d7828a50d4ddf2488eb22908f663da9df226990a641a90aa33c8b3e29e8d56353a12e2568c3e57786b251e4c5b2488f6a77c89a641a90aa33c8b3e29ea12e3378d56353895a03492fa4bd9fb1296ca420c388c606289222964afb290830e231818a2489e36296d4860a2835e77c90aa80c87d779d96e91eac2662cb8e0e1ea8326532973e7fd47ab0998e0e3b295321ea926a49b9ff51ead5321f587aa0998eca29095722b5892e2cf90aa77c8b166338b0e37392524939a4257247d754c82663b287d629648e33a48e9633c869e269836629f8a8a2cf8e6a2384a5b49b926a87247d71ea8a420c387d6231c9222b58b3e42a9df24178c591f5e23a09947ab54c82660448eca86142d32b5920d099c1123ac8eca3af8a420b4826650096a20ea94a61ea970a1f596f62b5892e2cf90b27b588c603380de5b3894631999aa2128d5e296a22a189808e11f47d72ca8ebe3ac8eca5a8934a4d183262c2886a24fa12a1f596ce24c80de2319ed642ca0325c589862bea19d231c0a67fe95fd1f5c93e21aa12a2ca87d61fc8886335879e4dd48872ec9dc67bf47ab0a28ebe3ac8eca5a88a42248818a1ea96f620bcad68118b3d1eac9220a28ebe3ac8a424c28a7e2cf90aa77c905e279907633c925d099c2d281082651baca7e2cf43631738fe60da42670b482660448eca3af8a422cd835a4f083c660a95d20a486ea59d8ad624b8b3e42a83625a18d2688046eb3898b2e0c98b0a1ba968621aa1de63f46eb2c2826657482924b18e262cb8326248818a0d890aa4078b3e5a48a7a26197b27b68ace1eaa2250d8c18a77c905e0daa0f227942d30448eb23af8a422cd88860ea82d2) (ReplayFast.packedGroup 6 0x3b38b7240d848e0f582961048dc21f49da6194865629280d624a8c42207903a3f68dee174507741d95e66d384b26ec55e713384b66d153136a99dea6d486fa4859b4941ddb3a6dc8c631309b5d1bec99e01b911517fde767a293de3b096f62c385fe5439fa615396ae52180de0a28c623e996323d1930a7b49df241790765b7894e2d189f65b78bf23b096f617f950e4c5931236590f61be98bd405cb0e05f4c6317f950e3b096f63b2997a5bc80de7e996ad17fc5fe0e59e7517fde8a0c68ec25bd85fe58c870231845ff1c395e679494867a293de0c68ec25bd8a5218293164c486a27c6823a01f825e17f95567b59d964059b26055958619e85261d35e8b3b29f025bc5e537949e773b296f1794cec20e696f562fd6de579890205e86ad379c3ae62f494329889422919a49036d0623d88de5007c0da0075da301d8119754dd524645d87037891e07a4f6f1a986023db8b1575fc6f21d95d7304ba06d75acb0e84540fb03e9fdd10ecb0e3698282272843a79d5d5341c905e55743bf0ef98bd745ca4a362a0616f0c10e0be5b8b2c3832679493094fbce0e3fd4c932c38e0e0e393ee399487b3248879694c9fe1c5520f2f0920d690c332389870a19b5a0b0e29d95680db3a6d784ba6c7417f338817d287c71a0738ea22b08aca2418a1e0e159f3249a0311d5c2a27ed46d71b5875566eddfe3229a5212946770f983e219d58af09a98ad601c1d2146576b2b99a09562cb2e5da51db0c691de4769db5209e1e62b3413f04f831a07447eb63587b502ec82602e87e94fdc3de0f885194eec0de65e53371ce9ba112fd33644784be71e53377009c2e12d9be9285ca164cd536b37d8dee754508b334a05527ac7ca29489ea4228df63be95fd39bce0e2bc9e8a3998e6e562438f3838b0e0c68b320e59a0227b89fa27f8e9223c9d95067c38e0679985460d1824ee97ee46093694fcc6ee1d846f71bd83920c6a0960d582b309e82b1460d1823b093f11c5caf64fd42b71c582b54fdc3962d342b70ad92354fbcb320c68ee54dad3ba0e483ba4da81124fb51872c39805460d1823ad93f5460d186460a1c966ac95e75c4a7328289ee29c59a33358bb11c9e20e1ca87266e1598b14b8fbe7968641647c6da1294c732fa87bd016cc7201658bf2998b55063c8ce0635117359822244558b760a987b4b08ec24cf4e7f39f83f5191c6464ef584b597891e5a057775488ea6549574b5288ea6527479b3af8799550d5423ac8ebe50055434ff8ea64fe4fb33ec806a01c9b093ecdaba01b9c212f6cbda01a83f53c6c06655080e5063c122444818e3c68fb15cfcbc60fd54d316f94d15c5caca0e156430ec9eca60845ff17fa06958bcd267caa02157fca4e7c455f32b5892e7db55ef1bd937957ac87e265878255999c909fc3c27d14103635827e04055bf0888245565c7da2135577013803205d402f012802e05d55732ff9569550d74a0fc54d37979e821628b6a0f5436f0c382921ae836d0acc34a0ac54932f0982e1e390263e454372f7a21950adb2212b9b454e6c70a0cc8e262cba1c14e5c3323899eba13f866d4e2c3920c698814ddcc9a12953472cc831a29f53372b2831e7be43770c69eee0dd53272bd8b450dfc31a0df4dbf36f85d14c2cb0e05f528f3548d4d29dd05e77c8a75497c396311436b42a8369493caf60ee8b4d48dc39675e520f203878d296ca5a16943670c386a60d94e970728e95407d01e1b086a65a2501f58286b658f49d72758eba3b19715275d6923aa96951bad01e3aa8ec6599436b0da836627586e909bd05e77c826d474df2a63351c30c998bd234d4d223441472b18145464ca3261e47f729387f52a0c91e2a04263057826141dc91e41d514728e914528fc90e7f3441728f8932062841543edf7638c90bf35f85a5105c7ca10550b72488e59424cb0a22989c1407d6623ae96cd3f9c7066f04f5710b84793a5c86a1f94e6b1b69379396d05e77c818a379c36a0d989e27454ddf0a283692cacb2a21a893e8779b6920bc62e20b4c3330c8dd5367ce0e2c39ff6399804a00ba06d366cb164944b3b02199f12bec08286f4aaf27e983a8714a7f262923529ec52607b4a5b3d5859d279c92259549a77569cb212d9ce5239c3e666248db1829429232cf3a40b482f0459db91f5c86a56547ab6578cd6353479b3ac94a506fc1be768443b22d8e5d0d7ca1a03242a740990d109bc18a27989e2239426721a8936692424361d8515044c2662c381123ac8eca2908b360d687aa09083c65e192ce4f1826e386832678d8e6659e8ca63348cc22b5892e2cf90ae414888e222885a217877e5a297b20b7843a5a5426f3b28eb21ea811209093c64b3978609982a65a2835e59e892e09b435f2c38cde21a893e4dda12a78d952e7ec426f3b28eb21ea82420a9968a58681124f197860d68b360f18266290967a2b58b3e42a90ae77c9dae2c595d60d78ac209b98b6599967a3978d86635a1d65a5426f2b08ad64b38ca63948cd2))) (q (q (ReplayFast.packedGroup 6 0x1d9c6ae30387c681695863ad876600352070038eb652f516337a9f65457c0de3d4cade51c4a877e689fe1bbc6ee48d47b32a08ef22a19fa91abc7b21ab92051ecdf0230346af30386ae458800e4879f223b0957a1ec8b4629992261828b528788f5247f839652e47b330386ae458800e4879f228788f5225d92061ec8b423b0957a457922618291fe57947b3303895e4879f227d19226303864e486916200386ae1f18ec218287b1489d16200386ae3b09421487caf630347b31ec959a1e09579486d16200386ae3b09581481d16200386ae3b0938147fc18a24787ca0a29fc257f51cb298924d1ecdb8e77587b22fa863d458cc0e0ee9539457c54e3034c93303912a0278b511abd5363039f0230386ae1c589ee32446af1ab8c0e2bc974e489922a87246af1ab8c0e7e9921e486a1c91abc6ae457818a47246af1ab915f458915e87246af65c8a4a472891e1f28c0e1538e0e1ab8f6a41a9f8a2378a8a7ab89fa36c9ef22a0828a50446af1ab91fd473c3de0f6847142dca667bc404b00f804a07493f5303cc0e48183aa54e4b072c1a0510dac18a10590b60da47670e48765303d2464738c0d1d9c6ee1d94ed73b5851d491d1ce491872254e843a027475f1b9875d473d5363b291cd54fde060fc553b1f18769205c816419520f019920d54dd532003523b3438ca1473d23a47395a152dc04201482be64d541f09a88e548ed23a1f18ec200383aa75f523b8038ebe507953654e94b6181923954ecd2a1c69e923a68a223b08aca0de8392003523b80f954a5079536490923a1f1830e1ae8ec2294800e1bc9d7e027a0e627454731e08a3d492c28e57f52033119f222ba809d47fd20247fa1c948bc94669243770c6837601f8355404c3ba003474f404874d488d5923a9958d411c30e64b4f533b0958d27ac95e44a47c718587c5208ceb620847c7488854e1f148233b095a91f1d22217e87c62bd86260038ec23ad953a50895aa36e828e2949f027c8974e4e0957a56380de57f8b1a1f2891e27a8f5225f9046566881a1df98311f1d22217e862600387c62719fa63ad947254f9426567957e0a39f024e199aa57f80de5618f4a3d4878224a9dae411a1ce37a88211f1d2222bc87c67c58e0e27e8e9a2d18d423995223488922d491df72003522f48b954e568522f492922e491524b3b19247189800d48ccb1a24780de27a52070038ec2481922f3b295a1468cad62cf47c71f191a2488c62600392077dc8eca473d24248ea1c9468c7c6189862e468800e3ad89c64819fa2472d1ca473a1c9481d4be5679fa655f94260e7938603789960e599aa17f9bca57a51a31f1861618b86260038af20d68eb6468924a491976e1c751a31898e0e1c18ff6468923248ba1c9468ce0e18b800e401920636191a1481c35a2bc97de87251a346892067a89fa678d8f62487922276ba1d55f7c03e0f7804a0f88d2a5d39f02601576f3869ece7e9908a7998e661648d963308bb210b8c527c09bca11d47c718b87c5579c71652e47c71f1954f1898ec200347c717e942229495e61d4800e3b28eb656895aa80f87121c6954e54e94ba0a48dba788997a3d980ce7b587c6566912a25d896a5db47c77888f667b58b2225f8ef21f19f02762976f4e095fe55e55e7189800e3b28eb656895aa311a03e1c6957a55394ba65e80de7c0938116adf7638c8d7e16a520b229920950acbea55a536b0b2805e03a53133048c4a8549df931ec08631e8d113ebc3d204880963b34d674089e823594c633eb84b63185217304880e2f3a15660b465301b865140ec2225344faf6ce84ce6d14583769806e26785813d0c8321fa81193cdc7ee2299569359c2225db4c4300582452dcc0861ee9e0e79a48cb4348f7a5cf47d30a09de9195dbd22039bc518fc63e6e78df66f5463f37b8dea6e542972e68ced047c11e0a59a0212c9429160c8ca09444131fb81190a5c11e6ce9b1a1319b45047c4aa41d80822fe81760c8811e0a59b4a6209e690a5c11e12a90760208bfa05d9b460c884121669f1a0d5829633b44130479b5212a808205d812e6969b3a0c890762fe957600b84126cf85826a99f1a77a899e33b918231f81da66f844a14644136d48bd65f697de04e83222fe84aa020853e18f8cee2e28c827728ace2c083526a99312169899e104463f0c89f1a1638dee6d0411f047859a163863e12c9b7a37b9b5918fdb8637b9bb9047c4aa02081760c890762fe9f1a33b811e0d582972c09f55047d07612a8bfa02081760c89f1a33b8c7e3208c6a2e69dea485811e6d984b26e9411f0c89f1a04b811e011829618f84b26ab9a666df85766e19bba267918207699c6119936918fda5e6aa9b766de9b5601b899e15d9b5e6d686563eb848e18d867a18f868215c9b621b99691195de5a3cd86420949b2e0b2844a67042970c8853e0a59aaa6de8bd61be899e19c9b5e16984131a18682189960d0a5c11e12c9aae6ee8d662f5876e0f4806e088899e09391823cb8f427879e82) (ReplayFast.packedGroup 6 0x423c36e404c3aa7c14fd30629a75303c6ba80392592e4d5320db4b3f75a8b0e00c898a2cb9fda3838d111c3c36e54c870d2a1cebe47d470f1c3836e47ea07a29aceb247c49cf47e8ea647d491b5c88ea6303474f3ac93491c3c36e1a8c3924fc46977289c821319bf10efd85e2a1980d0dbc36e3b286a20ef836e1c389ba46e86961dc89723ad93423739e9a47c997a033987a2128eee2c38e0e34f8e651a5c36e0ef89ba1fd83be1c389ba1a8874e1a598791d3c36e46e918e1828052013804247c83c6074818a1859a611c3c6a20ef836e262877629aa12256287f51a8c3be0db80521c397e626e925a46e942e1a8918e25c87721dd8ec24cf8eb64d097a247c98ce65e89fa81f46a31a88ec24cf8eb64d097a275a91f2490830e062867a149874d1fdceb64d0470f3b2836d105c18a77d43bf0db805200c804e0ef891a7c084161c387f675a81751c3c54e3f48a621828ec200c8042153811a1dc91964cc89ce47f91f60e5a05a67287824c344172bd8b2618d898a10587f681683426034417105854e4044417014870e1828b3e24384152cfd17647f91e9105cb3e1f284163ad91f91c3caf601483961c387162d489fe2429d9605e87ca42388de2178b91423c60a4199ed63ad919e4929265404ceb64714fd33b091bd366cce20274c933ad8ec24d24b933ad93152cfceb6467491b0ef891a7c09171246c3be0db80523ad8ec24be92f21fd838e75a92d6479809e24586a60c3818a1499df50efc36e0ef8eca3ad987a5e893410efc0520db8b1a2e98bae2e48b823b28eb661e92ea47c934229287ca0c39972633925a27e8db20a49d763d98ef225f932e3698c910dbc0521dc836e45b8b3e46a83be4b08a42593891a4a843bf25d83bd2cfc36e45b80522cf9f024b04b3f1dc964e4a88a52246c91a05992aa2b58fa64778eb22cf92d242a9df28038d993e9d82a5e89785374cb121669811298ca5660e436f18d805200c898a010836e5c78b2626e8af64a88a4a2478dd247791da298839660381723389f9a4aa8e5e2958d864ae8fd27d94dd3247881a15391a9298caf62c981d600c898a0138042476980e1fd817526ec7721dd89b90dbc36e37492c126eca6225a89b9374c0521538af646a9f224a8891e37492aa816839620691dd374c0522bd9f224a8891e1f2854e46a84164778adb1c589fa7a444170c3828a65f436f0148ada5f992a23af92ca38387ca2488b2e1de898a2c397a22b391de0c1818a1059eae0db8dce4944adb2b687721dd91aa37480ce03792a2319884e27e98ce60a4adb2b68ad64b29fda4aa4dd346a80522489f6e42c9ed6029a00e49449cf46f80de4bc40db2b5885e2488b1a0c3818a03688c6273908d342c85e0c38b1a46d915a47180f23d89561276c28a27649a338f89a1341c05201380420758922062836a04481d280c9a6e25692e129fc91246846132c98af60c98a7d014c0524ac86123b2931d184c0524ac86123ad9329184caf62c9861246c80524ac8ec24c894ca5e89f027c8927a47b917e4ee92dd1fdc95e5ef475f0c9871d184cd060148eca4ac405301486124c88d0a4c786ef2c994c9184c75e01483ba2bd86e23e940531bb93223af8ea64c7932a014985e47b40531bb93221dc98324c68d8a2e98af60ee861249582922c88dba014857215391b237486064b787f608e862629646ef1bb95324ca46ef184925649e86be342931e61991b2294860600c804e0ee924e27f86ee47b830e274823a7c69f423d2e06e4614d0b54c8d09184c6124c790123d29321404c6121d7cebe4c74613184875d3e9cea64ca475f0ee875d3d2df3e342ceb24ca4d07153931d2d9cd062d98d0914ac52a5a88ebe5a74c932bf9ee626f87722ec4c0f3af9341266ccda72248232bc8b451f1cbbe20386511e8c9fe493476735b9f4e36b46d70f38c1a43246af2a08b150f0c85221287a226642e32b3889a344429f0a79a0909fc6121b5409f1f18c0e4898c0e09f809e1ab9fa655f427f02786ae303882200382e209f957d0b8c6ae208800e0278c0e3a9957a09fd2020f08c45027c6ae3038766486827e0b082e2208922286b809d0b8c27e48687661ab8c0e3248eb6564a1ae56783960b894be037828a65e8fa65548f4a7999ed276b85fe361a1d5324cc0e404921909fd21a1d986ae303921e2bc827e50992063ad8c9109fc6ae3038a6609f8b460038eb644d521f1ab8c0e208921e0f0800d487c6ae5098ea6508521b30387661ab8af62d4913630387c64895207303894e50547671ab8c0e1f1854e48187664899425481cc0e2bd890a24782e22d4476730387c61d982e248786ae30388223ad9f424e142e31ab8c0e0ee83b60b8800d1d9c6ae303881a1d983960ee9205206c0de292828a6f38df647f476703787ca292921a4199042206922a303864e1ab87c61d98782489959d48acc0e19394b21e0a05a52b521b1f286ae30387c648694be489ceb6487dfe2003521b3038af62d389fe765817a237885e)) (q (ReplayFast.packedGroup 5 0x3686de4cf8ea681093411fdcebe3ac9e2a4d246ef2479fc5184c6de03686ee1fd92ca4b08a8e18447f71bb86de61e86de03686123898c911bbd82a1b7c0da1b7901602746df1bb86de03687f612a80320139e6605d47f759088c64b046df0368e1a18486de3b287f51b7c6de03646ef1bb80d91b8c9fa3bb46df2cb94c9036c3be03680521b8926e26e92823b0928a7e99f021b749bb03686e23b2926d1b8c0da1b892823ac95324a446e37c089ba0ef80da01486df1539276459891e20691a50efc0da1b789ce4a086e22bd93460ef926e2e48e0e2a14b9303686de0ef926e3ad92910efc6e203689ce1b792820e58af60c68b3226283bd1b7c9ce1b88b321b794ca4cf8b920e48ea67b793412e4c6de27386e22cc94ca61e46df1b89a521b74aaf2c485966044a8f3898b911b7c6e21b7870a48d46df1b883322a38aae0e586de4b28b933a992d12abc6e20cc8a8e3244a873b09289273c9ce1b84a6b36e828e42149c326f859a27049d33af930d273cfa63ac80da27395ee4a449cf3ac8ebe2cca04227446e31b891f203691d62a191f229a91fa48f8eca47746e303691d62c986e253291f51b8c6e23b091dd1b8cb2603691d62bd83ba53286e22734a8f2c9877a2628af25f54a832bc817d298c4aa78649d35329349238ce262cb877a26283267e448c75328b2e5e1470f3a993410dbcebe46540db0dba07a23180da4cf8e0642391ba1c3830e0d6836e0148b1a3a993423039fba3dc88e24c1885e2b989da2a3918e0ec86f25fe48e30db86362e7804e010817205984a60748d2a1bc851d231c70e0db80da42380522e488c646e91c60ee8a628169f023828d0a46b48c72e4870e0db830e29488c67c083ba00c804e7f8876217e869e274823a3d29f19231c70e0a28a520db80da0d686360148b9e01380424d08e0a36d86c27b18f623d98f723f891523a08cf223881d246388c62a084a64ba8ce260048e30c38b1a05983b24c1885e03c94aa4cb48c7146851e10386e6496860636f40db423870e0db805229081122388eb2036809e231953247148c70db86362e7804e01480da1298c6254c836e0d68052013804223193165fd8cde0749a7246748c70c388c629f919e42a9f6282a40db2c3a09a05c9d6a0588dfe1d89316467869e03648e3432870e0448a42423835a0148b9e2eb8ebe3ac91be498934a1ae86062c59a4e77c823a42a8a7e4c38b0a05983564658aca0628d062488aae23850cb3af8eb28039349) (ReplayFast.packedGroup 2 0x9f870e4cf427f2388ebe1d3405303683be231811262288c603686de1fd86de2e98b8236b83be23181120d680520138042074827e3f4836d09fc3be40480420d6804e07486de231811229080da014877209f89d229f90b27b589ba465933246f926206299922679a6926ecebe231e07a))))) (ReplayFast.packedGroup 0 0x36c3fe40f405318486de036a07a01488e2))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,114349),(3,25814925356),(7,141381939357200257403511378953),(11,27425588880),(18,16382927125648),(20,105667),(22,20493045356047),(34,114340),(39,88108),(41,37595394568),(46,15833585258121),(48,20217232912935),(52,66441957),(54,8882501906946708),(59,18151611834377),(60,7516303142908367898),(62,7085412149961353),(64,7508316108963993),(66,6836920374334601),(68,42254879),(71,14041632284717),(73,2346201817042747686455),(74,114368),(79,14177053777542),(81,8424348892370575),(95,34014852781),(97,39489129993),(99,2002451198124236294),(102,6836920374337156),(103,17412108402321),(107,59093137),(111,7296518382493316),(138,8601641915870372),(141,12252775786643),(144,2356399798393567792271),(149,6836921314907270),(150,49099411),(152,7507624618697350),(153,31998188233),(155,14538715573272081),(157,28628561032),(161,261619953289292855430646852),(165,8883192468707500),(167,41759374),(169,185157),(170,25543392915),(171,31733925933),(172,13357122403989),(173,34284596895),(174,6838365632402564),(179,4186389995052933252),(180,24202298038801),(181,62236869),(183,566856016033880803338175642),(184,1182643179880368784875652),(185,6768202503454263),(187,12665898739848),(188,6556962062936210),(191,27425579143),(192,13479879285156878),(194,12005304954033220),(202,23932512403),(203,14246448278667),(205,1959036363857531794456),(206,6838640511356036),(215,8701967509033095),(216,1089476767167578647566),(217,19662509981198),(218,1750216843839684113),(221,3970357125258751120),(222,13078217176214),(223,25543392910),(224,13078217174158),(225,13078081645710),(227,17557482739871),(230,34016149145),(231,34016149137),(240,1097585026607238968054920),(245,21043474884114),(250,39203129860),(251,39220172837),(252,39209687077),(253,39217809924),(254,20080191621636),(260,5357938585176137),(261,1443935713211724817),(262,10351841726713381),(263,39486770694),(264,20217230544390),(268,2004973011832383542404),(269,16386434632887),(270,129749),(272,15896651830404),(288,16455808141448),(289,20493317462059),(290,6836920775150724),(291,20492646372874),(297,16105367230090),(303,16240656545837),(330,17488628777086),(334,1803695023931531268),(338,21035958691346),(339,115353),(340,12815647582245420),(341,21043475932690),(343,8353081678959748),(348,16655125669522),(350,29973626925),(352,8050397425685),(354,20217230544393),(362,2347284973168267184276),(366,58540097),(368,4530145099213014178),(377,4006810751191576243),(379,66972859),(383,17482160576577),(391,17555464748174),(398,31189191844),(399,32810037408),(400,39489129999),(401,2069644981265318058560),(403,59091616),(404,11407790176242197),(405,4259574313082982921),(407,2309849960702910756523),(413,17205419656858),(418,34291949201),(420,7859334127634477),(421,7330053738224170),(424,98975),(427,558052327427864606288913),(428,25854119800345),(433,3465321331036290591),(434,17350255036565),(437,7335878853892539431),(440,34291965145),(442,8954174712627784),(443,1588051654918547473),(445,17549555483807),(446,4370915757680149),(447,34288006839),(453,59093151),(457,25549684801),(458,13081438618173),(469,14246448280199),(471,8950050333473947),(473,8954181034813622),(483,11406618723912196),(484,11406619797654020),(485,11406619798702596),(486,17488609853976),(488,59081367),(489,34275423922),(490,4602519283337364642),(492,1018473647945519507741355025),(493,14595962014340),(494,15695473642116),(495,15696547383940),(496,31860293291),(497,11407790846519817),(500,32805066917),(501,54368910),(503,15971962423431),(505,16383071558791),(506,14045668520580),(508,31595798214),(511,30120423513),(517,6038946130281401412),(518,2820188411802129),(520,34016178384),(521,2310066204542041168026),(523,27017948308),(530,15970888681608),(533,3501489495608204420),(537,31189191816),(541,2198916836179791387780),(542,16451657373322),(545,566865534806481813436712090),(546,22829382801988),(548,33067462279),(549,16311525660298),(562,48480143876),(564,8949636802314815),(566,3357092132583666230),(567,11757088458443790),(569,48318100),(572,2310156276534588028047),(573,16383207118022),(574,14321487285390),(575,16383207117966),(576,16383207115918),(577,16383071587470),(582,34157478083),(592,32002907849),(594,11757088458445326),(600,30252810385),(603,59085457),(608,11757088459230222),(614,8530935482505890),(616,6129301042529086020),(617,8601227433637933),(618,11970669802986004),(619,61972687),(623,16797136956100),(624,15147331848357),(625,66437845),(626,16797136160916),(629,8954176323240532),(630,1126911498020117295633),(633,1903624281370101055505),(634,59091661),(645,3970004593670434436),(647,17556546625183),(655,1660426326808758280),(657,30255718603),(662,8883120382239892),(664,14041762301997),(666,7443259973730594329),(668,28360124552),(669,7442766772962079761),(670,9575655502258702),(672,34016163501),(676,29975201837),(681,31860289707),(683,30254926009),(694,66962079),(702,27425327760),(705,34011454148),(708,30254925972),(709,38401764895),(714,8812477839940250),(718,8918855591237829),(719,34291943056),(721,30256771280),(722,3066725970282360642122),(723,30256771232),(724,30256767136),(725,30255718560),(728,20901605431305),(729,49156775502),(731,20287171644479),(732,16798207543956),(758,39222266389),(773,20493313791498),(777,17487962428086),(778,8213862748890262),(780,17487962431158),(784,18969802313220),(785,59085472),(789,8530729728574626),(790,32005790409),(792,22859012653),(796,16040144767620),(798,2309849960702234670224),(819,2338025255404732766882),(826,12815647311419435),(830,7860427701641745),(836,2309849960703174189188),(844,8989225404431522),(852,16662251275426),(857,22349548643861),(858,24753937369160),(864,17212950832818),(867,31199162532),(870,66443820),(871,34291942544),(884,30254925989),(886,1876493624525753364),(887,19662099984910),(889,59089049),(894,1876493624525727752),(918,14536653850295825),(919,66447596),(922,99003),(923,17557482734754),(927,3912342493732356),(928,13449173917031486),(929,1206236493492571726492822),(932,34291182830),(933,31998188167),(934,34291178686),(935,34290130110),(936,17557085609150),(947,7009925527627107332),(948,8178677569393288),(949,1145012002746276724425870),(950,151305),(951,997784500822728020500),(952,17205419664531),(953,8812409389685402),(954,7298155903778819076),(955,34291969262),(956,7588219999861902358),(957,208749),(958,221977),(961,203529),(963,207625),(965,199439),(966,1299467442984063494),(968,18767939905544),(969,217873),(970,221969),(972,201493),(973,30656531017),(974,204565),(975,39486778407),(976,3772200457488108676),(979,1750639122740687368),(980,3102076522762760),(981,31199162504),(982,15240887951174664),(983,1750392832935080982),(987,2291115287666719),(988,221983),(990,201509),(991,49156775525),(995,10384339718376452),(997,40818729516),(1002,61922921),(1003,7009926146103710212),(1004,13491067975685),(1010,156453),(1011,151333),(1013,207685),(1014,211767),(1015,12814753958238252),(1016,215863),(1017,34290130107),(1020,203577),(1021,66450645),(1022,15967657738897),(1024,204605),(1025,66450676),(1026,204607),(1027,208751),(1028,98969),(1030,8918308121838754),(1031,4582918421183233567),(1033,201541),(1034,203589),(1036,32808217236),(1037,208709),(1038,13690644608068105),(1039,8882501906942100),(1040,215881),(1041,1587346799245663240),(1044,213837),(1046,217933),(1047,211791),(1050,217935),(1053,31720030253),(1054,215893),(1057,7444104811786046486),(1058,129765),(1060,14872050244244),(1061,8809174870084250),(1062,7083676930625537058),(1063,199535),(1064,208745),(1065,215929),(1069,59087513),(1070,2092913038010362900),(1071,17281401581716),(1072,201581),(1073,62495433),(1077,185097),(1078,16386294096526),(1080,39489129990),(1084,52630151724),(1085,4367909821395862690),(1086,4584540963219271828),(1088,8917482273604770),(1089,4439367835568378503),(1090,9575588389724680),(1091,28507736741),(1092,20493313791503),(1093,2237908869945502212),(1094,16040145817797),(1095,16240626391589),(1097,15695473642133),(1098,59091664),(1099,50689696),(1100,17488628773946),(1102,33067462294),(1103,31993720462),(1104,211839),(1105,2092913033848825864),(1107,147225),(1111,1588263179654541841),(1112,1894613920153115204),(1120,28491950096),(1121,66443419),(1124,23376050819604),(1136,12531010440324),(1138,59085505),(1139,60911779),(1140,8989432377083042),(1151,2784589441151505),(1154,31327619716),(1155,22279223282185),(1156,30256767177),(1157,7504533933577),(1163,31998186697),(1164,2128589581273279505),(1166,8989226488927402),(1175,59085471),(1187,8530867040388258),(1218,66443451),(1220,3701240691969551),(1225,59093200),(1229,13078192486449),(1242,9293629689696774),(1245,17273598334602),(1246,99006),(1247,98999),(1250,55935647),(1253,8988945424400015),(1254,4601426640569988767),(1262,2572933855457809),(1275,66976469),(1276,50675871),(1283,3970004594340203652),(1286,4241209039393228961),(1287,48318105),(1290,31326310597),(1293,52765673988),(1296,188199),(1297,39220169220),(1298,2069391371005626440216),(1316,1894190812847936004),(1325,4439367833563511960),(1328,31736304273),(1332,13690644608066569),(1355,66439877),(1356,130753),(1359,49007581221),(1360,17488628752400),(1365,6836922119429764),(1366,1792762621682012202116),(1367,22967089928777),(1369,28507738309),(1370,30655221957),(1371,16995225774216),(1372,32936923333),(1373,27431622800),(1381,8178677567555720),(1385,60932815),(1388,2346092744527199895056),(1391,18973426985476),(1402,3608518558708175368),(1404,24202295128593),(1407,9856648229432337),(1419,4601920599122347170),(1421,1958964517782580133918),(1427,52791441),(1461,31988454023),(1477,17274131786894),(1482,39486770703),(1483,17415879103675),(1487,39219120644),(1490,8954177923366936),(1492,4564479745154684038),(1493,3500820990655270020),(1494,142089),(1495,6677218499145),(1497,19662107328025),(1498,11689812225725485),(1500,29046966420),(1501,8954177924939806),(1503,16455143616648),(1504,66447533),(1505,34142519393),(1508,8952248670913082),(1509,35593931268),(1510,16386965467815),(1511,7434744929869),(1516,55937177),(1520,8950050334536350),(1521,34011454147),(1522,39620463108),(1524,8952249491947578),(1530,4088820294521361),(1531,98976),(1535,6019629290723229201),(1540,32808217284),(1541,4404040660925622418),(1542,16248049867459),(1544,50688145),(1547,39487557129),(1548,59091652),(1551,1948974256737257489),(1552,8952252177885248),(1553,8882776784849044),(1554,2069753352429886537745),(1556,29569659540),(1557,66431675),(1559,34284602015),(1561,34016166553),(1562,30255718093),(1564,39219124261),(1565,4602340057162012303),(1567,64078549),(1568,55918746),(1570,55932576),(1577,29033050774),(1579,42021512),(1581,33881687744),(1585,66974966),(1589,28641955993),(1599,34279889606),(1601,8598475693652016),(1602,34291965118),(1603,45666839060),(1606,12252776573075),(1607,8246431608559242),(1609,14664681468548),(1612,4511848055745124499),(1614,24741497992),(1615,48061064),(1617,66942637),(1619,8315216164053037),(1623,17557216396450),(1630,4474692973064),(1632,15967662706823),(1633,8914999502250630),(1634,3909869936594447),(1635,14664677542548),(1637,1206236385265581291042458),(1638,50672264),(1639,8811378329097365),(1640,4367839246761165986),(1642,34016176333),(1646,2310120247737564354731),(1651,3811453721503374023194),(1657,16383070510219),(1660,24202297252425),(1669,34288008379),(1671,8989434124272802),(1678,174879),(1680,34274628767),(1681,62223531),(1708,7568867561991580686),(1729,10315903189158404),(1733,59089056),(1737,6836922120737924),(1754,16383207119558),(1762,8918857607128251),(1764,7931630646825108),(1776,7612489329617029),(1778,7191378926837897),(1789,15965778661421),(1793,6696735035908141),(1806,16243340901421),(1825,60911277),(1853,8601226628356141),(1860,29577003156),(1861,4403898424793673),(1876,3876132708717076),(1881,20079520532996),(1882,66976429),(1883,17209723298955),(1884,17417875037828),(1886,25543392918),(1888,17548607307414),(1889,9575587851280910),(1891,17418838718651),(1892,59087561),(1893,21516594318),(1894,31998186126),(1895,17551302427810),(1896,13764334260870),(1897,22280833894933),(1898,11687544483519044),(1899,213845),(1900,181077),(1901,13353362459780),(1902,7084723748284552),(1903,8425243860378778),(1904,174921),(1905,8847113526539938),(1906,2125489689979423114394),(1907,74784054865502219011070316880934038),(1908,27971654801),(1910,8811377389573274),(1911,34291964124),(1912,17350252669107),(1913,17350255041236),(1915,5174290599591316502),(1916,211743),(1919,27295045803),(1920,203557),(1922,32805857940),(1924,6837678436324486),(1925,201523),(1926,14041903603844),(1927,199467),(1929,28506688165),(1931,27432946341),(1932,29569922201),(1933,66450637),(1934,201515),(1935,40817156652),(1936,8177645701632135),(1937,1182827972285276602594978),(1938,156455),(1939,39611032108),(1941,8354875116201114),(1942,203559),(1943,199463),(1944,39487557126),(1945,66427579),(1947,4439367835568381575),(1948,8988677133927586),(1950,66450668),(1951,13081841052814),(1952,199475),(1953,34022746337),(1955,49888921),(1956,66972831),(1957,8811240487490714),(1959,39611032080),(1960,19662509981209),(1962,115401),(1964,16797136956052),(1966,17556546614943),(1967,8989294401258658),(1968,34288008375),(1969,19670831480345),(1972,66447547),(1973,215833),(1974,1206513730503195102030862),(1976,10068163423646225),(1979,14041896525444),(1980,59093197),(1981,7047339143139972),(1984,115345),(1986,6003093669052716058),(1987,4257882987718301721),(1991,33999107225),(1992,59095241),(1993,5590769657777778198),(1994,8989020060222626),(1995,7444104398663094806),(1996,34006188180),(1997,66976443),(1998,14041896522889),(2000,34016149649),(2001,30256742553),(2002,14315164078215),(2004,29712021170),(2005,33887213268),(2007,34022742221),(2009,2092772303757417028),(2010,4088820295309897),(2013,8954181571695802),(2014,32797451427),(2015,16999254146714),(2016,171793),(2017,11688645606022733),(2018,11757019470249489),(2019,17488635873978),(2021,34291162769),(2022,34016178336),(2023,66974879),(2025,66437833),(2027,34021169307),(2028,8918925657080994),(2030,19662099985433),(2031,16317300164744),(2034,7047339142091398),(2036,8599498025885717),(2037,7050432593597062),(2038,66976461),(2039,13353360106118),(2040,59081400),(2042,156459),(2043,66421435),(2044,4367909821669803170),(2047,3753479822592743992),(2048,5588619561984085017),(2050,24739123335),(2051,130743),(2052,31198638246),(2053,4401152509595623945),(2054,17414535352517),(2055,17557085608657),(2056,4602343361617167522),(2057,4422058708291650722),(2061,50689720),(2062,50688183),(2063,130747),(2066,6889819702431378494),(2070,59087520),(2071,30256766624),(2072,2092772303757417033),(2073,17484859633248),(2075,17417875035268),(2076,1071859813390835029012),(2078,115393),(2081,19251265810961),(2082,16455154102408),(2083,66967784),(2084,13764334263945),(2086,34022733997),(2087,11759150178277902),(2088,8954177939095636),(2089,970295055904879676420),(2090,50691217),(2091,29569924756),(2092,1895103678349839364),(2093,13081841319566),(2094,8847524773337796),(2095,62496969),(2096,4583551739885551135),(2097,4088957734001225),(2098,1750638641696484369),(2099,17551303476386),(2100,4602061611485199522),(2101,31048944782),(2102,29584632453),(2103,917783781660550981291140),(2104,16314218419850),(2106,16936996032198),(2109,34286444177),(2110,60901000),(2111,8988400770710690),(2114,3500503712829870724),(2115,6836921314120841),(2116,61961901),(2118,66976492),(2119,31326309001),(2121,31328406153),(2122,31058927306),(2124,5316572067735800836),(2126,14389802781321),(2127,8178469798251192),(2128,10316525698324524),(2129,20079520533001),(2130,16387093897863),(2131,7258857692533897),(2134,4440174804092930710),(2135,31181574279),(2136,25168269071465),(2137,7516303142908893722),(2138,34270170254),(2139,39487557135),(2140,7518942933828016714),(2141,14177456430726),(2142,5174431337616544794),(2143,34291178679),(2144,8878989144768023),(2147,62511335),(2148,30254901317),(2149,34291178707),(2152,11687544348772369),(2153,14183645927050),(2155,59091663),(2156,8918513877615778),(2158,2309849960703166842925),(2159,14041767813252),(2162,34291942562),(2164,11757019469455886),(2165,23380213668425),(2166,1587558317795324436),(2168,66962127),(2169,2310066204542041168075),(2170,30248091796),(2171,19672979750426),(2173,28509049029),(2174,3500503231390880388),(2175,16317309628629),(2177,5911824375046506504),(2178,54365329),(2180,4582706887329611295),(2181,32005790353),(2183,39220169225),(2184,65631907),(2188,15902169204872),(2191,17551302691985),(2192,16299557428813)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29364,get4 s29364 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29364 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe3923b3b096e548dd2263b296e1489d22648ac54e51f5227489a03e3ad96e9489c60a0a2962a3b09ea25b98f667b58eb65ba8e0e3b296e27e996a663195fe27e81ae4605223053865d487de2e270521b0eea059436cd1e43651eb275968d479c4ae72c46971a591ea12e91e547ad1ea70952071899821480c09a304a0a547eda0612e99f9082c20a35651f727d89fa30e51f33868671459c77a45951ef11887692d7d1aa1454b5b2d68b5e34051eb1a584b270251e772884ae73551df47691de12e84c66ce51df6c784b26c651db6c89b4612b9b5d447c7761de88f601444bf02784be44791da12c84ce6fe51db70484c26f8511f12f911e134994d3b8c5623b851d704d91c7691937639951c3117876946fc13612951bb2bf8bb146dcc522ec43370cd943d46ccbde39f51af46b9c1a72484ae72f51af46b9c761319be546bc4ba12c9bfd364cd563088d5d2bfcafe3848d9239851671dd916601451ab34b805235451a72c6a165467cc527ec517f2b0a12a7ec516725488f9215d5562154c730218c71273c85e2735137124809d449ce466ef4d3734d8dca3f946e31b89f9943ace467da50e716782f20d5803a470503b06e99e5401cac23a28905360c566360430323d88fa33c817a0c08e8118cc63284382ed400c62e6f04ff386c9fb24014fef604912640c4edb0388eda061405b12d81da0169fea14c4feb6ec8e3e6ee4f3f0f783e21454e4f3878e2279ca0d126fe1fe3538bea2f989bd32fc4e612f809d2f2c70255640a3028a1312d8ce3e32d498b0f8898e2628c8a2fe8bb11a3c496027460f3f3972916dc98e262a0250f5cc1a3cf42472aea195003d13662698862d8981e2af8aba26197a6091800e1cf868619f989215d859219c98d239398c213882d6551899e62a400f09183d65e9989a6218b626078abe2ae89860ff800e133868263082d662a85b615d859219c98d2267960d16dd89a09183d62d8981e0ff800e1a097a62af8aba28289ee624860e62e84665cc82fa0b28fee16d9439183cdf662445b719c858663442470f5989a6218b62607824663084ce16d98921cf83fe00345b75e98246630988662684ce2d8981e15d988e16498d20278b62467981d091d7a62d8981e26182d662a824615d859262386fa63442472d8981e6248fea5e98b6260785b6161988e088989226182d662a806e5cc82ca0918f2e37d903a62e844e61645b76269886624873e26182d662a83d65e98a0a27b98d2469899e518860e0be43d75e98b626078aba2618a0a2a589ee1c8862662483d616198d245f91a616d98aa267860e0be8e62525460f2d8916660745b72d8981e16198d262698862638986264910e0b5887e63084ce2f28cbe43990ea3fc90021a3863615c85b618351a762498d22d8981e0b29732459c466459517f6348fef39098990f5d7a60f586266248b6260782ca5cc8feb119917d0f5d7a6623822218998921c891a661685be1838fea3fb9e5e7a08f320f595be2da800210851a718998922d8981e113917d467c9861be98aa05c910d45dc3fe027516737c98b9456ce4e1be4b6345691666248b62469977a01a917662e919e3dd9e5e85b845261651a701a917662e8b62459989207e97da0ba919e3e290a201d90ca7bd83de1fb985a468cbc63048c49463dda624a865145dcb62459846a6244b636219732018918e12a919e3de8fba45d8b6262c51775cc91a645d98ba3519732469917646898b9469d732018919e3e18f0e45c977a46a98ba351973246998c946ac0624678f863c391725de8f8a4288f767978bc635a98ca142982e61651a346898c9469c0624678f7a3ee8f76797918e12a81863e5985a14098a1468c0624678f76797916662481861159859467d18e12a83e9465cc22465517726191752e7c80e2e7518f621989a131809d459d89a62184c64598f7a3ee918d465c98e2628be27fc518f621989a1cf852d45fcdf662e51771fb880e20498aa87d98b145cc09607680e545bcbe61b2516745989862f78bd262a82d663051670fd806a456d7a644dc34a5f650cb01d898a264812e87e50b35eb82ca5ce508f27b9e95405cc1a19094423404fa717f96793b7c986776452b14a8ede3ac8fa53f4d4fa3a994f53e9cea65a64e8f2868e8e23d4f4b2a688f53b7ceb614a4dbf3ad96c134ecec25b34d0b3ad85fd341d6723af9675324c0620fa46630fc870e74c465f198865d303cd8a8754bd720387912ebc70a4e54b9f01994912e4c06a50d474f01c874d1becbd61be46ef29386ed2e0ce2248e436b24783692ccc7464cd405b12d80592bac62a50747570e28755194cbd61944a8f2bca05d051cab6051414f053a1a52a1d81a0144a7f5f18051290ca9a6654a1f294a1d9274cad660f49cf2b78edd26ec0f67d248e32bca099231caea6e446c71ad86c51fdc282663474f2f79b060fc470f2f49d651b7cb322b38a0a0de461f2f4a145184d4f636294ed0efdd822889eb90dbcd3a287427f1c68d3a073861d) (ReplayFast.packedGroup 6 0x7009cd273894426a286423e4941e786807e2e49aed510d1b27379ce231b809e32f8b6f30684f60618b6e70e5437230933150bc34e0d08acd4fdc3e2771937546ccaaa4fd942e6a79d5670b9d3201891b150bc09e1329c3269e8c6e30681860768fa2797900e3ed8cfe3ad85354fdccbe04d8202786802201f94262308c664fd54270278cbe5099d560618fa24038b6613d8e7a70e54271329c3231b93314fdc97a074813e2bd83960d54fcb0268aaa12a8fca7009ce201886623dd9e5e4384fcb12a94264fd942e6a89c324cb80623f2866150bc1863e49e5e3de8fb6187932e69e54277559c2e06180623f386614fdc4aa4fd9c2270c8bce31b8c1a06194233e48fa279790c24038fb6505ccb633f8eae14b53f712a8cbe01886623dd8f7a7978fba0618f9613d9d254d5d3566f74f070b295bd1cddfb279e453b14e9bde2aa9c220199c0232f84ee1159a7a7068096076874a3c1853514ec53a02793560278aaa32f8c5e11584ee4e093f67379ce272f84ea70e875a39e8736505941f0859b5d505c3e255d933634c96a232b8fa54fdc06202781da1329d0a74c874a2f793f314d8fbe78083f54e1db120d29bb14e0da8a1329a9d4d5dc521329c693d1da926a89a9e2f78fdd2d8c3f23f28f951c5dcde7389ce631b8b6114ec4aa32f853a7149bde71a861e3de8fba4cb8f9669f84f6716453b3178c6631484aa2aa8cbe0f8845643493f614e84ea12584264fc83f23de8fba50480963e28ef63e18f0e3dd909e2f780621c585320389cbe4e082ca4e147171d681da63d98ee72f9cde7389cce6d78c6e32d8e7a1cd8e362d99356230818a0eb8b421c58f45504da8e78f9a894fddc027089c1a69e81da019932e0258f073ef8f0603882ca6ae834a6c853f3085938369993826d7453b0189d327409cd26a48bd21d285394e5dcbe0b29b5e4e1c34a6bb53830fc93633de8fba4cb453b07685394d5c97a14a98b658b50d313b8cbd433d0ce4349e5e409841e000878d4d2cc0246a534748382a70a98d694cfcff644351bb2fe83da46e8ced468cbc630491a243390d27978f7a1078c170009d65001cc160019d65435c0662f091724358d694cdcb0e4c291d54ccc1865108d014cbc1da14c4bf72fd9569307c57677240ab30780aa107532b59c968e1e0965d3a7c71a34a8e9d4c8c4aa05d500734990054c7caf2777448b05784893d1d4064d994c653a8f46538531b543951e1e095014c5d4fe1e095191aac6aa4d8530f4c3967a1a996314c3c6b61b0960538cc30e85e4c9b3268e314c1d6365394c633189bb10b3c0760b34f4782187ca29a8f450a5cb7e0a553035b187ca5c052ff0ff84754bec58647c417f05f809d4bccec254852eb31d809a236cc1a107944233f48178318816557460318088d92d7c42e2d752e32f783f54b4d2d23da4d033068d01290cac6290487744788752f5cbc22f5520b13d98750fec0620fe4d8338a8d812aac08648241472aa8145346cd1a3438d260148bb10ddc3920dd4ab71fb95e9290cab62904a6b2948a6938bce2e6e252df2439d154b5cec24d54d537718d52791501723390154b4d06a4a252cb37198c54aec71a34c4bcb6c98bc94a2c85e4a251b733c8d55425c71a34a81aa3a7467719d909631791b54acdf2a80752ab1dd877a48d52a301489524474ed746a8ed54a2c90e25251cf47391aa141a011275c9d64a25293417a1d12f2c3321c086762f249d73ab89d65c3528b275971123ec8fa0145283339809d49ec052066527734b893949bcb1a673440b1d29cfd09cc272102859d400c94e26b4ddb3768eae3ae96ed376d6f23b196f5260c12e146493b24e9b69215c7ca243905e26043831f2890e376436f09c90010aac71a0db82aa01488550dbc71a0db81ce2888381499daae6e9899e6ee52636ea926267188066e952636e99aae1949bb9401d0063a4525b2a68ca13a7ce9e3a68a225c552570858845139c89a22a8acd0cbc32e6e144bf13984bd0cbc74a6d741c70cb81c60154a832a0809d494cec25be41f3037891e07c524f3b094953c8c91e59f41eb3c881e9492d8423ad92265c4504b3ad94993d6cf5a412524721c8ca1490cca67e1523f2549dd13c9cf6a3c981e9453d14e0294e4f2b08ac619a46af0a48dba1ab4b0724f8b0654b917d31cdd0a1329c1922fcd5e31c88bd34cce4e34c523b33199a148dc906014522748a8eba489522b3ac9695425c47a4258475489ceca5a546f73af8eca5a443a31bd96ea0e88eb25b846f71bd950648d92411bdd23e59b93024bf86f5472caf60e58b510e8d1ca54183a25b9922a59b985e489522b0e89239472d22a4729f0246051cb0e896e647296d287892273a996e9472d22659b881a47296a5206c91e20643a30e89506489966e0ee924a51f83a2541922659b92064609fa65a98af28178b525b4890a20643a349196ea0e88eb659b43a30e893f1492c39a619950648d966d491c38e5419226490d53259b523f3ad96ea48d95063b296e2)) (q (ReplayFast.packedGroup 6 0x2578b0a0f688a62268462119844e3148736286876a0568b2e6578e92281942d056c76a0e4999a1d681720568b0a550a0361b98e3e146817a1ab8fc657d9522591949e1818a521fe90453f1c1123a1ceb254a46af3af8ea6528970654996ca59295fa29486ad38fc34a0d0937664784f64238b9a2708a5a15c899250b9746076978d286c3da2fb8c521cd852a38f995e3a4a17e27e8a222818a1a3719f2a2708e867d583260c783466054f9b058809d3dfc7127b04f4730ea0213bdc6ea5974eab59d967a3aa967138fcd321cd852938dc7f64434cff71b9c5e2679ac532eca3a4574cb33a48a1a13d8905102c73a102461f1878d4d260c98205d461f1878466000461f1878d4d305c42e7af4b6f37d9d09187c61e0008bee0f684621138d5625c92a225489763148216080876a0cb87364a8852a6578e922888a1a37180ca0988dae3fa969a5a496625a1975e59d461f1878b6e00040bf02f81d12e4c99e38f91152dbc08286f87ea1464b6335b8e91252c1e66ea48ab0dc83c5218c9460148c55202d976652899e5ed47eb020812e1fa47fb1fe80de5b38eb25b147fb502811252747eb0ff81751c5de4e061470f07699c51b5cec23b293f9190d3c23af93bd187c0021138446020a1be0ff817604b85531548df6172da1a6a39d0a0169c91154dca668b9d4a0169a99060c4ca75240030608002681855235584aa1879cde7389c022f48cbe2299cd201c821201d8136353845a1728641187c07632f9e1a0839b5d154cd5606080026819cde7388c6e700861e1549a8a3538aaa1169cd21c39c51187cbd221f88a632e953e7344553060800268180ae08480767379ce27008bd231b8f4273483f23e28ef61c58cb638d80020609a0601d821202b8cbe3d09cd21db9c027378bd27388c6e35384ee20f8be67149ef61b599263588dad000c002355453b13d9d21000c00214e800222a889a0608cbe15484aa0ab87ea678861e1fe845a70a845237d9c191fed83604d8522197937650b9b211fac8a61329a3274c80722f7861e190845a35346434e08e7e4d5461f32f81360848076172c4f602b893e25681d27a39ef5154c3ca000c1820009a362e49c323538aaa74d846a0fc85ca74340030608002085821267140030608cbe000809e786807667884ca68c400306084aa0009c2e678861e69e87ea70a8df670684526f786426628f923b090c215447eb1169bde662874a11a9c19187c00270b8c6e12a8cbe13b9bde30684f67078e7a3e58cfe4038fc5000c4aa0608cbe000861e353474f0ba9bb11b4d9b60d299c5187caaa1b4874e1879a9e74c870f1908fce0fc461f3068aaa2f4861e0fc870e3ec834a6e9474f67b9c5e0fc8f7a3ee852e1d2846a71546d32aa845a68983f23de8fba3e584ea688400312a8cbe00090d271a84f67488e7a3e58fbe3ed9e02796909e4388f7e30545cb3de874a43c400332f818205a84aa31b8bd213b84f6172877e1b48c1a187870e000942243845cb2f485c91b4dc5e67b88321fa9ef5172c5ca306861e0fc870e74680023e59e4a438461f31b8f763e28f7a4278ef63ee9415172dc5e2d89c59060c182355453b2e483cb05c809d060c53a21f88a61729c027379ce27348bd20609cda2039345060c5ca14e9ce221f9c027378c6e18786d26a28bd2018818239f9c51060c5ca507853a22688aa172887e7009cde7388c6e18786d21fe9a8a2299cd21db8c2e21f9c027379ce231b861e12a98f263e8cbe04d816e4cd84ea70e8e7a060874e0f247fb1dd92351d3cb7a2f984a67399a1638f94010f2c3e24fd8ace10a9db5060c09601883ca63c98fa04d9b5e0d2942e6bb93761999cba088a21e3dd909e3b381822d946d37378c6e32f84ee2db9c51187cbd2850861d172c53a229887e1b4874e02785ca2e487fa70a9c224359a791fec4ca4e09d4a4359d311d3c8a621f84aa3d19d4e70c9d36203874d1b4c53a229887e3f7809e2e485ca1b49c2e7089a7a31b8bce07687fa6f78c1a0618f923e89e5e430900e3ed8cb233f8eae14d47fb70b88a67088bce226887e0598c2e70b8c6e60d809e0ab8cbe04d83e213a9c3a39e873a14d8fb63ee909e4308b6632c88c238f805270d8be64fd8d3250b87624f146d302788a601884ca4e09d322f786d21e3ce7e71a46d3229809e1329d322f781da027806232f84ea70e873a4fc45cb0278b922428cbe1729c2e1b3c4ee31b8b6e6f745cb0278b9232f8062132996a6589d322f784ee71a81865098f92409878e1fe880a0618f9a402817a027813613d8b6e70e8c6a2188cf61ce84a6252863641986d21b382921728ef13f7c17214e4f4712a8cbe3d19c2e7088c6e2f38cba4378ef67978fc6061932e6f784ee69e4f4712a8cbe01886623dd8f8a3de9e5e3bd8fba061932e3d18fde510c4ee71a4fdf2f48fdd232c8ca35a47bb1fb87b9435c80e435453b14e8d4d46cc7ee201942a74c4fcb07981da6a5453b14e8d552e4dd561329c3114ec53a2aa8cbe3f291b2) (ReplayFast.packedGroup 6 0x6a047377a781851c3d95e3a4417305c9cd515ac56a6d740b302c91051bade4e85b46e759e8eb259c46d74f18eb24ef46d35d1974250b405b0168ef5198ceca3b096c517dd11269e45cb1729d2e2049a25172c8022019a2d034c0d2467405b1ba805a3ab96c9102c40a1e089d5162e03e4dd8e99144ce7a23641df0d09dbe0af41171c380bb3b08eb6500405b1ba96c5000c05a737800202e81167368d5e17281de714851260894c2259845e78b9a06159d216734451302e811617281de7149cde7368bba357851271e85662299cd24859a061178589159cd2e25e87ee1fa93126a2451315980b9077c44a11188f1045c0ba34b805234a8d221448c5e351873673581161188466608875a681954214381730779a89045cd46735851234b80523488c5e1cd80ba3458d2a32f84fa13f86621d69a8a550846a0779a0502ecd2e0148d2a348851214a9186397930a2c387360348c023578cbe17d84fa13c84fe04d91d611d84aa05a817202e8115144c3da0f88cbd016c002144805917dcb0e4c28cbe05891d5144cb0e3998e123978512154c3da4d2451334b80523488b0e3998c8e3978cbe0f8a1b1045c97a1fb81160f19b226eb91a26cc440b3bd878247a43876c99d9502edb260e1405b0008d2a01680021028172027937a13e80ba1d48c6102ec05a05c809e000840a486816655085ca1548d5e229937a13e894a226816e1da83420d2876a0ea850e13e86e625683da34b8052348921a2c2851217d840647380ba0468a6e26380b277345f72c2909227291ce35c908d154cd4611884661548759172ccbe159c4fa4de440b2c2852a2579f02764a05a7bc854e3578d9244a91ca22f886a21b8ac62b089fe27e852a2a181720d286d20f68bee11884662ec844e159840a14385c9102c66e17d840a1c386d63f4883a3a986c65a19d1e247966120ed46e18195d51b5dd060799a19159c4fa77f856639346d30278cbe13e84fe70e873a1c385b6190c46a40f42bf0d382bd016c00234a80590b3c6d619042bf879942d016c05a48180020b3805a1b48d5e81e8d2e25e87ea014937e34886a255083da0208afa144845e02e8106045883a1da875a76d834e10183fe473809e05d898e011813a0af9dce252d96e12d989d144c8f211185121d4856923cd77e1d647eb14393791b4e07a351846611898221d69542154c50e16d405b0b3852a2bd9f020f6800225280821b488f2357894e01487ea154845e11185122cc8b4e27d89fe01680ca5034b3314a83965f0455314a9f021538af67c8894a23c87ea1548b3211e4553112855123cc52a7c08d4611984621fa85c91b4c52a2bd9f22252854e7c083da0c988f2357894e0148b3234886d21018c1d1b4c3da11e850619b8406771405b08e86d26d19bb20169a652ccc3fe6f248f30c9852a2bd9f022c983da3088d462fb84661188b462e49dc627b88f2172c5ca16d874a1c3494b14a9f022be470f4f18ea64f0460f25299c50b3c0020b38626183466304da0aa058991d183c0020b38cbe13e875916dcfca68a81e2669456b1c39a65124c64e0fbc34a23142cf34a89622bd9f221539f022c98cbe04d8c960b3856a55c85b6357894e21e84f211d80767bd9bca12a859613e84923ec9f76183942e2cc852e3ef9e0279683ee6f79a7a85b9c29183d836656986e5e28662304860d16dcaf62c98c960f88d4631785b644a9b1636b834235c8ace34b814d15ac9620b38af67c8854e7c08b2632f813615a8d5e253887a13c847601d9ef60469bca00e84aa2e980b261f86165598d620fb8f7a3ee8cea2b3942e0c683263604ceb12a8cea16b834a765a112360c71e2cc852d0fbc3f20fb9d31358dc2a37a9c3533ac66635f85712e9d95a37a997515acaf604d8c960f88c22351846a31784566c58b460d289f627e89fe2e48bb236085ae15a84fe12980ca7844b932e991a90b3caf67c8854e7c08b920b3847d2e4cd4644a9b160d2903d258cd2a14a493f1629cd924ec59272f458b37d9cbd0f3c2ba17c415b3768ea9000cd56162893e01480023538bee0569cde7388c6e0f68c5211391027148c1a1139c521199a061189cbe21f8bee2299cd22f383ce37b9ce5162c93a0008d560569cde162896a0ee9e2e1da9cd21638b926bb458b000815a7388d56353858a24e47971619cb9162dcde31b8462319846611398226819c5250d89790f3c0661db83ce1619cba16f858a3e490264268796358899636b493b3538d560569cde7388c6e0008962257893e0148bee73883da314846611391026819c5214a809a24e4963000815a2584b932f3806e16485767398b9272e4963355896225a9f023539cde119844e6819ce27148c1a0269e2e7348bce020a1be71e92ea1078f924308ea633a84aa26049633538bee73783da31489628468736286d7864d08eb64b049631199a061139c520269ce231b852a24ece7223647fb24e89f661a46af07480be79b461f0ed8961056cd56187893e01480023538bee259895a))) (q (q (ReplayFast.packedGroup 6 0x15b85ba086463b001810a06384563568216066832f0278446476421b0f78b0e5cb99ba10b9fb1066c10a001818e1158d5a25c89661148446075800212a84de2fd83b218e418f04280060668002459810a063821a11f8d5a2598972085876a0758bfa84f893e0cb85363ed909e1c3852a33b8e7231a88666ed9a666eb90d6671486774da16274b470f00183de0008cc221b842e46ea1b215b9d3a74b8df2740421b063810a45980060f7800230b844e2f88d4a08698221c3883a3228ff233b470f2f88cc6337870e14a483b0278a9200088be2f8800630b83de20e852a33b9ebe321942d20ec0060f78402000466b67f84ae67845f770888f2734456f4ca894a14cceb2599418f0428006063819b1168199063c0023328cda338810a45980060f784e211f870e14a8ce612a81d61d6876a13a84e221a8216319942a0ec8532504818e0259a050eccfbe3ed9e0278783b20fc9d366a4911272743b370c85f66fa410b0008d42001810a114821a1118c3631f916634b8d2a13c856e0ec852918ec5326a29a060258839183c0662f5456f00183de0008cd23378ce24069fb2027898e2a482bd042c006141875a258800613c800234f916615b810a11f456f000800630d916631f8669147c71e147420b001a0aa08298221148752086420b08597ed001c00634a820911bccde11b450f1378b91120dd3e68a880e74a420b000820a120800634f84e218e420b1208006189875a14384820008006219856e189875a3508c7e23e860e1da8d3e55091ce1b6898e2fe8cee0d2834243e8ee633e820923ec00212080062198bfa15b860e0f68c7e33795763488ff1219c0020018d3e18e848115bc0020018d3e219848315b8482000812e07e807681b8529120c4820018d2e0148d2223e8961252c6e61e092264ca466b2fe83da3fc44830008482001456f14a856e0008006350866a34888fb122800115bc0020018d4219a856e14a475f0c6875d23cc4ae727466b1dd877a23e456f0008cd20018d3e34888f20f884fa46a8cd20f89fb23388cde11d8b9203d83e26919fde0c9856e19a48f3001800234f8476042c002338809e337810a23c802d042c0023378ce202788be2a48d2234b8cd231f9fb22c3810923cc20e476410b01d9d6e344993204244db2f8870d001c002307800200184da04da03e22544db23c8a863568212000800623c894a2a18d5a259847a32284da2fe8cee69182161639f312a1c8f235680020018c8a25284da2fe8c8e3188cee25688661178a85318c0063188001323c52a00180022528c633378af91b9c6e63ad8fa5252c8f2000894a22b8d59272c0367f2494b25288f211c862614a494b23c8d5a000800611d821211d8ce22e448f300188f20008cde6918e6a14a48f300180022528d4a4478c8a2f884da33b83e223c46d71b58eb63b293fd252c00200189ca25287c211a87592a1c75a647802600d8a861da4c1f13780052e9c65e1484b9304d9f39272c9ca252c0022f8800631483e214a80022868c8a3fc455f138812e157460f08391c1082d8fa63c8ee5001c20a183894a1468006260c2023564007082894a146800607f91ed252c0020018082138894a35688ae260494b082800200186261da84e202083da3148466352911e1229542146812e05d83420d28cc6228923a2638e6a43e8ee61b4995607998f9122cbfa0f684033308ff1082c0060f6820a0008bfa10092a21468e7208081fe07e8b9204b8d5a1188c661c38cc678b894a0cb81d606882621229f5614d8fbe40a9261252c94a7144403146820a00080062fe83da02084e22cc812e62d817633188ae1c38d59082c0061468ba6034c00214a8a1a3308cde06883da04a840266180d20824b933308bfa0f682022e44ba7000800614a8b321464b9323c8d592ccc08275c48f723d8e8e1f8a02111bcb0e344419b0848d59001c00614681fe05891da02740d32c381b206680d264c4007001860e11b49d77ca8f45252dc7a73892ea681460f1bc851511bc006000851a145846e2528cde22b82ce356846a183494b000800611b85161c6851a04b894a11a80765b58d5a074894618b8119252c00225282ce11d8d4a183c62e183470f7ca870d183c8aa1839b5d252cce23bb802e55d9a1d11bc5161c6851a04ba03e3df846e11c80765b58c523198c5e352a06e074811a44789d622da0ce2ea97b225249d704b807681ba11e05d97b2332962e2ea894b36b8229001c002145894a0018ce622b809e82f91da1d4846e01d96d62a14007146812e25289d612a8006145875211b847201d96d63198a870ea8119001c7221da9b5e6ed9b326c89b461c580066718bc611a9bad275c17601d89cb189846d252c51a04b852a0008cde3308ce2334a06e00b957601d847623ccc523fc48bf60d98f212b800d21bda1e3bb400714b8fbe3ed9e027878005063dce271e9a8a0639cd521acffa1da483b7009a067348f1a16ddcd22039cd905cc5b605c9a050d7ca220d747eb6a784b6) (ReplayFast.packedGroup 6 0x252ce26888491b386a221055c156027477b0628f267b847772bd839682b4633651809d05dca9e82e405300c83e25d5404f00c9f1e09a8aea0c8831e18c40330138032014877a1dd98b6246800a88f98fe55d404f013805100cc05200c804f253894900cc03228680521a28b3d00cca7e00c804e002920605d49eb1d18001252cd2e44747a71c781266d847071c187a51dcc8a61f7462b0a08b0229797b218a83aa2baa0da1dc82f62859881218c31a0e29f1d126c49a2f2432f1c2832d1a6c69a13184d26dc469b6c784ce6ca449731c9cbd02ac1b249e400b1899fe202a97823658da6189876a4228ce200289ea2c3894a0ea839280e91aa3538d56309849629b94b63148699125d1aa3388c4e25188620148e16125925a1a649eb75a80a9252c34a23947ff27a99a91a6dfb233343ff5d986d24f240ab189a03a81e80aa4e2901218995320ff974a252875a1a787fe3d9869a5dd47ff7b58fe2029821a033840e64e469b5d98e6a44c43ff54c86262c1876902ac62654c875a1a7876a0e4800240487fe12a87222c1974a252a0a225f97760ff869a3ff9e5a39a91322c5851e02a8f663f882190ffc6261d6869e1da83922c1894a5d286060a3a0a281980023928e423a990ba08e8e6a44c8a6a3d983fe2a14b07044893d2bfc2667bd4a873f89f261674a7b2c88e325d941070419e4129ad5262c595f9260cade45149630628505252d5fa3a995f524fcebe3a1436f67c9db2875427729782760dba109249dd523ea83811bfc3e67de45a30f98b860f68baa36b85a11b7c3fe16b43bf3ac946d0cbc3be0cb9a41090c6fe09045bb24386dd082c91616e40d308280d123ec07a3d048832209e35086c606086455f080855d23ccbba35a48d322d8bf522fdd12439488329f8b0521ac9264eb48673ac96890c0c85a0c048570a28f5d20ec11253e483330d8d59205c99e6d947ab1498f6d1c4df9e4ae8d2a1ea42431c482411ecc71a7df9e91109c28e36e9231090cdce109824244f47635828b16572448312096611c3c0de28f44834f0848251a46df1e08a321f288151b4da3a87546c73b095091aac856413463b21787ca2439086413888117dc05e3c145cb28c8f5116ec18a3968f1e29e456f41797fd14bca4e3d6a205122cb1a122451f2c8829236e9dee2c545071f28a4a2c8829236e87b26ac448b1f28a69049c8d204944835a1881a53d426f09b8e7a396443f61a89f649d4043770a205008c0220109da1008dda2272802200f80ae0e1440b0c396010b9c2ca67041270b9812657544034f180d303493650b9c6c60b943b350e86c2501432f13fa0b50b9c2e6531421b36ea001082c6b61aa419b19599d1051c31a389870a0ef86de051837d034c6c24e7405b6709b662039b6d001c5ca120400301680060f780021428502034819a11684521d6807604b8d5a81b88ae14a98b605d8cda34c419b001842e016850214284ee0f78002066821a1158446082852a62d8d322fc8cda0279bf637a85b9082c0060f780026428cd23308209086c05a001850a140819a034842e0f78002086847e2f88d4a4478d321008529086c0060f780022fe821a14a98b634c421b0008b32016419b001805a1409379034c006016850a034845626040d3001805a07e81b201485020f780020348d322fe9fbd034c00601681fa066850a08680d211f421b001805a06684ee14a83de10b81b201480024068afe338809e33785021138c6644685f620e872615b419b14081fe1d8418f0559db60d2a0dd04ec98e50b410b10f851d016c10a01680060008426063813a62d852a2588d5a80f8e9e086844a114807622b9a46066809e05d8046047834a0bc419b3368cca066421b14a82462cb8d5a01682ce000856a22b83c60d38342795815a18b847d066c3de30592b1056cbfa1388ced04ec18e001842a042805a0f780021c8813a11284521d6876a14184ea1bc86da4aa807635688ae056809e2a488be0d39db679582e27e38ced056c8ae12a8cda086883284f413b0638006042805a0009532550815a05c88ae15a84262fe844602084e280d817633b804604e81322e68c820d285721b48a5a3b7978e07698f9063c00610b805a0f78002063844a1148cd23378ce2066809e0cb875a286901a7ec898e01d8b922a4846d0cbcce20278cd20f7850613a92aa2a488be7ec807611b421b0ec852e24f418f001842e042805a0f780023348cc2063819a082ca1a3fc419b34a92aa21b418f3388cde10b9576122815b189847d042c05a00183de000845a0428d3e35292aa05c82ce21b86d5042c0061168456113805a000875a13a86f23528c6605c95423378ce22fd809e17d869604288064f48eb24f2410b19a9a05016c0060f78002459810a0638456356896625c819a08282162fd821a0cb9a4610aa03e056805a6e9826210245bb73991e670d421b04280060638456356897225980022fd8216082819a25491660f78cd221b863a691814e10b84ea3b5898e2bf9ba6)) (q (ReplayFast.packedGroup 6 0x1a7838259a8b765a1919237e8d9a238907230f8dfe450a0490e0c3962bd8b4e27f9d9604b8b52242877608e843e0e092a607085bd0e0ca361e091620e0461f0e5925e10f93b24eb8a4a18793c20e68a8e0e3864e4d393b64f189ce460461f0e5925e4eb861e1939181187c43e4ec92de3a993b687893c510fc43e23f921a18787fe045443f10fa0592ddd656037945d2d7d1fa6774aff003895f25784b21309915257d8f212d996510fc39610f45072e38b762d7443f10f88fe141895e379921a3b08ea676494fa5a2946e2069665141c5061ff88fe5c2921a3ad9685141c5062578de648688fe1ff8c9a3ad8afd326c1d67648481141c50648687fe23f952a3ad94f5141d0b61ff88fe20694a6062891e1fb81d614194324df8eb61204aff76496cd2bbcf2259648ff257912a8168aee7c887fe23f8c9a05b8afe2de87bd326c8fe257912a8169ef227b87fe2c9941a2bfc34a2bf83e62e18bab2ea8dae16b4aff34a8d56136c4da3564a47032805523fc95e8169ef227b8b260d083da23f890334a8d5523fccd63b98cfa3078e8a356483330b883122ec6663264897225848219e94da4e9944e58e881a58848971a1868258294d64e796022069439221c886609984e1339835221c88613184d2645488765984ca63c479f227879e22147fb3648c7919dc9f64c942df2538d2e0b783cd152c54a73b45bf09e825e015443716f867610d99dd19dc4ca13399e116fda0e67a84c668c454b1349c090b7c2de56944371349a050b7cd2e06c843615284ee13d81420b7454b2538de601d8afe2e442df2538d562bd894e0f88c8a2258be20c987fa0b78cda2b08e4e3988d7619d443734b91362538435123c25e09e805110dda4635544231f88c5210d43cf24088fe27d8a45006c3ce006859a1649aea37d9af1006c59a0f39aee66c8c0234f84621139afa6ba9ac20268c1a1618dda6b99aca19285be31d84223e49e1678e854a006848d0f3c59a30085923768f5e0f388ba1668c8232197b650b9aad22ec3ce300859237688b9308c09a3e3818522ec59a12c8c823218f5e003942e6a943cf3008cda22e88b622b859a16485863768f5e0208f560f68c222ba898e35b8d723b99d6e3d6844e31983ce3db9b0a6c09b0e6bf9ac620180021d285be81e95c13dbc4b26af9ace6b79ada6b485be0798806059938d3d7d7ba12c97a93d6c3da020859211e842a2cc4ddb0f68c223228cda22e88a204d84a680d812a3764f571668c020f699b65c984b266b85926918c8a33688a222e8c22376c3262214c233148f55186cc22376455b156861a16748eb5848112535487b23a88793b1cec65ad4f5346093ae1e093b13d1c9528384dc334f84d9176c5da175851521acc2230b8515191c64624b88691f5c1be1f545d33708c121744f4308d8055325cc961294e3f3d08e3e73a84b272d4e3f1338e3d3d0dd2272684b67334f2730e8ae93c6cc528224f072f0880e4804d13823852912ac4aa3444ef712a91c50a5c4aa46f409f12a8295002c00a02746df1b7809d3bbc4aa7bb424312a8241063c18e02742ff12a82fd11bc4aa11b4b9312a8b91162c4aa1624d9312a8d913b5d2fe027427309c809d3abc4aa475489712a8895036c0da027499b266809d0b8c4aa0b84c7b12a8c790ddc4aa0dd4eab75a809d3a6c4aa4dd402f12a802d3a3e11202748e3238809d3a1d93e0274e7b721809d39bc4aa4824e6b12a9bc933bc4aa77f44e3138809d135c4d602744df137809d05ac16a0274ccb332809d336c4aa33b44a712a84a52d2ccda0274a872168ac22d249cf36d82c512ece0a29e41631e09ba6242835608e8162273809e1339b650b1c90e1e08ade25f85ca76a904e4159f2e41e82c646441af06b8a866c5404f0ea804d12bc00e12e84b212b983512ed8f212e9825344c07e0d18ee63444e3f1309c7d38cc3526674e037509c261329cd537cc2ca5e580e91a6c69a6ec9b221329b5d1e6c79a5d24ddb3258ae9126ce02382964500cc03212641bf00c81bd09dc03209d4da700ca0cd1c4c0321c4418f00c818d136c03213649d700c89d523dc03223d486f00c886d367c03283f4d9300c93f50f3c0320f3438700c8385360c0324ae467700c8675354c03235441c700c81c5358c03245f4d3300c8ff1345c0325564cfb00c8d31266c0322664ceb00c9019339c03286c40fb00c80f9338c0326c94ccf00c91d132fc03239b419f00c819d323c0324a3410300c810131cc0327f74c6300c8d9d221c03222142df00c82dd315c0326614c3700ca1c9309c032767443300c84310acc0320ac4c1f00c995d305c0325d442bb00c82b9170c032170433b00c8339098c0320984bf700c8c552f5c0326874bcb00c9fb1095c0320954bbb00c9f292ecc0327af4b3f00c90f52ccc03276d4aeb00c8bb1015c0320154a8727f820276541832a19c2a0609cd92a1ca8613184d273c4a8771084ce7034a7f12c99d929adc3671284ce7054a1b6409fd25eb4a17512949d) (ReplayFast.packedGroup 6 0x161859201180a22139dba45d844a03e800e19c8afe63998da113801a42c864a17c860250e444b01198f1028c0a20f68a0228189ee119844a2108d4230e898a4328519028d17603e8afd011c016161804603e800e028895e45d424f0558055028c3da43283d213884b2119844a5ed994a656992a5e2986e01b876e0888122028a16d011c0fa27b8a02211884e0f691762bf919611b844e146401700580fa00399221799975005c7ee0118a1a5eb9902194806e408902e7978f3a5eb8252093801608898da15d98e642c846611299127989861011c0fa00380461799949011c7ee17a97b6202865201b90363c4862a01182165fc462b0f6898628089ee460862a211995243281e25e2462b03e808217887ee45d8afe3bb8d425e29172146844a5d045eb03e800e179c4b245d40fb17883da2af89922808a9627b8afa0d580fa49545e3256804728089ee2118466210402b2d784c600a401b189801900aca7e677401b6088aa6006800a00a809e179808205687d24c88eee31f937a5fb80460d28a5a14685e21b68571179c01a179402b006802a179c5b20d2876900acb0e0068e623849ed200280824c8876a011834a169937e15c401b0028bf20068e521da98221d683aa0bf802e1f08cc200a8d4234f85ea17989f22838a92020933e34c88420468f1917ac02e26391a9179c02a0028bf20068e52608876a00b81de3658b3d00ac01a0029822330802e339801a1d6800a1da982200b8b0e3949fe21e8862a86e808200a8cc20af834a0ea87e280d8b8e3fd859e0bc85ea17885e630e8bf629b462b3308bf22848a0e18a8d311e8ca06280898e33a862b314a0e9006cbf2002809e1b28bf20028cda7d5862a2c0898631f8c823218c8a1e885865fb83ba0d0942e42386722cb9772487a0be84e8002006879a44c87b25cd82ca62547b312c864a63747a3261808a50b87691e2c6824e747873368b02795423308c85711ddce9a2b3470f2828a022648a451aac9f627f80c90a1c286378842118ec04600a9321187c4c66fb461b2e28b9a07a45ff0859f31174c14e83884bd162c74200042c729382c500cc3e200c455f2478961141cb9614145470198f05150cd7e22e448b0f8861906bc3b606b446f020855d109c3e635d8ae9108cb1a18e41df0d381dd0e6c46e366418f05a818d0e3cd2a162438323d8d9d0dec9161e085ca07686aa76a4043010a1d50ddd07e41687822b7a1a10c5d2d237742db347842107accea2f28e65071caf62d189ee2d4843e2c98e1a38b82bd051c55212f4023051801e1dd823a0e58af61938b4e2d49f4627f890a765817a008918207181ea3b082d907ac0de18281e90b6c43e525838e41241c70e5864e008925e051801e2b68dbd008c3962bd8b4e27f843e1dd807e7658eee051801e497802207182da3b093cd0b6c43e4978022051801e1dd807e0e58af62d389fe7658eee071838e3ad93d1071d25e10f8ec207183165aa41c73ad8af60e59f46497843e07194760e39479071c43e4978af60e5a05e0718ade2d389fe765817a28a877608e860a2b696ce3668e5e36189aa42e90722789291071d6b60e396b9008c3962bd8b4e27f843e1dd807e7658eee05e925e7d180228178146007823a0b683764649072417928a3b08eb6071948e3aa94890ddc97e3b08af60e59f46817843e3ad85fe3aa82b652096da10995e10b6c43e051801e0b68ec24f683170e38d090b6c3962bd8b4e27f9d9605e87768178146007823a4649072417928a0b683133b093e50b6c43e0e58af68178146007838e3ad93e9071c0de2ad41472bd843e00287a20dd401f0c48ea61dd823a0c4837a643907225f925e10f801e59e9652878854e0ad966a516848a571401f497877601f861e0c4837a362839600781465fa878232b81560b692ce5a28ce20e1825e07142db497843e1dd807e18783120de89961ed8396878854e2dd80223919a25051d6668789655007c77608e837a6439dae44890823be90723f68d8a2b88a3625f925e0e58af610f89164b7885e7d996664a792964a6a0721e1814615382b60ac8caa5809456570869e38186060a38dba17386b249b82da17485461508316007437b0e58ea6193831a0e587b25a543130e583121c38db60e0861e1dd807e497831a0e5843e7e6839a2a3864e27f8a2a2bb94620e8967e5969d960de80de1f2885e05e8eee1a788de36688e2419906a37f9042452881e3ea8e811c3c39610f83820e3864e5a5438319396910c4c61e497843e28d83120e0878a5a89676878854e2b787825a1870e51a478b0e5843e0e68a8e0e3946e5a28cba59e4383598838e599431328d897e187877601f823a49783962bd843e0e09652598929e4a58ade7e68a8e2d489fe595890a765885e05e8eee3668a822388e5e5808dfe36189aa7d9a07241c878a1e1905e49ba1d282783120c587ce33d8eea43b8cb50e0c3962bd9f4636d861e1dd807e08e925e0c683962bd843e2d38b5281789fe2429d960de8eee)))) (q (q (q (ReplayFast.packedGroup 6 0x1239b1201a801214d9a3202b9d4226b9d4a2f18c0a5cf8f823e285b23ce90a231287ee2009d3201e8bfe1ef9fd601489960b0821e092448f004853668c80ae12384bd0fac3ea70b453714d9cdd038c1863e78f0e31d809a03a80e2247933114dc0ce00484be14d84ee11d453700484be5109c2e75081e60188c221fb880674c8bea02189921ef401370b9a9e73784be2489a32018878e75088ce004932e3ef8fb6780909e2d6a145004dcde7509a9e076813633c996665b80122829d0a14d9c6a3089016204880631a9d4a74c84a646c88b22278ba514dccf25e6401375088ce076809626f80e271a8efe3c38f164278fc20048b6614d86b613a9d211e3da9e737892268c81da70b806202584be26b878e0b080e23c08f7a0fe8932279d2e274c478f6a79cde2489a320769c2e01884be26b8106279893274c8bde2829d0a27c878d282c2ca4e149f37379a9e2489a3226b84be24c9d32435845675249e773793620fe492370b91b6248809202d9c6a4388f923de89e60fc9d322aa987275249e701d84be04d89ae11b9321248c07612f81366a79cde1f08cf20158d4e116846a0009c6a74289221d29989273dd4a37a9d590fec3fa7528aaa0fc9d310eec0020ee9bb11c2cbe61094547752854674c88a61c249bf0268ed926bdbb20ed8001264d12a000483b1149c691c2c0ce752840e304854660b847a74c8fa278b90a21fb85923128bbe75645977c08001110c70a2828a062eb9e7d081c0ae0819da1064c1920f88441064c192110c59a26241931108c8a339819112ac98e12b83e23228ae9110c9ae3378e56394807e1668bf202285963508d4a11084aa75b8f4638c44432e58b8a281899212b883a04d8441165c832165859a314847126bc59a26281932fc8c8a33688a20648b8e1b241930d281361668d92064461f70184b218749ab50b91dd042cb963488cce0428519268cb0e3988d963688cc22468ce646a8c5235642e76aa82e66d6498b0d291dd258c3c6477495f33e8bfa2fba08d1fac7ea6a245e31f08d4e12f8bee178495b30490ce31245e76ee9bda1339b79175c38e25784be0ab8886179a03e226454301f93210e3c54224289ae0e34543152894e0e3caf610f863a3978b2612f888604d8a62053807e16b85b2175838e150942e2b38b4e0c989fa27f913a256495f12f81360ab88862588a622c2895e0d1834a44b84c5258c07e257c62616c45d7175865a256c5722e684a5226c7e61a642432cb8cee2b3824208c404f01d812e013487b226887924fc93e5dd4933229808629844e704d834250b84e6869492310f9f0218e48ff518967e59691fe53b47771a08f99197d26a1a092c515edb361339b2d131ccee1dd41971978775064c57a38c97ce5f884c65fc4013064801206548f73cc95bd23ad7621339741237c4ce1309ac922edae212c9af5134c42a5b584790dfc4d273d432f75e837e0cb8a2239b44d329a84d21329ce5213c05e48048470e88cae525483b280898e3c941130e98111207ccde00643bf0ef94651ffceca4bc433327e89be2ee40330cc87023b8803219b47e704d8cee3a6942d1f4c7d213284ce70c47d375584c671147cf6e99bb66719bae6d790d669947c30f683e212f454b380854a13384c670f43af1a083c906fc1be1f980550e2cc863b741130e283ae4d981124ef47b31a187a319e878b3b29645100c0823bb40d303495b210045e704d85e51afc34e7958ee60af46a334c8cd9191d66a06294e518ad6522459655180c34e0b845f323a868253d81125a645eb2b0a12a2ec442317a84221e293c117ac67a1a193a658e892259145e71128529178cbb22e08bba3a443e70f98ba916ec6d624b892a1918eb65b2453314c965d12ec67a1a1928511bc43e000444b2c3930a3bd44236128932279401f00793c50ffc83a5a7430b7528b9e74c42d77349a067368b9e71442c7041828a0a3935d047dcca1d19d0d041c1064d392d6007935a4558c35041c01e54c9359013c0ae015401f39c804e00786d503fca3225f8ae67cb842241c89a1007c04e3ad801e153934d007ce7201381162bc8eb610f9fa645a93b24eb8db610e908a4608f521868d32007894e0b193b5007c04e007936610f93b22b7897e7e993ae45a8e7203e93b6071885e16e939e1008e7629e40fb2b78af2358a12a7a18e662168d86329830a875404f39c804e81e9541013e07a3ac804e1a8936d013ceb2422918a2c3861a34c8d220138cde863404f3ac804e4d4937e4e49fee4e886be03e93e210e918225f93d62b7885e12e40fb7fb93a2422918a2c3861a34c843a460888234793d600697ee3978e660e48d862b0936e48b83fd013ce72153804e55040a303f805501bc76e01b860e3eb9021011c71a1454017574860651a400f261800e44383ca005800e26182d5005c00e023898644383da26489ee2bf88a604d80563198105003d17600385e228089ee319884e210834a0848afa047400f1788abe2ae8a022818a0a27b8016) (ReplayFast.packedGroup 6 0x6aa43137359a062019cd108cc00a3898e1a14a41330c98231027c09e2fc87867794103002809e1a485720ca81922fc9de60c48cda31f800a04c8aca2b18aa216784ae1a483de50b831a040833e021815e2ab89610cfc00a12b86920f7a1ba85280550cac09e15c898a16b43132fc9de63368c820e2430b0a584bd0bdcb323d042eb002945e75494610b1c15216f41ab06a838505edaee64182221e540e712f9a06025817a039856a0d29aee641936a24e42c3153843e52042a70a295fd041c00a041961504ec9ea1629cc1041c00a51a969a53d830e21540fb13e84bd034da3e3919a21002d37a1b6a07a002408b28684ce202401b12f88860ab8899002c00a20780d1002d37a034808a5fb8bfa0f6801a0028b2e22b88a23318dc23568d1a3a28139002d7ee0d28342034801a22b88a222d87521a783920ea80020228b0a002879a44c893e2c18cc61a08b220c39fba0a290fa5c68f663dc8a52423849a36d91522708e825c38cf225fa0be2ca93023bc408b18982a600280d200688a222d84ae03e8106022876a1d6834a506942e23985aa3a284d90a9da46034424309080126b584b66bb428772484b672f424323788b9034c6261da875a09080d20e486f22c1426717d975a4da4243090826612f42432c38eae00240d309082664df937a18980d1099c3da3978b0e081d08a3658c8e31481e9034c00a1da83aa0818cee13e84ea35384660008a16099860602081360d0834e034994213398e9081c0022858266181820613084b273142431898241099d5f61a095b5090c08a12f800a1da88861f9420771d84ce72541177b483264be410733784bd03ec8ae12f40d30f8819613d870d02ee07a007811602e8ca60078af67c8854e041802210fa1e203480fa4608a3a8038d2a0b182063b093da09093cd096ce1e4b2421f7798d7235b98c503ecaf67c8843e12440d387880ba329801e2bd9f221538106008843e45a93b24f093b64d993ae2b98a52217828a090890e4608a5687f8cfa1a7a03e4e7976660ca1723d840bb0148116007caf67c8854e041802210f80fa3979dde4c28d8600780d23ad93d24f793724ea97663d89dae02e40fb2bd9f22153810610f8cc2334821e0078eb64f493de466825a253a1ae35891827a1878203e8ce5096c0223ad93720a28af67c893d2293843e4f78ca64fa843a4608243243885e1f2897e2b787820a1421f008a1e2012cd2a012886d081c43e006917a4ed8eb64fa886e0c441e331b88d9077c7c23558d4e051cbf625e414336b86ca5dc40a309680a102fc05200040bb875849246040b359a93b253996522069459014cd2a3538c5e80f8d4e1f082462bd9f22846843e3078e9227e8bba3718b4e0148fee02c846211380ba146834a0208eee03640bb2cb868e1288242131833e16940b312f838e1a34053846804e35c8b61013d16e2318dad004c0127558d2a26b804e00080521c880222bd801275580ba397930a39980d23849d2213e8145014c00201389ae014a07a00740530048d2a755404f000804e737801275589ae659996e1538af60149a9e0769a326ec80762d080be351843e7c88d2a75281de39a811a02d80b271a8d7a1ba8df61ce8c3274285de74840bf0048d2e755405301483966ec4053013801275588ee26b996665b84fe12f812e21e9bb22d0942e1ab8d7a1548d46273404f737801275589ae75081e20799a9e68c9bb204b80020e58d2e853401346d801245d801202f9c6a1139d4a0139a3273780520769a9e26b840201e887e74c920e2f0880e0a940bf0139a3273780520769a9e0049bb226b81863e48f3240980be100807a0d2887e74c9b120c29da61189d5a742858617d9cf902fdcde0139a321c5804e68c9cde01481da6a79bb205083720618f9278e80121359caa121863631d812e0ee89ae659996e4ba933239c88c21c7a17602f80c60818b42289874a1779d09081c12e0dc80be22a86220d283ca76e8979050dcde0139a320619e5e3ed8f9674840530139a32737801233c8052353844e1cd9c69014c052742874a73740530139a320048462111854671a404f0048466752845e2db401365b996626b801201484be04b9bb20509a321f0804e09980ae13d9d220879c6a3069c2e0f288fa74c8bde0fc8f763e29e5e42880c274282ea08187ee20f8d6a752426701d834a2e483421f98602199832a646a14e24d8205050c21e71a80120149c2e26b806206181423e4807a3de89e5092d42e19987e5087c01213b84bd050c05270b81863f383f901ec8a601ac0863bb405314d9a32014883a004853668c805233c84be11a9c2e7528bc61f0804e01d812e02b89ae659996e1d39ef61fb91a24c88b3221f82662c284c613d895a8539d320ac832a1998c79014c01214d9a3274280ae70b89ae659996e1239b1201a84be050821e0928bda0fa83f67568bb62f79d3220da12601e9fd626d89b2014829a30a82f60d087f9092c01213b9c6a70b8f76797841a14e421f12f9c2e)) (q (ReplayFast.packedGroup 6 0xe284b1139c2ce18084e630d44b312c80ba3b293a1180c0ba18042cf02e82cd197d21200746477cd8601128c4a2037839d097deaa007410b0978355002c00a04240b300280b1044c00a044464300288fd0efc00a0ef45bb00285b918cc00a19143ff00283fd17cc00a17c462b0029249189c00a22544830028481188c00a1e946130028865181c00a1d8412700281250ecc00a0ec460300286d5177c00a1d745db0028d0516cc00a1b942cf00282cd16bc00a4c345ab00288a915cc00a4c145530028611151c00a5f4453b00286f514dc00a3e94533002901d14ac00a830412b002812913ec00a4b144eb00292ad139c00a45a44e300292bd0f1c00a0f144db00295d1135c00a59a44c300294e512ec00a4a944b3002939d128c00a4ec449b002967d123c00a5a24487002945d109c00a582442300294e9106c00a572440b00296810fec00a58343f300294610fac00a5a343e700292b50f7c00a5a143cf00296990eec00a5a443ab00296750e7c00a516439700294690e4c00a519438f002946d0e1c00a56b437300296050dbc00a50e436300296110d6c00a49a433b00292cd0b7c00a53c42a300294ed09dc00a535425700294f5093c00a50141cb002871d06cc00a5a7418f0029619052c00a58540f700295cd014d00209d8af6002894e5698d3e0f380f60b7834a09581b2072814a0dc912a8788b4627f8052093818e77885b215885da1c74277138825706c894e5698be210f825633641b3002894e5698d3e0f381b202e82de250801e878843e3668822299a092100869624a8fa63ad945a00ac0de2d7802a19a425719d87f1052caf605241e31198641052c94e5698b4627d87f234f80f62f882de145886a115844e0d285b2109859d03dcb562d489f63d240bf22d808f0028256023843e4618529023c08e22d87c1023c25603d8cc63438c5a0ce808e02188a615281660029fda10f80be108831e1f5408f00280f63438cc60958aca2b18ca20ce814a3169fda39c843e0239e26885831e0c68b32024842a3a5827622583c60049bb60789b3109dc2a209d433b03d8b9a2e28b7a35440f7095835a3358c062ff8bea1eb830a175833a03da15d0d6c2562b28bba631433f00284ba197430747d8ed109bc00a14a425709b8c060f6825622d88a610f8d5e0c0c00a3078c522f2852909bc25622d843e12f813608c8e99095c25609b829f261800e789426f22d8885095c00a22788b204a8acd082cd7242f411700281261c78e3d03cc00a34440532e183da0f9404f0028e5e7778d860db9229012cd3644d917626684bd007c05200781ae0e3401f012801e478830630d94fd012c0520e39f02007a1e20cf843e045805202e818a0129272587854e217891650f8ec20a2829e588404b02e80520128ec2014801e878833e06283663da906a3d98fe23d8830e1a9843e2c896aa153820a2178916827a1d251d8cf227889de287823a0138dfe03c88c65af404f01486a60c3801e1539476287823a18292ee10fa17e3a495da0968dca173899a14f8d4e1b78c5e013404b007a1e20d6804a4c7401f002811609580524bd962609b83862bd854e10f947a5ab8302884830e3b096ce7c0801e271908a5b0861a34c8ade0d8833e2538d620b688e2577867a1ea436308289da37f88e10c0c26e0d88385045c0520e3825680f854e51e83260c080521828ec25b38e1a7a183920b791f2045857e46b439310f825680f96ae0c083627c093d201485263b096ce38683262c9833e071820a1a7872e19b98f21399b5d0d8c2560149502008839e34e43030c082560c186325b343073b080510c0c0522a0838d09bc0522cd838d095ceb6014c256002805214c425700280520e1929a3af8c365984053002843e59482560cf854e51581ae5389f024eb8052598826e37f8e1a580830e2768ade271965909bc00a06b94e2153945610f9652095833e7c093ae18a929a0a2885e0628052598829e599826e4138af63999e862388ca6222888e1df8ade0648b12596429f8468e0e2f59ed9014c00a095833e06b94e27c093ae062843e18a854e5159652217828a4a68ae63a996660a79eda3718dca0c08a76413976a26680510c0c00a153945610f965206b94e23a996660a282560cf885e7c093ae062862a2b9829e7b68dce570860636c8a062bd8b260c1830e2b39602290814e19c869e14f83610a7c00a095833e10f965206b94e2153945637f8e2610289d9095c00a87896660958ea65984257002a1e2599854e51581ae5388256580830e3829ec61b08f62002a1e2599843e594854e51581ae538828a2c88af6253a1ae2d1965a36d89f60c080f1095caf63868e6625389a106bc1ae00841bb0a7875661481ba095438f3b28387002965e0e186610e2c67a3aa43870e196ca4b98c350e1c00a3ad965d093c16a093433f00296560cf8ec25ad433f002833e5ac96564b68eb632f96b90cfc00a5958ec600296560cf92da30d433f3ae96b9005c00a005432b6de8816) (ReplayFast.packedGroup 6 0x2f4806212593963108df1030c0125119c01023c01212f807e13c9ce2001859624c9c022f48436018819a232818101fc00616584be24c807e007819a10d9c5202680ba004808e0d2856a13f84f6098408f02e801e0379aee700806212f80128878f763e09e5e3ce825256f990672e8be635d848a0619ce101fc436714809a0049c022f48062001859612f893273481361fb808e4c8807e6bb80c219487920dfa21e37c8f763e184967979e823c3857e03a9cba08f801a18d85562da841d030c0127008bd20188fd63e183f5023c00601ac956000400716580ba05c80c20b1834a004800610d84be07984fe6bb9c0273884ee0178bd271497ca061400716580ba03082c60d0834e0d2806a1fb80121f0800e04a80d60998242079805e71e8006118844e72f8286714809a03882264da9ce21618f0276f9ce64098bf6463820a31e9cd1001c00616580ba05c808e10042c767181e66d740d701a859602e817210084fe0d084ee2c2800e1f082021278c6600183061e740c301a87ee16580ba05c80127359a2a1529baa12d834a7289b0e13f9d4613b9c6202681863e78fa23c390a24da88f2741846274f406b16580ba05c8012007806a12d80c268a9ca203584fe75184ee13d8c6e718851274740c3004859601a84b602e8172079891e5d0974610d81de67f99c613f9a3613b84f631b99ee6888c1a34090fe79683d603085c66869a12118824a227800501ac0ba05c831202f80690a1c01209982420b282850aec96e000426768184b667f42637389cce31b8511089daee72e826672f420304d84c61f980a9077c01210d84b62be99fd06acdd26048b120648435068c52607580060688002689843e014896a00882fe007a17615a99a60fb863215c87820628499068c1da14981d6001846e0bf8002014896a1538022007849285d80de1289a921e083f1066c5b668141173ad979103bcb4a07740c7304a0b1016c08204d80aa0d58b0a4c881d62c0910e2c380c618d805a08081166f180ee179899e066865a15d87260bb81a20fc419b080910e169846206640ef674910e6f18066004820216485860bb81a26e69b8256f873e3ce83f20e78f0a1e080ed045c05a080910e1339ba66718066045859216181a26e19b7e56f82225938f2e00794d22039b321139bad045c4ce080910e179811615d82ee06a42036ad84ce6ab419b0459bc66749bd26e08d661f141171339ba66df92660e886f9016d10e6d99b5e6aa9b7201685761649b5645685e5016db726709aaa6d7910e0bb82e66d688460ca85866d585f6088964e3cb801e534805a1138579031c0aa0d5808204d8b0a4c881d62c0910e2bd8b0e2a68c9662b80c66d99b5e6aa81160b982ce593867a0cd41176dc9b662f399c211884460169b6e2139b2d031d8ae44380c6118964e48f801e04587ce1338199031c1a203180120b3873e6e640c7133800102ac0821f08aa22af8ab22b28b3203180aa2aa89ba02fa1b902ac3460c88326031846202087c22cc842a0248c9602a82e66cb9b666aa99c26dd90e20198f923cc95be0949b56161832906fdc5273890e23e48f3256f825272e858664140ab03180aa319801d068df0e133822502ac3220c980c6118808262b8ab21f08b3210a8ac60c78c9606f831a2b28abe2a881a239c82027c3826202a89ba148835e17782ba1399fae25d8799098c0ba86e85260ec824e121843e0da8391080c7c20208aa22af8ab22b18aca0c6831e0c98b320c88c9606f98ae03184620688e72133820211887c20208b3210a831e0c8816602a86aa148835e5dc85de0ae84e67eb81ab6e19aae67192660b28845068c1aa133820206882276e19aae0b299c5080c46e86e41ab1fb80127c381a202ea1ba149838e7f68625068c42a02a89ba0d789763a48e661e640c70c880820c984a62de98ae2ac87c22cc842a31a8ac60c78c9606f80920c68aca2af8aa2068847a16385927eb80c605980aa2dc86aa14887de177801e39c81aa01684ce1959a5623699f506ac1aa2369a3674d880e75341ab67b9c5e2039c65031c47a164858e17e81a21298c6a2e68b8a0248c961f080ba86e887e08080c606a89fa3759eb239c82261899e260b58526120864233f8d8a2369d5d089c772214420302e856a1aa86261dc83c106ac4f639b812631686266e841a31859981045cf9a04584f641d41170f6815e02a831e08081aa0548f9a0688a220ae822608b83567d48a9e098811613f8d55045c51634a8115098c50a13b8ea204541a33e681a213b9075068c1660f681a2098815e02a831e07e81523e681d60b182f60d58b0e2bd85760bb872641d864613f9f0e19882e50b1c3da06882c5198c4ce6ed9b321cd99c5191c396121839e0fc839232b979d001c84a001801d0e8ccae0e846035f897f21339809139c58685641ab054815e06a83e20f691de3e644b325c801d110cc522ba42cf0e586820db40bb02e82cd0e2c27e11093990b3c38a19182cd0e2c0ba00086020b384e6))) (q (q (ReplayFast.packedGroup 6 0x3d990a67b58fe2028811202f86b2029821a30f80ce1038ed5028c0e2023836202680f602a8b163d89dae02880c20f38002390868201181d60f1826a45d82f20a6882e00798d687583e9028c08e03883ce00083ae0d8408f09ba00e038810e0008ec257d87fe0a4858a1cb8dba2c58f663f885ce192853e09b825a4ce809627a804634a9cc26d698e271d811e13d9a8602380ba0f1818a09a82725c08a5a36980e9023d33a09b80d60e9970252788d6294851d011c26e80f8002011810e19e808e028826e34a871a7a49f9e09f8f3e3718e2233e871203b404704183ce13e80a202e85fa09b861618b84da02f828e01183ca030892e2b595f283290ae00790523198c2682392420f7404704180a218584fa023804609b8d822de840631782960c28476335863a040410702380023af83621a084e2028826e0f28d2a360827e2de8b7e03b40ab02a8255023c0a202e804609b8e720008d2a18b83c6023872e27a87fe6dd99c2043867a0c383ca45d80c26c78c923dd909e0418b65043cec21e2408f09ba00e18b80be046810e0008e3a39280a202e85fa09b86820f280c23af84e20b780f60a2830e2c589da3d9840a7b58c26023411b02880ba09ba00e18b80be34a85fa0f38256136814a8608a522c58f6677c9ed642a95fe0b4801e43180c1043cebe0d84107245841503acc2664940e709a956e6318a9e2b29e3102fc3963af8391028c26e803800203880e602883ce1dd8361028cf9a039826e00080a203880d63af84da05283de425825617c86ba05980c224480ea02f801103acebe1fd853a18b8105039c0e20008ec21e88f99038e03e09b40d7349a0f67e589523558be217a40c31768eca3b096ed011c04609b8d2a80f81fa08489023569a46116a169011c5fa09b846a1178452185862e03083c680fa08e6918d2a01140c3030807609ba08e13780d634a96d685a8d5a046894685d40d7030826e0009282035872e27a871a6d840d702e80ce17680d624b8ebe2b583963d384d9035c07609b84e20aa40c309b801280f80bf69191dd02acebe0b740a3252833e3e6409b803826d025c67a1a19645023d5fe007408b2e68cca323407f0f386820d8406f2e68c8a323406b3a9818d019c832835403312f8b9a2e88b8a26684be3208c862e28b7a12a8a9226a401b12f868e004c4be04d844a004807a01a888604a803209a801a0c9855a01b834e17582320198c7a27e8a225ec82fa1d9857e1c1406f006803209a801201e806a622956e01b9f56175403300687c212f806a01e807e00c808a1c0832e0d38389022c07a09b40330c6813605b8031004c07a01a84be04d87c201d801a0c9801201f8033338870200c8d160ac866608d407f0f18699004c01a12f81361f0801101ec69a12f8136112812a12f88861f9849e01a807a01f805210f8a620af808638a983236b8be635384f211d407f01a85d501ec06a12f843e2e4406f019830901ac69a057816622184be04d87c204a820e0d287e60d383b60d081fe085806a31c856208d8a22112806501ac4be12788861f0812a00ea15e10a835e0199d8e3868da236588261228875019c5ee09b405b059897278b801e25482120549076180805a05380aa04a859a0d4858e0a08e321798196131872a3868e420ea83ba05883dd017ccde02f896605d9f5d004c10e0284007001805e23480120ae8065004c0060178012234405f165805e019c0ba05c8002018c12e10f805200882fe074405f02e800635281a2066801e004c96a00040071658006018812a004805e113807e01e819a007806e019806a2be406f01f806204a8012017844e01e819a0078006165806a100406701f9c7a1fa8122681809616580ba15a83d201e806204a8012017844e0d28242022807e681809671e807a7348066018812a004805e113819a73680e603a806e4e5822215d9cb9022da0673480661db9cda3bf8f023b3902605e860d01ec07e6818062001859602e807a229893215a87ea78b910e38d834a02587ee20a9e0a161822501fc06204a8012017844e001859602e81a201e88a624c87ea07681dd004c06216580ba00487c227b8a96261898e63c88ea003829e14981a200786022fb834a0378a720fc8c5207a8142022405f01f907601f80620208006165834a0d383420b8808e017809a2298e3611e409b7369c520048566099405f00482660239c520268242017806200187c22aa84622fb828608285c206f408f0048266090805e018800616580ba1f084b60769c4e1fa807a1009c9e068887e1188bee0a1820a170858272b89a606185863e488f6723407f0188082001859602e813624c8afa21f8b0a08083260b8807e2fb8c52364407f06882d5018c59602e801210d84be01884ca0769a7a13f86ce1f4406316588860ab84be01f81826bb808e10d9c0201880ba0308f823ce85d60389cba56f80de03540e330b80ba1c28c9e09280e1060c0ba0d280e313b8569035dc020189aee0308f823ce84560049c02) (ReplayFast.packedGroup 6 0x38681c61af8d4a3508a06280a0e9002ccc23349a4600240430108045013cbee11040477d08001010c3b6000403310f800100acaf2000401b1a38031005c18a7e291fe0c5906e1cc8f2a07c401300880ba014843e311801e6c580127e68a56806804e00a805a3ad8016547931a0109515005c05a3ad802a6c58012013843e3119f9a295a01a00780ba2bd854e014801a0118016526401b02ea01a00796fe5238782037997a672963e272801a05f405b00a801210f8c467e68a56806801e0088af61538052016805e01984ea422861a34c8c5210b91f5019c0ba20680460fc405f00780ba0a885720108421016c02a0049f9a2959b16311801e00880ba2bd854e0148cf23508e5e4618d860d5823a0ba805a0a88926108405b037828a1bb8982126402b6c580120138c46008854e014843e00a404f4c78d421b84013193801100acd0a02c40130048c4610f95660078022153805200a924e01380463b09481013cec2522404702e8782010cade0de9b6500ac01e02e839e12083f21218376303401302e8022311801e0048eb600a804201480de0119516172951d011c01202e8022311801e00a804201480de013a00e011404f182801e0a38ec2544931614b40473b094cd010c43e1b1402b004843e01480ba311801e00a881a3b096d900ac01210f805202e8022311801e0379566153802a2ad8782272a14e69a80ba0628eb6311801e037805265e8ec25c2a03e58e402b0149252005cc46206801d004c43e01480ba0088c460078a4e037956615380b21208012005881a1264017311854e008805210f80b20079b1624287826e98d8a43a401300784220a885721548041003d9d68059b79000c0120009e66386801616c8b0e7b4891a4c2832605f8d862fc8ca633098561a8862a00a80ba5fa801e313812a3308b3a011894620989ee003959614384ad011cc4e1f6a232210807627b839900acb0e05f930a7b48e1a06485fe268401b1509f31005c0127cd800300480163188016004868a011800230d927e3b28359000c0123838b0e3988d868468ca64fb9fda000867a30d83da0f884e212e83e613a89121a59f6a12c4017004805a2c3908a00584e21868d32006802a1f8a20900ac012011805a151843a18a801a01785b200584e206782de0c3852a2c3908a1868d3206c8e0a10291a63d88152129a1ee002401b006805a00580120118b0e42284e21868d322e3829646a842e146401b016801600a80120118b0e42284e21868d322e3812e129801a0048b0e422861a34c82fe074813e305886216a850500ac01201685462c3908a00584e21868d3206c8e0a2c7843a18a897e2208d1e1f885b22b7802a0b7830e019812e004804601685462c3908a00584e2186843a18a897e06c8b1e3828d3234787e222085b22b7802a0b7830e019840200480460168b0e005908a138861a129804d019c012766890616e885a7c28a85013c016016802a0b7852a00480460008b0e42284e21868d3218782da072402b00480460168b0e4228016138861a34c87e2347888202e81ba40e83be129932201d80820739d9a00a801d005c012016843a18a908a2c380163ac861a34c8066184888216c804e0048b0e422861a34c819e43683fe0698c55019c0120168b0e42280161868d322e3843a18a806616c975e0078bf68908c8d019c0120168b0e42280161868d322e3801b337801a7d7404f3478a2e2b480ba24b82d242b90522a1922e007804e1e08ca6274405b011800219e8115011c012366908a2c38e6638487c2006c30232340170ce8eb21384013011826e00486fe02988e5004c09609b8d2a00480160168c86322838200c8d4a006405b33e825a34a8aea2ee87e263190062b085020e08d4a275401709b80120258cfa0968d2a03c8442388924621c8cb1004c08e09ba03e34a8002004801603c890201b8e223a489fa288807e01985f26298c66016862501fd176004406f00580f2025826e0968441005c01209b801a3708d4a023826e80fa00e01f80460008cca331806611980c217c80e63af80167ff83dd006c096023826e34a824680f80462cb8002006808a01b8cc601985f202084d22cc809e18f40671ec8001006c26e34a8d5a22b8159004c26e0258cfa80fa00e0968d2a09180462cb822a36b80a62c0859e0bc813208b98820049e566918aea3638d4a30a806629781fe16a401309b825a00480f2240801a0f28f9a051409709ba03e803825a011809608a8bf22f980f1025cbee2fe80f1023c26e34a824680f80462cb831a425871a7a49f9e09f8e9e3cf8dc63728a9e2b08e2206d81c2360833202584c625785be61185e101fc04609b8002023807e1cb871a04e407f00080e201f808e09b84e234a90967a49f9e09f8d823718e22025c3ca03b407f025807d023c0e20238362026826e0f380021a08046028816a096917608a80a622f8b0261180da82340a7096828245b821e82340a3038808e0d880aa02680f61ae83ce0008e421a08b16)) (q (ReplayFast.packedGroup 5 0x7854e012856a01b80b60249a660009b166e99b326c88bde01c8e7e0319bb63519bad005c002005802a1f08075005c00a0009b1606b80163508d4634a917639e805e03e80ba4498035005c00a45d800a05a80022bd8156007854e012801635384de00e96d601b403b83ea15e00e4017005800a006816a0008af60558b4e27f89fa27d9b1611a8c5e3148d4a11587c212f8aea01a825a00e80ca13d889200081ae02e8036391867e0349cea758871671c40370008af62d38a2a6c5890a193801e06b807e1d180c1005c032002801a00080522bd8156174816a2d3864e6c5801e153804a16880163178c523528aea12f806a0968036802803b2cc810a015403727b854e06b80522c9804a009806e11681e200e852238c809635f8431005c47e11c80b601b400b0008af6007854e012800e0028005003c032013400b00c80022bd801e1939b162428b4e28a800a016807e27b854e0128e421a0809a0d5827a019803604b806e0038016166807901fc0320008052012807e0ea83ba0f78dee818405b00c80022bd8b4e27b80522c9804a1499b5e19e872e1d080a26d89b5a16380ae477404b0168001004cd2a0048dc602a40130128011030c63618840bf18d860502ec63604940b318d85ad02bd22200440ab3f98011029c63614c40a387a8011027e03e004409b0c98011025c636072402702b806e0098061023d30a004408b02183ca008408322980861ee80222ff987d01fc0520f7854e06b839647f825501dcaf200a8206010406b44d8011017ce8e004404f01d806e00d8065005c00a04a809d004c01201380022bd805e0058ec200b805a00780521579639013c04e00480163b0802e56e405f00081ae017801600b94d9017cec2004404f8038015004c01601380020ad82760168012014825e2068425013c38636e80120a3801600b814a01a800206b843e01482760dc8426206804e017912a0fe406b0978001005c00201a80160528b0e00481ae014801e09d84262068059005c0120008af606b843e0148eb6537853658f801e005805b017805a6c5401f007865d01acec201a4013004836e3ad945200b8ec2513406f0758411019c1d64c8406307581d1017c97602e405b0ed80b9013c78203f40472b78379010c02a397402f0028ea900ac00a36640231fb87b5007c96a00740131538001002c02a00287c23998e5e3858e1a384830a300804e323400b000812a3308cd23378042014802e01886a200480220d0800a) (ReplayFast.packedGroup 4 0x8af6007891e153802a00b808e02c8e5a3c79d865218eb60e7400f00c80060008af6007854e06b800e00584c25428eb600b950d005ca32012891e1e085ca7d980de3618042502400f002834a0008af600780122c4800606b800e3ad951e00b9519004c03202180221ee8bfe40c400f002834a0008af600781ae0a8803644a400700c800a0d280022bd801e06b805201280160378a4e3b0800610884c21728ae60a8a19228f400700c8ec20008af6007804a00580de06b805200186321359d86247877a1f28f1e2a2856d001cec20008af6007804a00580de002834a153805224a801a004800e0018cae3909f6a12681aa44a903236a8f35004c04a0008af60078016037801a3b0803a01484ea004a00e106914e02f403b0008ec20148ea61234027037802500dc0822c44027247877a1f280262a297fd009c0de419906e7b58f2a0a9874a07d4017002834a0008af6007854e06b80520128ec2005401b7e29f82442401700c839e09384862b99f8a4189052868877e1e08b120fc400b005800a05a80022bd801e193808a0008af60559b16007854e06b80520129176006803600980628578e8600f8c5e3148d4a2ba84be017825a13d80ba6e840370008af6))))) (q (ReplayFast.packedGroup 3 0x206b8052001800e004800a10895123ad802e545401300c800e001800201496da135802e3ad96dd002c00e0008af600780061538052012800a52283de0378eb65c2997a027400b0008af6007800e002834a0048b12153805200a802e010808e36180a6005848612686d25d9401700a808e00b800e0008af6007854e014804a3ad93ba523400f002834a0008af600780122c48006153804a247800e06280160069f8a037906e3dc8f2a07b804652583f200a8366023401700c800e00180022bd801e01280160b080260ea401700c804a003818a) (ReplayFast.packedGroup 0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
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
  have Z712:=zu 13 1 [15,5,45] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z815:=zu 15 1 [13,11,31] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z817:=zu 15 1 [13,7,31] (by decide)
  have Z818:=zu 15 1 [13,7,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z956:=zu 18 0 [26,2,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1084:=zu 20 1 [22,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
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
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1469:=zu 28 0 [29,30,12] (by decide)
  have Z1470:=zu 28 0 [29,30,60] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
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
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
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
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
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
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1997:=zu 38 0 [39,36,34] (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2382:=m.sepC 46 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2449:=zu 47 0 [45,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  intro h16 h60 h64 h70 h78 h84 h87 h90 h94 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u88 := (R u120 (R u87 (R u84 (zu 23 1 [22,19,55] (by decide)) 84) 87) 120)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29364 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 29 3 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u90 (R u84 Z923 84) 90),(zp true [7,61,62] [] 0 0 (by decide)),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1849,(R (zp false [15,33] [46] 0 1 (by decide)) u16 16),Z1849,Z1849⟩,⟨bk113.1.2.2.2.2.2,(R (R (zp false [17,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z176,(m.conC 3 (by decide)),Z176,Z176⟩,⟨(R u87 Z1191 87),(zp true [14,35,62] [] 0 0 (by decide)),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2047,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),Z2047,Z2047⟩,⟨(R (R Z2810 u23 23) u56 56),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R u70 Z383 70),(zp true [21,26] [32] 0 1 (by decide)),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u60 Z1420 60),(zp true [28,31,35] [] 0 0 (by decide)),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,bk45.2.2.2.2.1.1⟩,⟨⟨Z617,(zp true [37,41] [32] 0 1 (by decide)),Z617,Z617⟩,⟨(R u87 Z1612 87),(zp true [38,47,61] [] 0 0 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 35 2 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u87 Z981 87),(zp true [11,28,37] [] 0 0 (by decide)),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1884,(zp false [17,33] [46] 0 1 (by decide)),Z1884,Z1884⟩,⟨(R u60 Z2636 60),(zp false [17,51,53] [] 0 0 (by decide)),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 62 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1266,(zp true [21,28,31] [] 0 0 (by decide)),Z1266,Z1266⟩,⟨Z2080,(zp false [27,53] [46] 0 1 (by decide)),Z2080,Z2080⟩,⟨(R u120 Z2869 120),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z474,(zp true [21,47] [32] 0 1 (by decide)),Z474,Z474⟩,⟨Z1469,(zp true [28,41,61] [] 0 0 (by decide)),Z1469,Z1469⟩,⟨(R u60 bk43.2.1.2.2.2.2 60),(zp false [3,33,39] [] 0 0 (by decide)),(R u60 bk43.2.1.2.2.2.2 60),(R u60 bk43.2.1.2.2.2.2 60)⟩,(R u64 (zu 61 0 [63,57,29] (by decide)) 64)⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(zp true [47,62] [32] 0 1 (by decide)),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨(R u64 Z1638 64),(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2479,(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),Z2479,Z2479⟩,(zb 9 5 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 41 5 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨(R Z1063 u23 23),(zp true [11,37,61] [] 0 0 (by decide)),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1964,(zp false [18,54] [46] 0 1 (by decide)),Z1964,Z1964⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [20,23,39] [] 0 0 (by decide)) u88 88),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z304,(zp true [7,41] [16] 1 0 (by decide)),Z304,Z304⟩,⟨(R u90 Z1341 90),(zp true [21,37,61] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [30,51] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zp true [28,47] [32] 0 1 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1528,(zp true [31,38,47] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨bk45.1.2.2.1.1,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨Z775,(zp true [7,21,61] [] 0 0 (by decide)),Z775,Z775⟩,⟨Z1742,(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),Z1742,Z1742⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 48 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1104,(zp true [14,26,28] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1996,(zp false [20,53] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨(R u120 Z2762 120),(R (zp false [23,27,30] [] 0 0 (by decide)) u88 88),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u87 Z343 87),(zp true [11,62] [16] 1 0 (by decide)),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1365,(zp true [26,31,35] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨Z2203,(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z2203,Z2203⟩,bk43.2.2.1.2.2.1⟩,⟨⟨Z565,(zp true [31,47] [32] 0 1 (by decide)),Z565,Z565⟩,⟨Z1588,(zp true [35,41,62] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk109.1.2.1.2.1,(R (zp false [9,18,23] [] 0 0 (by decide)) u88 88),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(R u64 (R u60 (zu 63 0 [61,59,31] (by decide)) 60) 64)⟩,⟨⟨Z822,(zp true [7,31,61] [] 0 0 (by decide)),Z822,Z822⟩,⟨Z1782,(zp false [9,39] [46] 0 1 (by decide)),Z1782,Z1782⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 23 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 31 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z956,(zp true [11,21,37] [] 0 0 (by decide)),Z956,Z956⟩,⟨Z1856,(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),Z1856,Z1856⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R u84 Z186 84),(zb 57 3 (by decide)),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u87 Z1195 87) u88 88),(zp true [14,38,61] [] 0 0 (by decide)),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2051,(R (zp false [23,51] [40] 1 0 (by decide)) u88 88),Z2051,Z2051⟩,⟨(R u120 Z2816 120),(zp false [27,33,39] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u70 Z392 70),(zp true [21,31] [32] 0 0 (by decide)),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u90 Z1440 90),(zp true [28,31,47] [] 0 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,bk109.2.2.2.1.2.1⟩,⟨⟨bk45.1.1.2.1.2.2,(zp true [37,62] [16] 1 0 (by decide)),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨(R u87 Z1616 87),(zp true [41,47,62] [] 0 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2382,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z2382,Z2382⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 37 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u84 Z1023 84),(zp true [11,28,62] [] 0 0 (by decide)),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1888,(zp false [17,53] [46] 0 1 (by decide)),Z1888,Z1888⟩,⟨(R u120 (R u84 Z2661 84) 120),(R (R (zp false [18,23,29] [] 0 0 (by decide)) u88 88) u94 94),(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(zb 62 5 (by decide)),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R Z1278 u26 26),(zp true [21,28,62] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u120 Z2085 120),(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [26,31] [32] 0 1 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1475,(zp true [31,35,37] [] 0 0 (by decide)),Z1475,Z1475⟩,⟨(R u60 bk43.2.2.1.1.1 60),(zp false [3,39,57] [] 0 0 (by decide)),(R u60 bk43.2.2.1.1.1 60),(R u60 bk43.2.2.1.1.1 60)⟩,(zu 61 1 [60,57,53] (by decide))⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(zp true [7,11,47] [] 0 0 (by decide)),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1657,(zp false [3,39] [40] 1 0 (by decide)),Z1657,Z1657⟩,⟨(R Z2485 u128 128),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(zb 11 3 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 42 5 (by decide)),Z88,Z88⟩,⟨(R u87 Z1070 87),(zp true [11,41,47] [] 0 0 (by decide)),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R Z1968 u6 6),(zp false [20,27] [40] 1 0 (by decide)),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R Z324 u23 23),(zp true [7,61] [16] 1 0 (by decide)),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u90 Z1348 90),(zp true [21,38,62] [] 0 0 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [33,57] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [28,62] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R (R Z1542 u14 14) u26 26),(zp true [31,41,61] [] 0 0 (by decide)),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩,⟨⟨(R u78 Z806 78),(zp true [7,26,47] [] 0 0 (by decide)),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1755,(zp false [6,33] [46] 0 1 (by decide)),Z1755,Z1755⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [15,27,39] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨Z146,(zb 51 1 (by decide)),Z146,Z146⟩,⟨Z1113,(zp true [14,26,62] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z2012,(zp false [20,57] [40] 1 0 (by decide)),Z2012,Z2012⟩,⟨(R u120 Z2771 120),(R (R (zp false [23,29,33] [] 0 0 (by decide)) u88 88) u94 94),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z348,(zp true [14,26] [32] 0 0 (by decide)),Z348,Z348⟩,⟨Z1385,(zp true [26,31,61] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk43.1.2.2.2.2.2,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R Z587 u16 16),(zp true [31,62] [32] 0 1 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1596 u23 23),(zp true [37,38,41] [] 0 0 (by decide)),(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨bk45.2.2.1.1.2.1,(zp false [9,20,27] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(m.conC 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [7,35,62] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨bk43.1.2.1.1.1,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),bk43.1.2.1.1.1,bk43.1.2.1.1.1⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 24 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 33 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R Z960 u20 20),(zp true [11,21,61] [] 0 0 (by decide)),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1863,(zp false [17,20] [46] 0 1 (by decide)),Z1863,Z1863⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 59 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R (R u87 Z1199 87) u88 88),(zp true [14,47,61] [] 0 0 (by decide)),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2058,(R (zp false [23,57] [40] 1 0 (by decide)) u88 88),Z2058,Z2058⟩,⟨(R u120 (R u87 Z2820 87) 120),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [21,37] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u84 Z1447 84),(zp true [28,35,61] [] 0 0 (by decide)),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [38,61] [32] 0 1 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1625,(zp false [3,6] [46] 0 1 (by decide)),Z1625,Z1625⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 7 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 38 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u84 Z1030 84),(zp true [11,31,41] [] 0 0 (by decide)),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨bk45.1.2.1.1.2.1,(R (zp false [18,23] [40] 1 0 (by decide)) u88 88),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨(R u84 Z2670 84),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(zp true [7,21] [32] 0 1 (by decide)),(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u90 Z1286 90),(zp true [21,31,41] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2090,(R (zp false [29,53] [40] 0 0 (by decide)) u94 94),Z2090,Z2090⟩,⟨Z2893,(zp false [30,53,54] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R u78 Z492 78),(zp true [26,61] [32] 0 1 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1507,(zp true [31,35,61] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [6,15,27] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(R (R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94) u128 128)⟩,⟨⟨(R Z747 u16 16),(zp true [7,14,28] [] 0 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1675 u88 88) u94 94) u128 128),(zp false [3,53] [40] 1 0 (by decide)),(R (R (R Z1675 u88 88) u94 94) u128 128),(R (R (R Z1675 u88 88) u94 94) u128 128)⟩,⟨bk49.1.1.1.2.2.1,(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u88 88),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zb 14 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 44 5 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u87 Z1084 87),(zp true [11,47,62] [] 0 0 (by decide)),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R u70 Z1979 70),(zp false [20,30] [40] 1 0 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2731,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u87 Z332 87),(zp true [11,21] [32] 0 1 (by decide)),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R u90 Z1355 90) u94 94),(zp true [21,47,61] [] 0 0 (by decide)),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2176,(zp false [53,57] [46] 0 1 (by decide)),Z2176,Z2176⟩,(R u90 (zu 57 1 [61,49,25] (by decide)) 90)⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [31,35] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1573,(zp true [31,61,62] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk109.1.2.2.1.2,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨Z813,(zp true [7,28,47] [] 0 0 (by decide)),Z813,Z813⟩,⟨Z1770,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),Z1770,Z1770⟩,⟨bk113.1.1.2.2.2.1,(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨(R Z162 u20 20),(zb 53 1 (by decide)),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u70 Z1140 70),(zp true [14,31,35] [] 0 0 (by decide)),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2020,(R (zp false [23,27] [40] 0 0 (by decide)) u88 88),Z2020,Z2020⟩,⟨(R u120 Z2775 120),(R (R (zp false [23,29,54] [] 0 0 (by decide)) u88 88) u94 94),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z363,(zp true [14,35] [16] 1 0 (by decide)),Z363,Z363⟩,⟨Z1397,(zp true [26,37,61] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(R u64 (R u60 (zu 59 0 [58,63,51] (by decide)) 60) 64)⟩,⟨⟨(R Z591 u16 16),(zp true [35,41] [32] 0 1 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1602,(zp true [37,41,47] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk45.2.1.2.2.2.1,(zp false [9,20,53] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zb 0 3 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [7,38,47] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp false [15,23] [40] 1 0 (by decide)) u16 16) u88 88),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.2.1.1,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 26 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 33 4 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u84 Z970 84),(zp true [11,26,61] [] 0 0 (by decide)),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1876,(zp false [17,27] [46] 0 1 (by decide)),Z1876,Z1876⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 59 5 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨(R (R (R Z1224 u20 20) u23 23) u56 56),(zp true [21,26,41] [] 0 0 (by decide)),(R (R (R Z1224 u20 20) u23 23) u56 56),(R (R (R Z1224 u20 20) u23 23) u56 56)⟩,⟨Z2067,(zp false [24,54] [46] 0 1 (by decide)),Z2067,Z2067⟩,⟨(R u87 Z2828 87),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [21,41] [32] 0 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u84 Z1456 84),(zp true [28,37,62] [] 0 0 (by decide)),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zl 60 1 [61,62,56,52,28] (by decide))⟩,⟨⟨bk109.1.1.1.1.1,(zp true [41,61] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1630,(zp false [3,20] [40] 1 0 (by decide)),Z1630,Z1630⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 9 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 41 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R (R u84 Z1037 84) u88 88),(zp true [11,35,41] [] 0 0 (by decide)),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk49.2.1.2.2.2.2,(zp false [18,30,53] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(zp true [7,35] [32] 0 1 (by decide)),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1306,(zp true [21,35,41] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨(R u120 Z2094 120),(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),(R u120 Z2094 120),(R u120 Z2094 120)⟩,bk113.2.2.2.2.1.1⟩,⟨⟨(R u90 Z499 90),(zp true [28,35] [16] 1 0 (by decide)),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1517 u94 94),(zp true [31,37,47] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk45.1.2.2.2.2.2,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,(m.sepC 62 (by decide))⟩,⟨⟨Z758,(zp true [7,14,62] [] 0 0 (by decide)),Z758,Z758⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u49 Z2505 49),(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 14 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 47 2 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1097,(zp true [14,21,41] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨(R u70 Z1987 70),(zp false [20,39] [40] 1 0 (by decide)),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R Z2755 u56 56),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u87 Z336 87),(zp true [11,38] [32] 0 1 (by decide)),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R u90 Z1359 90) u94 94),(zp true [26,28,38] [] 0 0 (by decide)),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2195,(R (zp false [3,9,23] [] 0 0 (by decide)) u88 88),Z2195,Z2195⟩,(m.sepC 58 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [31,38] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1579,(zp true [35,38,47] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk109.2.1.1.1.2,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(R u64 (R u60 (zu 63 0 [62,59,47] (by decide)) 60) 64)⟩,⟨⟨(R u78 Z817 78),(zp true [7,31,37] [] 0 0 (by decide)),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1778,(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),Z1778,Z1778⟩,⟨(R u113 Z2521 113),(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨(R Z167 u20 20),(zb 53 5 (by decide)),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u87 Z1187 87),(zp true [14,31,47] [] 0 0 (by decide)),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2038,(R (R (zp false [23,29] [40] 1 0 (by decide)) u88 88) u94 94),Z2038,Z2038⟩,⟨Z2787,(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R Z378 u16 16),(zp true [14,47] [32] 0 1 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1410,(zp true [26,41,61] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(R u60 (zu 59 0 [57,51,27] (by decide)) 60)⟩,⟨⟨Z613,(zp true [35,61] [32] 0 1 (by decide)),Z613,Z613⟩,⟨(R u87 Z1607 87),(zp true [37,47,62] [] 0 0 (by decide)),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨bk109.2.2.1.1.2,(R (zp false [9,23,51] [] 0 0 (by decide)) u88 88),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,(zb 0 5 (by decide))⟩,⟨⟨(R Z906 u20 20),(zp true [7,41,61] [] 0 0 (by decide)),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1838,(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u94 94),Z1838,Z1838⟩,⟨bk113.1.2.2.2.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 27 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 30 1 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u90 (R u84 Z924 84) 90),(zp true [11,14,31] [] 0 0 (by decide)),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1850,(R (zp false [15,39] [46] 0 1 (by decide)) u16 16),Z1850,Z1850⟩,⟨bk113.1.2.1.2.1,(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R u84 Z177 84),(zb 54 5 (by decide)),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u87 Z1192 87),(zp true [14,37,41] [] 0 0 (by decide)),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2048,(R (zp false [23,33] [46] 0 1 (by decide)) u88 88),Z2048,Z2048⟩,⟨(R (R Z2811 u23 23) u56 56),(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨Z384,(zp true [21,28] [32] 0 1 (by decide)),Z384,Z384⟩,⟨(R u60 Z1423 60),(zp true [28,31,37] [] 0 0 (by decide)),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp false [3,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,bk45.2.2.2.1.1⟩,⟨⟨Z618,(zp true [37,47] [32] 0 1 (by decide)),Z618,Z618⟩,⟨(R u87 Z1613 87),(zp true [38,47,62] [] 0 0 (by decide)),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨bk109.2.1.2.1.2,(zp false [9,27,39] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 35 3 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u84 Z1017 84),(zp true [11,28,41] [] 0 0 (by decide)),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1885,(zp false [17,39] [46] 0 1 (by decide)),Z1885,Z1885⟩,⟨(R u60 Z2642 60),(zp false [17,53,54] [] 0 0 (by decide)),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨bk65.2.2.2.1.1,(m.conC 6 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1267,(zp true [21,28,41] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨(R u120 Z2081 120),(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 Z2872 120),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zp true [21,62] [16] 1 0 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1470,(zp true [28,47,61] [] 0 0 (by decide)),Z1470,Z1470⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,39,51] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(R u64 (zu 61 0 [63,53,29] (by decide)) 64)⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(zp true [61,62] [16] 1 0 (by decide)),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u64 Z1640 64),(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R Z2482 u128 128),(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(zb 11 0 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 42 0 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨(R Z1064 u23 23),(zp true [11,37,62] [] 0 0 (by decide)),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R Z1965 u6 6),(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z305,(zp true [7,41] [32] 0 1 (by decide)),Z305,Z305⟩,⟨(R u90 Z1342 90),(zp true [21,37,62] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [30,53] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(m.sepC 57 (by decide))⟩,⟨⟨Z512,(zp true [28,61] [16] 1 0 (by decide)),Z512,Z512⟩,⟨Z1534,(zp true [31,38,61] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [6,23,27] [] 0 0 (by decide)) u88 88),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zu 62 1 [60,58,30] (by decide))⟩,⟨⟨Z776,(zp true [7,21,62] [] 0 0 (by decide)),Z776,Z776⟩,⟨Z1748,(zp false [6,27] [46] 0 1 (by decide)),Z1748,Z1748⟩,⟨bk113.1.1.1.1.2.1,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 48 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1106,(zp true [14,26,31] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1997,(zp false [20,53] [46] 0 1 (by decide)),Z1997,Z1997⟩,⟨(R u120 Z2763 120),(R (zp false [23,27,53] [] 0 0 (by decide)) u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z344,(zp true [11,62] [32] 0 1 (by decide)),Z344,Z344⟩,⟨Z1371,(zp true [26,31,37] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨Z2204,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z2204,Z2204⟩,bk107.2.2.2.1.1⟩,⟨⟨Z567,(zp true [31,61] [16] 1 0 (by decide)),Z567,Z567⟩,⟨Z1591,(zp true [35,47,61] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk109.1.2.1.1.2,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(R u64 (zu 63 0 [61,47,31] (by decide)) 64)⟩,⟨⟨Z828,(zp true [7,31,62] [] 0 0 (by decide)),Z828,Z828⟩,⟨Z1784,(zp false [9,51] [46] 0 1 (by decide)),Z1784,Z1784⟩,⟨bk49.1.2.1.2.1,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 23 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 31 2 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R (R Z957 u20 20) u23 23),(zp true [11,21,38] [] 0 0 (by decide)),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1858,(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),Z1858,Z1858⟩,⟨bk49.2.1.1.1.2.2,(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨(R u84 Z187 84),(zb 57 4 (by decide)),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R u87 Z1196 87) u88 88),(zp true [14,38,62] [] 0 0 (by decide)),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2053,(R (zp false [23,53] [40] 1 0 (by decide)) u88 88),Z2053,Z2053⟩,⟨(R u120 (R u87 Z2817 87) 120),(zp false [27,39,57] [] 0 0 (by decide)),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨(R u70 Z394 70),(zp true [21,31] [32] 0 1 (by decide)),(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R u90 (R u84 Z1441 84) 90),(zp true [28,31,61] [] 0 0 (by decide)),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,bk109.2.2.2.1.1⟩,⟨⟨bk45.1.1.2.1.2.1,(zp true [37,62] [32] 0 1 (by decide)),bk45.1.1.2.1.2.1,bk45.1.1.2.1.2.1⟩,⟨Z1617,(zp true [41,61,62] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [9,39,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 37 2 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1024 84),(zp true [11,31,35] [] 0 0 (by decide)),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1889,(zp false [17,54] [46] 0 1 (by decide)),Z1889,Z1889⟩,⟨(R u84 Z2664 84),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zp true [7,11] [16] 1 0 (by decide)),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R Z1279 u26 26),(zp true [21,31,35] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2086,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),Z2086,Z2086⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u78 Z486 78),(zp true [26,38] [32] 0 1 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1477,(zp true [31,35,38] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,53,54] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zu 61 1 [57,53,45] (by decide))⟩,⟨⟨(R (R u78 Z720 78) u94 94),(zp true [7,11,61] [] 0 0 (by decide)),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨(R (R Z1672 u88 88) u94 94),(zp false [3,39] [46] 0 0 (by decide)),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R Z2486 u128 128),(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u88 88),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(zb 11 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 44 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u87 Z1072 87),(zp true [11,41,61] [] 0 0 (by decide)),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z1969 u6 6),(zp false [20,27] [46] 0 1 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨bk113.2.2.1.2.2.1,(zp false [20,27,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R Z325 u23 23),(zp true [7,61] [32] 0 1 (by decide)),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u90 Z1349 90),(zp true [21,41,47] [] 0 0 (by decide)),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2155,(zp false [51,53] [46] 0 1 (by decide)),Z2155,Z2155⟩,(R u90 (zu 57 1 [56,61,25] (by decide)) 90)⟩,⟨⟨bk43.1.1.1.2.2.2,(zp true [31,35] [16] 0 0 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R (R Z1544 u14 14) u26 26),(zp true [31,41,62] [] 0 0 (by decide)),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128)⟩,⟨⟨(R u78 Z807 78),(zp true [7,26,61] [] 0 0 (by decide)),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1756,(zp false [6,39] [46] 0 1 (by decide)),Z1756,Z1756⟩,⟨bk113.1.1.2.1.1,(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨Z148,(zb 51 4 (by decide)),Z148,Z148⟩,⟨(R u70 Z1127 70),(zp true [14,28,31] [] 0 0 (by decide)),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2015,(zp false [20,57] [46] 0 1 (by decide)),Z2015,Z2015⟩,⟨(R u120 Z2772 120),(R (R (zp false [23,29,39] [] 0 0 (by decide)) u88 88) u94 94),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z353,(zp true [14,28] [32] 0 1 (by decide)),Z353,Z353⟩,⟨Z1387,(zp true [26,31,62] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124)⟩,⟨⟨(R Z588 u16 16),(zp true [35,37] [32] 0 1 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1599,(zp true [37,38,47] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk45.2.2.1.1.1,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 0 1 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [7,37,47] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 24 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 33 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u87 (R u84 Z967 84) 87),(zp true [11,21,62] [] 0 0 (by decide)),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨Z1870,(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),Z1870,Z1870⟩,⟨bk113.2.1.2.2.1,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(zb 59 2 (by decide)),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨Z1215,(zp true [14,47,62] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨Z2060,(R (zp false [23,57] [46] 0 1 (by decide)) u88 88),Z2060,Z2060⟩,⟨(R u120 Z2821 120),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [21,38] [16] 1 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u90 (R u84 Z1450 84) 90),(zp true [28,35,62] [] 0 0 (by decide)),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u107 Z2241 107),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,bk109.2.2.2.2.1⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [38,62] [16] 1 0 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1626,(zp false [3,9] [46] 0 1 (by decide)),Z1626,Z1626⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 7 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 38 2 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u84 Z1031 84),(zp true [11,31,47] [] 0 0 (by decide)),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨bk45.1.2.1.1.1,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨(R u120 (R u84 Z2673 84) 120),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),(zp true [7,28] [32] 0 1 (by decide)),(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨(R u90 Z1287 90),(zp true [21,31,47] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u120 Z2091 120),(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),(R u120 Z2091 120),(R u120 Z2091 120)⟩,bk49.2.2.2.1.1⟩,⟨⟨(R u78 Z496 78),(zp true [26,62] [32] 0 1 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1510,(zp true [31,35,62] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk107.2.1.2.2.1.2,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(R (R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94) u128 128)⟩,⟨⟨(R Z748 u16 16),(zp true [7,14,31] [] 0 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1676 u88 88) u128 128),(zp false [3,53] [46] 0 1 (by decide)),(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨bk49.1.1.2.1.2.1,(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u88 88),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(m.conC 4 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨Z1093,(zp true [11,61,62] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨(R u70 Z1982 70),(zp false [20,30] [46] 0 1 (by decide)),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2734,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z2734,Z2734⟩⟩,⟨⟨Z333,(zp true [11,28] [32] 0 1 (by decide)),Z333,Z333⟩,⟨(R (R u90 Z1356 90) u94 94),(zp true [21,47,62] [] 0 0 (by decide)),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2177,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z2177,Z2177⟩,(R u90 (zu 57 1 [61,41,25] (by decide)) 90)⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [31,37] [16] 1 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1575,(zp true [35,37,41] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk109.2.1.1.2.2.1,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk109.2.1.1.2.2.1,bk109.2.1.1.2.2.1⟩,(R u64 (R u60 (zu 63 0 [62,61,59] (by decide)) 60) 64)⟩,⟨⟨(R u78 Z814 78),(zp true [7,28,61] [] 0 0 (by decide)),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1772,(zp false [9,20] [40] 1 0 (by decide)),Z1772,Z1772⟩,⟨bk113.1.2.1.1.2.2,(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨(R Z164 u20 20),(zb 53 2 (by decide)),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1143 u88 88) u94 94),(zp true [14,31,37] [] 0 0 (by decide)),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2021,(R (zp false [23,27] [40] 1 0 (by decide)) u88 88),Z2021,Z2021⟩,⟨(R u120 Z2776 120),(R (R (zp false [23,29,57] [] 0 0 (by decide)) u88 88) u94 94),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z372,(zp true [14,35] [32] 0 1 (by decide)),Z372,Z372⟩,⟨Z1398,(zp true [26,37,62] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,17,39] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(R u64 (R u60 (zu 59 0 [58,63,27] (by decide)) 60) 64)⟩,⟨⟨Z602,(zp true [35,47] [16] 1 0 (by decide)),Z602,Z602⟩,⟨(R u87 Z1603 87),(zp true [37,41,61] [] 0 0 (by decide)),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(m.conC 3 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [7,38,61] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u88 88),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,20,27] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 26 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 33 5 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u84 Z971 84),(zp true [11,26,62] [] 0 0 (by decide)),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1879,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z1879,Z1879⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(m.conC 0 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨(R (R (R Z1226 u20 20) u23 23) u56 56),(zp true [21,26,47] [] 0 0 (by decide)),(R (R (R Z1226 u20 20) u23 23) u56 56),(R (R (R Z1226 u20 20) u23 23) u56 56)⟩,⟨Z2076,(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),Z2076,Z2076⟩,⟨(R u87 Z2831 87),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z455,(zp true [21,47] [16] 0 0 (by decide)),Z455,Z455⟩,⟨Z1466,(zp true [28,38,47] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨(R u60 bk43.2.1.2.2.1.1 60),(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),(R u60 bk43.2.1.2.2.1.1 60),(R u60 bk43.2.1.2.2.1.1 60)⟩,(m.sepC 61 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [41,62] [16] 1 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u64 Z1632 64),(zp false [3,20] [46] 0 1 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨Z2435,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),Z2435,Z2435⟩,(zb 9 2 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 41 1 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨(R (R u84 Z1038 84) u88 88),(zp true [11,35,61] [] 0 0 (by decide)),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨bk109.1.1.2.2.2.1,(zp false [18,33] [46] 0 1 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk49.2.2.1.2.1,(R (zp false [20,23,27] [] 0 0 (by decide)) u88 88),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u70 Z296 70),(zp true [7,37] [32] 0 1 (by decide)),(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R u90 Z1335 90),(zp true [21,35,47] [] 0 0 (by decide)),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u120 Z2095 120),(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),(R u120 Z2095 120),(R u120 Z2095 120)⟩,bk113.2.2.2.1.2.1⟩,⟨⟨(R u90 Z501 90),(zp true [28,35] [32] 0 1 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1518,(zp true [31,37,61] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk45.1.2.2.2.2.1,(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(R u64 (zu 62 0 [63,60,54] (by decide)) 64)⟩,⟨⟨Z772,(zp true [7,21,31] [] 0 0 (by decide)),Z772,Z772⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [6,17] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.1.2.1,(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u88 88),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 47 3 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1099,(zp true [14,21,47] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨(R u70 Z1988 70),(zp false [20,39] [46] 0 1 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R Z2756 u56 56),(zp false [20,30,53] [] 0 0 (by decide)),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u87 Z340 87),(zp true [11,41] [32] 0 1 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1360,(zp true [26,28,47] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2198,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),Z2198,Z2198⟩,(R u60 bk43.2.2.2.2.1.2 60)⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [31,41] [16] 1 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1582,(zp true [35,38,61] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(R u64 (R u60 (zu 63 0 [62,59,31] (by decide)) 60) 64)⟩,⟨⟨(R u78 Z818 78),(zp true [7,31,38] [] 0 0 (by decide)),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1779,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z1779,Z1779⟩,⟨Z2522,(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),Z2522,Z2522⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨(R u84 Z173 84),(zb 54 0 (by decide)),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u87 Z1188 87),(zp true [14,31,61] [] 0 0 (by decide)),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2043,(R (R (zp false [23,29] [46] 0 0 (by decide)) u88 88) u94 94),Z2043,Z2043⟩,⟨Z2801,(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),Z2801,Z2801⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),(zp true [14,61] [32] 0 1 (by decide)),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1411,(zp true [26,47,61] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,18,53] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R u64 (R u60 (zu 59 0 [63,51,27] (by decide)) 60) 64)⟩,⟨⟨Z614,(zp true [35,62] [16] 1 0 (by decide)),Z614,Z614⟩,⟨Z1608,(zp true [37,61,62] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(m.conC 5 (by decide))⟩,⟨⟨(R (R Z907 u20 20) u26 26),(zp true [7,41,62] [] 0 0 (by decide)),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1840,(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u94 94),Z1840,Z1840⟩,⟨bk113.1.2.2.2.1,(zp false [17,20,51] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 30 3 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R u90 Z926 90),(zp true [11,14,61] [] 0 0 (by decide)),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1852,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),Z1852,Z1852⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R u84 Z179 84),(m.conC 9 (by decide)),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u87 Z1193 87),(zp true [14,37,61] [] 0 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2049,(R (zp false [23,39] [40] 0 0 (by decide)) u88 88),Z2049,Z2049⟩,⟨(R (R Z2812 u23 23) u56 56),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨Z388,(zp true [21,31] [16] 0 0 (by decide)),Z388,Z388⟩,⟨(R u60 Z1432 60),(zp true [28,31,38] [] 0 0 (by decide)),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨bk107.1.2.2.1.1,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,bk45.2.2.2.2.1.2⟩,⟨⟨bk45.1.1.1.2.2.2,(zp true [37,61] [16] 1 0 (by decide)),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨Z1614,(zp true [38,61,62] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(zb 3 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 35 5 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u84 Z1018 84),(zp true [11,28,47] [] 0 0 (by decide)),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1886,(zp false [17,51] [46] 0 1 (by decide)),Z1886,Z1886⟩,⟨(R (R Z2651 u20 20) u56 56),(zp false [17,53,57] [] 0 0 (by decide)),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 62 3 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R Z1275 u26 26),(zp true [21,28,47] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2082,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z2082,Z2082⟩,⟨(R u120 Z2878 120),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z483 u26 26),(zp true [21,62] [32] 0 1 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1471,(zp true [28,47,62] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨(R u60 bk43.2.1.1.2.2.2 60),(zp false [3,39,53] [] 0 0 (by decide)),(R u60 bk43.2.1.1.2.2.2 60),(R u60 bk43.2.1.1.2.2.2 60)⟩,(R u64 (zu 61 0 [63,45,29] (by decide)) 64)⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(zp true [61,62] [32] 0 1 (by decide)),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨(R u64 Z1643 64),(zp false [3,30] [46] 0 1 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2483,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z2483,Z2483⟩,(zb 11 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 42 2 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R Z1065 u23 23),(zp true [11,38,61] [] 0 0 (by decide)),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R Z1966 u6 6),(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨bk113.2.2.1.1.1,(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z309,(zp true [7,47] [16] 1 0 (by decide)),Z309,Z309⟩,⟨(R u90 Z1343 90),(zp true [21,38,47] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [30,54] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R u60 (zu 57 0 [59,61,41] (by decide)) 60)⟩,⟨⟨bk43.1.1.1.1.1,(zp true [28,61] [32] 0 1 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R (R Z1540 u14 14) u26 26),(zp true [31,38,62] [] 0 0 (by decide)),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨bk45.1.2.1.2.1,(R (R (zp false [6,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨(R u78 Z804 78),(zp true [7,26,28] [] 0 0 (by decide)),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1749,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z1749,Z1749⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 48 5 (by decide)),Z139,Z139⟩,⟨Z1108,(zp true [14,26,38] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z2000,(zp false [20,54] [40] 1 0 (by decide)),Z2000,Z2000⟩,⟨(R u120 Z2764 120),(R (zp false [23,27,54] [] 0 0 (by decide)) u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u87 Z345 87),(zp true [14,21] [16] 1 0 (by decide)),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1378,(zp true [26,31,38] [] 0 0 (by decide)),Z1378,Z1378⟩,⟨Z2206,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),Z2206,Z2206⟩,bk107.2.2.2.2.2.2⟩,⟨⟨Z579,(zp true [31,61] [32] 0 1 (by decide)),Z579,Z579⟩,⟨(R Z1593 u23 23),(zp true [35,47,62] [] 0 0 (by decide)),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨bk109.2.1.2.1.1,(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(R u64 (R u60 (zu 63 0 [59,47,31] (by decide)) 60) 64)⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [7,35,47] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨bk43.1.1.2.1.2.2,(zp false [9,53] [46] 0 1 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.2.2.1,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 24 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 31 4 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R (R Z958 u20 20) u23 23),(zp true [11,21,41] [] 0 0 (by decide)),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1859,(zp false [17,18] [46] 0 1 (by decide)),Z1859,Z1859⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z189,(m.conC 2 (by decide)),Z189,Z189⟩,⟨(R (R u87 Z1197 87) u88 88),(zp true [14,41,61] [] 0 0 (by decide)),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2054,(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),Z2054,Z2054⟩,⟨(R u120 Z2818 120),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z404 u88 88),(zp true [21,35] [16] 1 0 (by decide)),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1442 90),(zp true [28,31,62] [] 0 0 (by decide)),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,bk109.2.2.1.2.2.2⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [38,41] [32] 0 1 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u87 Z1618 87),(zp true [47,61,62] [] 0 0 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 37 3 (by decide)),Z35,Z35⟩,⟨(R u84 Z1025 84),(zp true [11,31,37] [] 0 0 (by decide)),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1890,(zp false [18,20] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨(R u120 Z2666 120),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zp true [7,11] [32] 0 1 (by decide)),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u90 Z1281 90),(zp true [21,31,37] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u120 Z2087 120),(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u90 Z488 90),(zp true [26,47] [32] 0 1 (by decide)),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1503,(zp true [31,35,41] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R (zl 61 1 [60,63,57,53,45] (by decide)) u128 128)⟩,⟨⟨Z724,(zp true [7,11,62] [] 0 0 (by decide)),Z724,Z724⟩,⟨(R (R (R Z1673 u88 88) u94 94) u128 128),(zp false [3,39] [46] 0 1 (by decide)),(R (R (R Z1673 u88 88) u94 94) u128 128),(R (R (R Z1673 u88 88) u94 94) u128 128)⟩,⟨bk49.1.1.1.1.2.2,(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u88 88),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 11 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 44 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u87 Z1082 87),(zp true [11,41,62] [] 0 0 (by decide)),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u70 Z1973 70),(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u87 Z329 87),(zp true [7,62] [16] 1 0 (by decide)),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u90 Z1353 90),(zp true [21,41,61] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2174,(zp false [51,54] [46] 0 1 (by decide)),Z2174,Z2174⟩,(R u90 (zu 57 1 [56,41,25] (by decide)) 90)⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [31,35] [16] 1 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R (R Z1545 u14 14) u26 26),(zp true [31,47,61] [] 0 0 (by decide)),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨bk109.1.2.2.2.1,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128)⟩,⟨⟨Z810,(zp true [7,26,62] [] 0 0 (by decide)),Z810,Z810⟩,⟨Z1768,(zp false [6,51] [46] 0 1 (by decide)),Z1768,Z1768⟩,⟨bk113.1.2.1.1.1,(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 18 3 (by decide))⟩⟩,⟨⟨⟨Z152,(zb 51 5 (by decide)),Z152,Z152⟩,⟨Z1128,(zp true [14,28,61] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z2017,(R (zp false [23,24] [40] 1 0 (by decide)) u88 88),Z2017,Z2017⟩,⟨(R u120 Z2773 120),(R (R (zp false [23,29,51] [] 0 0 (by decide)) u88 88) u94 94),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z359,(zp true [14,31] [16] 1 0 (by decide)),Z359,Z359⟩,⟨Z1388,(zp true [26,35,61] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨bk43.1.2.2.1.2.1,(zp false [3,17,20] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(R u60 (zu 59 0 [58,57,51] (by decide)) 60)⟩,⟨⟨Z589,(zp true [35,38] [16] 1 0 (by decide)),Z589,Z589⟩,⟨(R u87 Z1600 87),(zp true [37,38,61] [] 0 0 (by decide)),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨bk45.2.2.1.1.2.2,(zp false [9,20,33] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(m.conC 1 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [7,37,61] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 26 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 33 2 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u87 (R u84 Z968 84) 87),(zp true [11,26,28] [] 0 0 (by decide)),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1874,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),Z1874,Z1874⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.1,(m.conC 8 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨(R (R Z1222 u20 20) u23 23),(zp true [14,61,62] [] 0 0 (by decide)),(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨Z2062,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),Z2062,Z2062⟩,⟨(R u120 (R u87 Z2822 87) 120),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [21,38] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u90 Z1451 90),(zp true [28,37,41] [] 0 0 (by decide)),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨Z2242,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z2242,Z2242⟩,bk109.2.2.1.2.2.1⟩,⟨⟨bk109.1.1.1.2.1,(zp true [38,62] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1627,(zp false [3,17] [46] 0 1 (by decide)),Z1627,Z1627⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 7 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 38 3 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u84 Z1035 84),(zp true [11,31,61] [] 0 0 (by decide)),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨bk109.1.1.2.1.1,(zp false [18,27] [46] 0 1 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2681,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(zp true [7,31] [16] 1 0 (by decide)),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u90 Z1290 90),(zp true [21,31,61] [] 0 0 (by decide)),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u120 Z2092 120),(R (zp false [29,53] [46] 0 0 (by decide)) u94 94),(R u120 Z2092 120),(R u120 Z2092 120)⟩,(zl 56 0 [57,58,60,40,24] (by decide))⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zp true [28,31] [16] 1 0 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R Z1515 u94 94),(zp true [31,37,38] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [6,15,33] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94)⟩,⟨⟨(R Z749 u16 16),(zp true [7,14,41] [] 0 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R Z1677 u88 88) u94 94) u128 128),(zp false [3,54] [46] 0 1 (by decide)),(R (R (R Z1677 u88 88) u94 94) u128 128),(R (R (R Z1677 u88 88) u94 94) u128 128)⟩,⟨bk49.1.1.2.1.2.2,(R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u88 88),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 47 0 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1095,(zp true [14,21,31] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨(R u70 Z1984 70),(zp false [20,33] [40] 1 0 (by decide)),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2742,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z2742,Z2742⟩⟩,⟨⟨(R u87 Z334 87),(zp true [11,31] [32] 0 1 (by decide)),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u90 Z1357 90),(zp true [21,61,62] [] 0 0 (by decide)),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2178,(zp false [3,6,39] [] 0 0 (by decide)),Z2178,Z2178⟩,(R u90 (zu 57 1 [49,41,25] (by decide)) 90)⟩,⟨⟨bk107.1.1.2.1.1,(zp true [31,37] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1576,(zp true [35,37,61] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk109.2.1.1.2.1,(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(R u64 (zu 63 0 [62,61,47] (by decide)) 64)⟩,⟨⟨(R u78 Z815 78),(zp true [7,28,62] [] 0 0 (by decide)),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1774,(zp false [9,20] [46] 0 1 (by decide)),Z1774,Z1774⟩,⟨bk113.1.2.1.1.2.1,(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨(R Z165 u20 20),(zb 53 3 (by decide)),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u87 Z1185 87),(zp true [14,31,38] [] 0 0 (by decide)),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2025,(R (zp false [23,27] [46] 0 1 (by decide)) u88 88),Z2025,Z2025⟩,⟨Z2778,(R (zp false [23,30,53] [] 0 0 (by decide)) u88 88),Z2778,Z2778⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),(zp true [14,37] [32] 0 1 (by decide)),(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1399,(zp true [26,38,61] [] 0 0 (by decide)),Z1399,Z1399⟩,⟨(R u43 Z2225 43),(zp false [3,17,53] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u64 (R u60 (zu 59 0 [57,63,51] (by decide)) 60) 64)⟩,⟨⟨Z608,(zp true [35,47] [32] 0 1 (by decide)),Z608,Z608⟩,⟨Z1605,(zp true [37,41,62] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk109.2.2.1.1.1,(R (zp false [9,23,27] [] 0 0 (by decide)) u88 88),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 0 4 (by decide))⟩,⟨⟨(R (R Z904 u20 20) u26 26),(zp true [7,38,62] [] 0 0 (by decide)),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z1833,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),Z1833,Z1833⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 27 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 35 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u87 Z979 87),(zp true [11,28,31] [] 0 0 (by decide)),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1881,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z1881,Z1881⟩,⟨Z2626,(zp false [17,30,53] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(m.conC 1 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨(R (R Z1227 u20 20) u56 56),(zp true [21,26,61] [] 0 0 (by decide)),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2077,(zp false [27,30] [46] 0 1 (by decide)),Z2077,Z2077⟩,⟨(R u87 Z2833 87),(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z459,(zp true [21,47] [16] 1 0 (by decide)),Z459,Z459⟩,⟨Z1467,(zp true [28,38,61] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk43.2.1.2.1.1,(zp false [3,30,39] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(R u64 (zu 61 0 [60,63,29] (by decide)) 64)⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [47,61] [16] 1 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u64 Z1634 64),(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u64 Z2449 64),(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u88 88),(R u64 Z2449 64),(R u64 Z2449 64)⟩,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 41 2 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R (R u84 Z1040 84) u88 88),(zp true [11,35,62] [] 0 0 (by decide)),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1939,(zp false [18,39] [46] 0 1 (by decide)),Z1939,Z1939⟩,⟨bk49.2.1.2.2.1,(R (R (zp false [20,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z300,(zp true [7,38] [16] 1 0 (by decide)),Z300,Z300⟩,⟨(R u90 Z1336 90),(zp true [21,35,61] [] 0 0 (by decide)),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2097,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),Z2097,Z2097⟩,bk113.2.2.2.2.2.1⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zp true [28,38] [32] 0 1 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1521,(zp true [31,37,62] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk45.1.2.2.2.1,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩,⟨⟨Z773,(zp true [7,21,41] [] 0 0 (by decide)),Z773,Z773⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [6,20] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.1.2.2.1,(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u88 88),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(m.conC 10 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1100,(zp true [14,21,61] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨(R u70 Z1989 70),(zp false [20,51] [40] 1 0 (by decide)),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R Z2757 u56 56),(R (R (zp false [23,24,29] [] 0 0 (by decide)) u88 88) u94 94),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z341,(zp true [11,47] [32] 0 1 (by decide)),Z341,Z341⟩,⟨Z1361,(zp true [26,28,61] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨Z2201,(zp false [3,9,39] [] 0 0 (by decide)),Z2201,Z2201⟩,(R u60 bk43.2.2.2.1.2.1 60)⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [31,41] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1584,(zp true [35,38,62] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk109.1.2.2.1.1,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(R u64 (zu 63 0 [62,47,31] (by decide)) 64)⟩,⟨⟨(R u78 Z819 78),(zp true [7,31,41] [] 0 0 (by decide)),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1780,(R (zp false [9,29] [46] 0 1 (by decide)) u94 94),Z1780,Z1780⟩,⟨bk49.1.2.1.2.2.2,(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨Z174,(zb 54 1 (by decide)),Z174,Z174⟩,⟨(R u87 Z1189 87),(zp true [14,31,62] [] 0 0 (by decide)),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2044,(R (R (zp false [23,29] [46] 0 1 (by decide)) u88 88) u94 94),Z2044,Z2044⟩,⟨Z2804,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z2804,Z2804⟩⟩,⟨⟨(R u70 Z380 70),(zp true [14,62] [32] 0 1 (by decide)),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1413,(zp true [26,47,62] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk107.2.1.1.1.1,(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R u60 (zl 59 0 [58,57,51,43,27] (by decide)) 60)⟩,⟨⟨Z615,(zp true [35,62] [32] 0 1 (by decide)),Z615,Z615⟩,⟨(R u87 Z1609 87),(zp true [38,41,61] [] 0 0 (by decide)),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨bk109.2.1.2.2.1,(R (zp false [9,23,54] [] 0 0 (by decide)) u88 88),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(m.conC 11 (by decide))⟩,⟨⟨(R Z908 u26 26),(zp true [7,47,61] [] 0 0 (by decide)),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1841,(R (zp false [15,30] [40] 0 0 (by decide)) u16 16),Z1841,Z1841⟩,⟨bk113.1.2.2.1.2.2,(zp false [17,20,53] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.1,(m.conC 5 (by decide)),bk1.1.1.1.1.1,bk1.1.1.1.1.1⟩,⟨Z936,(zp true [11,21,31] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1853,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),Z1853,Z1853⟩,⟨bk49.2.1.2.1.1,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨(R u84 Z181 84),(zb 56 2 (by decide)),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u87 Z1194 87),(zp true [14,37,62] [] 0 0 (by decide)),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2050,(R (zp false [23,39] [46] 0 1 (by decide)) u88 88),Z2050,Z2050⟩,⟨(R u120 Z2815 120),(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u70 Z390 70),(zp true [21,31] [16] 1 0 (by decide)),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R (R Z1434 u20 20) u26 26),(zp true [28,31,41] [] 0 0 (by decide)),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [3,23,53] [] 0 0 (by decide)) u88 88),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,bk109.2.2.2.1.2.2⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [37,61] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u87 Z1615 87),(zp true [41,47,61] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 37 0 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u84 Z1019 84),(zp true [11,28,61] [] 0 0 (by decide)),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1887,(zp false [17,53] [40] 1 0 (by decide)),Z1887,Z1887⟩,⟨(R u120 Z2660 120),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 62 4 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R Z1276 u26 26),(zp true [21,28,61] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u120 Z2083 120),(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zp true [26,31] [16] 1 0 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1474,(zp true [28,61,62] [] 0 0 (by decide)),Z1474,Z1474⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(zp true [7,11,31] [] 0 0 (by decide)),(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨(R Z1646 u16 16),(zp false [3,39] [40] 0 0 (by decide)),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R Z2484 u128 128),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 42 3 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R Z1068 u23 23),(zp true [11,38,62] [] 0 0 (by decide)),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R Z1967 u6 6),(zp false [20,24] [40] 1 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨bk113.2.2.2.1.1,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R Z323 u23 23),(zp true [7,47] [32] 0 1 (by decide)),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u90 Z1347 90),(zp true [21,38,61] [] 0 0 (by decide)),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [33,53] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(R (zl 57 0 [56,61,49,41,25] (by decide)) u26 26)⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [28,62] [16] 1 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R Z1541 u26 26),(zp true [31,41,47] [] 0 0 (by decide)),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u45 Z2312 45),(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zu 62 1 [58,54,30] (by decide))⟩,⟨⟨(R u78 Z805 78),(zp true [7,26,35] [] 0 0 (by decide)),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1754,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),Z1754,Z1754⟩,⟨bk113.1.1.2.2.1,(R (zp false [15,27,33] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 51 0 (by decide)),Z141,Z141⟩,⟨Z1110,(zp true [14,26,61] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z2006,(zp false [20,54] [46] 0 1 (by decide)),Z2006,Z2006⟩,⟨Z2769,(R (R (zp false [23,29,30] [] 0 0 (by decide)) u88 88) u94 94),Z2769,Z2769⟩⟩,⟨⟨(R u87 Z346 87),(zp true [14,21] [32] 0 1 (by decide)),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1383,(zp true [26,31,47] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk43.1.2.2.2.2.1,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,bk107.2.2.2.2.2.1⟩,⟨⟨(R Z586 u16 16),(zp true [31,62] [16] 1 0 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1594 u23 23),(zp true [35,61,62] [] 0 0 (by decide)),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2328 109),(zp false [9,20,24] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 0 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [7,35,61] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨bk43.1.1.2.2.2.1,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 24 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(m.conC 11 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z959 u20 20) u23 23),(zp true [11,21,47] [] 0 0 (by decide)),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1862,(zp false [17,20] [40] 1 0 (by decide)),Z1862,Z1862⟩,⟨bk49.2.1.1.1.1,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z194,(zb 59 0 (by decide)),Z194,Z194⟩,⟨(R (R u87 Z1198 87) u88 88),(zp true [14,41,62] [] 0 0 (by decide)),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2056,(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),Z2056,Z2056⟩,⟨(R u120 Z2819 120),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z406,(zp true [21,35] [32] 0 1 (by decide)),Z406,Z406⟩,⟨(R u84 Z1444 84),(zp true [28,35,37] [] 0 0 (by decide)),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,27,39] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [38,47] [32] 0 1 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1621,(R (zp false [23] [40,46] 0 1 (by decide)) u88 88),Z1621,Z1621⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 7 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 38 0 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R u84 Z1029 84),(zp true [11,31,38] [] 0 0 (by decide)),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨bk45.1.1.2.2.1,(zp false [18,20] [46] 0 1 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u120 (R u84 Z2667 84) 120),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(zp true [7,21] [16] 1 0 (by decide)),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u90 Z1283 90),(zp true [21,31,38] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u120 Z2089 120),(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zp true [26,61] [16] 1 0 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1506,(zp true [31,35,47] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk107.2.1.2.1.1,(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R (R (zl 61 1 [60,63,57,53,29] (by decide)) u94 94) u128 128)⟩,⟨⟨(R Z746 u16 16),(zp true [7,14,26] [] 0 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1674 u94 94) u128 128),(zp false [3,51] [46] 0 1 (by decide)),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨bk49.1.1.1.2.1,(R (R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u88 88) u94 94),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 44 2 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨(R u87 Z1083 87),(zp true [11,47,61] [] 0 0 (by decide)),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u70 Z1976 70),(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z331,(zp true [7,62] [32] 0 1 (by decide)),Z331,Z331⟩,⟨(R (R u90 Z1354 90) u94 94),(zp true [21,41,62] [] 0 0 (by decide)),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2175,(zp false [51,57] [46] 0 1 (by decide)),Z2175,Z2175⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(zp true [31,35] [32] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1572,(zp true [31,47,62] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk109.2.1.1.1.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128)⟩,⟨⟨Z812,(zp true [7,28,31] [] 0 0 (by decide)),Z812,Z812⟩,⟨Z1769,(zp false [6,54] [46] 0 1 (by decide)),Z1769,Z1769⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [15,27,57] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 53 0 (by decide)),Z159,Z159⟩,⟨(R u70 Z1131 70),(zp true [14,28,62] [] 0 0 (by decide)),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2018,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),Z2018,Z2018⟩,⟨(R u120 Z2774 120),(R (R (zp false [23,29,53] [] 0 0 (by decide)) u88 88) u94 94),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z360,(zp true [14,31] [32] 0 1 (by decide)),Z360,Z360⟩,⟨Z1393,(zp true [26,35,62] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(R u60 (zu 59 0 [58,57,27] (by decide)) 60)⟩,⟨⟨(R Z590 u16 16),(zp true [35,38] [32] 0 1 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1601,(zp true [37,38,62] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk45.2.1.2.2.1,(zp false [9,20,39] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(m.conC 2 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [7,37,62] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 26 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 33 3 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u87 (R u84 Z969 84) 87),(zp true [11,26,47] [] 0 0 (by decide)),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1875,(zp false [17,24] [46] 0 1 (by decide)),Z1875,Z1875⟩,⟨bk113.2.1.2.1.1,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zb 59 4 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨(R (R (R Z1223 u20 20) u23 23) u56 56),(zp true [21,26,31] [] 0 0 (by decide)),(R (R (R Z1223 u20 20) u23 23) u56 56),(R (R (R Z1223 u20 20) u23 23) u56 56)⟩,⟨Z2064,(zp false [24,33] [46] 0 1 (by decide)),Z2064,Z2064⟩,⟨(R u120 (R u87 Z2823 87) 120),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [21,41] [16] 1 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u90 (R u84 Z1453 84) 90),(zp true [28,37,61] [] 0 0 (by decide)),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,bk109.2.2.1.2.1⟩,⟨⟨bk109.1.1.1.1.2,(zp true [41,47] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u64 Z1629 64),(zp false [3,18] [46] 0 1 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u88 88),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 38 5 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R (R u84 Z1036 84) u88 88),(zp true [11,31,62] [] 0 0 (by decide)),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨bk109.1.1.2.2.1,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(zp true [7,31] [32] 0 1 (by decide)),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1299,(zp true [21,31,62] [] 0 0 (by decide)),Z1299,Z1299⟩,⟨Z2093,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Z2093,Z2093⟩,bk113.2.2.2.1.2.2⟩,⟨⟨(R u78 Z498 78),(zp true [28,31] [32] 0 1 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1516 u94 94),(zp true [31,37,41] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R Z2294 u124 124),(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R (R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94) u128 128)⟩,⟨⟨Z750,(zp true [7,14,47] [] 0 0 (by decide)),Z750,Z750⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,57] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.1.2.2.2.2,(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u88 88),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 47 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1096,(zp true [14,21,37] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨(R u70 Z1985 70),(zp false [20,33] [46] 0 1 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2754,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z2754,Z2754⟩⟩,⟨⟨Z335,(zp true [11,37] [32] 0 1 (by decide)),Z335,Z335⟩,⟨(R (R u90 Z1358 90) u94 94),(zp true [26,28,31] [] 0 0 (by decide)),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2179,(zp false [3,9,20] [] 0 0 (by decide)),Z2179,Z2179⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u124 124)⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [31,38] [16] 1 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1578,(zp true [35,37,62] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk109.2.1.1.2.2.2,(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(R u64 (zu 63 0 [62,61,31] (by decide)) 64)⟩,⟨⟨(R u78 Z816 78),(zp true [7,31,35] [] 0 0 (by decide)),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1776,(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),Z1776,Z1776⟩,⟨bk113.1.1.1.1.1,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨(R Z166 u20 20),(zb 53 4 (by decide)),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u87 Z1186 87),(zp true [14,31,41] [] 0 0 (by decide)),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2032,(R (R (zp false [23,29] [40] 0 0 (by decide)) u88 88) u94 94),Z2032,Z2032⟩,⟨Z2785,(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),Z2785,Z2785⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),(zp true [14,38] [32] 0 1 (by decide)),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1409,(zp true [26,38,62] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R u64 (R u60 (zu 59 0 [57,63,27] (by decide)) 60) 64)⟩,⟨⟨Z612,(zp true [35,61] [16] 1 0 (by decide)),Z612,Z612⟩,⟨(R u87 Z1606 87),(zp true [37,47,61] [] 0 0 (by decide)),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨bk109.2.1.2.2.2.2,(R (R (zp false [9,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(m.conC 4 (by decide))⟩,⟨⟨(R (R Z905 u20 20) u26 26),(zp true [7,41,47] [] 0 0 (by decide)),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1837,(R (zp false [15,27] [46] 0 1 (by decide)) u16 16),Z1837,Z1837⟩,⟨bk113.1.2.1.2.2.1,(zp false [17,20,30] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 27 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 35 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u87 Z980 87),(zp true [11,28,35] [] 0 0 (by decide)),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1882,(zp false [17,30] [46] 0 1 (by decide)),Z1882,Z1882⟩,⟨Z2628,(zp false [17,39,53] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(m.conC 7 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1254,(zp true [21,26,62] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R u120 Z2078 120),(zp false [27,39] [46] 0 1 (by decide)),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 Z2867 120),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z463,(zp true [21,47] [32] 0 0 (by decide)),Z463,Z463⟩,⟨Z1468,(zp true [28,38,62] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,30,53] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(R u64 (zu 61 0 [63,57,53] (by decide)) 64)⟩,⟨⟨(R u78 Z698 78),(zp true [47,61] [32] 0 1 (by decide)),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1636,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),Z1636,Z1636⟩,⟨(R Z2457 u16 16),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 9 4 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 41 3 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨(R (R u84 Z1041 84) u88 88),(zp true [11,37,41] [] 0 0 (by decide)),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1943,(zp false [18,51] [46] 0 1 (by decide)),Z1943,Z1943⟩,⟨bk113.2.2.1.2.1,(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z302,(zp true [7,38] [32] 0 1 (by decide)),Z302,Z302⟩,⟨(R u90 Z1337 90),(zp true [21,35,62] [] 0 0 (by decide)),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [30,33] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,bk113.2.2.2.2.2.2⟩,⟨⟨(R u78 Z503 78),(zp true [28,47] [16] 1 0 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1523,(zp true [31,38,41] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zu 62 0 [58,54,30] (by decide))⟩,⟨⟨Z774,(zp true [7,21,47] [] 0 0 (by decide)),Z774,Z774⟩,⟨Z1731,(zp false [6,20] [46] 0 1 (by decide)),Z1731,Z1731⟩,⟨bk113.1.1.1.2.2.2,(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 47 5 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1102,(zp true [14,21,62] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1990,(zp false [20,51] [46] 0 1 (by decide)),Z1990,Z1990⟩,⟨(R Z2760 u56 56),(R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u94 94),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u87 Z342 87),(zp true [11,61] [32] 0 1 (by decide)),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1362,(zp true [26,28,62] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨Z2202,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z2202,Z2202⟩,bk43.2.2.2.2.2.1⟩,⟨⟨Z559,(zp true [31,47] [16] 1 0 (by decide)),Z559,Z559⟩,⟨Z1585,(zp true [35,41,61] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk109.1.2.1.2.2.1,(zp false [9,18,20] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(R u64 (R u60 (zu 63 0 [61,59,47] (by decide)) 60) 64)⟩,⟨⟨Z821,(zp true [7,31,47] [] 0 0 (by decide)),Z821,Z821⟩,⟨Z1781,(zp false [9,33] [46] 0 1 (by decide)),Z1781,Z1781⟩,⟨bk49.1.2.2.1.1,(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨(R u84 Z175 84),(zb 54 2 (by decide)),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u87 Z1190 87),(zp true [14,35,61] [] 0 0 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2046,(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),Z2046,Z2046⟩,⟨(R (R Z2809 u23 23) u56 56),(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R u70 Z381 70),(zp true [21,26] [16] 1 0 (by decide)),(R u70 Z381 70),(R u70 Z381 70)⟩,⟨Z1419,(zp true [26,61,62] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(m.sepC 60 (by decide))⟩,⟨⟨Z616,(zp true [37,41] [16] 1 0 (by decide)),Z616,Z616⟩,⟨Z1611,(zp true [38,41,62] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zb 3 0 (by decide))⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(zp true [7,47,62] [] 0 0 (by decide)),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1847,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),Z1847,Z1847⟩,⟨bk113.2.1.1.1.1,(R (zp false [17,23,27] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 29 2 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
