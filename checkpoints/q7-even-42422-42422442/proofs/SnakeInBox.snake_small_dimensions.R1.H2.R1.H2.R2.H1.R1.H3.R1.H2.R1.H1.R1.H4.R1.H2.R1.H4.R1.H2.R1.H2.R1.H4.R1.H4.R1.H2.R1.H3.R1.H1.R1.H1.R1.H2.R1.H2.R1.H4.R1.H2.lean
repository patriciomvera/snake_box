import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s29692 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342691) (lf 792724800862027814) (lf 57349)) (node (lf 10478164980977407000588) (lf 8265060158517142978576) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 46734412161093) (lf 7822338313941447966760) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 950367284923760682) (lf 6778560549) (lf 6778560549))) (node (node (lf 79791760605864921497911300) (lf 1597468) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035927981061849222) (lf 7379535382582227583000) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939107644646129676) (lf 123159127523406) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315726417) (lf 936823496263729160) (lf 7315726417) (lf 7315726417))) (node (node (lf 9961593089371192508422) (lf 837769597188259894) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 35737416605737) (lf 1008905279020367900) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085573265) (lf 9371873831031705026614) (lf 123709085573265) (lf 123709085573265)) (node (lf 3219847) (lf 936836692953399310) (lf 3219847) (lf 3219847))) (node (node (lf 29139004497941) (lf 7822104113566684741648) (lf 29139004497941) (lf 29139004497941)) (node (lf 1384601) (lf 810734798640676894) (lf 1384601) (lf 1384601)) (node (lf 2056347) (lf 9371954912317672259668) (lf 2056347) (lf 2056347)) (node (lf 3375413) (lf 801734202898137130) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335443) (lf 3252619) (lf 1062942977796407338) (lf 1335443)) (node (lf 8191075032088930599054) (lf 1008889885857382424) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1630279) (lf 9371765739143089799212) (lf 1630279) (lf 1630279)) (node (lf 13282128667113555558440) (lf 1062965523690389572) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7379454313395251101828) (lf 139651063988252) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121824393) (lf 9371846792941266337816) (lf 97318121824393) (lf 97318121824393)) (node (lf 8707800064226900869260) (lf 7527109350565335220276) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727329300533) (lf 7674512144379207122956) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 44531361898509) (lf 954865386523361338) (lf 44531361898509) (lf 44531361898509)) (node (lf 1466419) (lf 1144016568389681180) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 9371846811632964010042) (lf 64327135043605) (lf 64327135043605)) (node (lf 3326221) (lf 1062937482922655764) (lf 3326221) (lf 3326221))) (node (node (lf 7822230218758660702340) (lf 6346391609265000529936) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16845856939) (lf 918821190502973470) (lf 16845856939) (lf 16845856939)) (node (lf 14832804045) (lf 950352989259120652) (lf 14832804045) (lf 14832804045)) (node (lf 3473729) (lf 97867273142322) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074084997) (lf 3506559) (lf 1062946276868194352) (lf 11074084997)) (node (lf 319523) (lf 94568200896536) (lf 319523) (lf 319523)) (node (lf 99135754527527676485877828) (lf 109963377180726) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8389501029) (lf 8707529810309797806088) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624500363) (lf 1144021518340046878) (lf 13624500363) (lf 13624500363)) (node (lf 8633913990596238000266) (lf 837756396002066460) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405532717199) (lf 9371846808334429126708) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980599019) (lf 7674584201973245181964) (lf 16980599019) (lf 16980599019))) (node (node (lf 97316511015049) (lf 113254932701248) (lf 97316511015049) (lf 97316511015049)) (node (lf 29140480991253) (lf 1008918473160097820) (lf 29140480991253) (lf 29140480991253)) (node (lf 974919) (lf 1144024264971190336) (lf 974919) (lf 974919)) (node (lf 3522841) (lf 8707655917696434176020) (lf 3522841) (lf 3522841))) (node (node (lf 12282224791) (lf 100065222246416) (lf 12282224791) (lf 12282224791)) (node (lf 35738356244511) (lf 9371954882630858309662) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401457348688) (lf 950373880517230612) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391821) (lf 129753110446188) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10134610055) (lf 107212584484888) (lf 1062957271984472132) (lf 10134610055)) (node (lf 125905692565637) (lf 116558433779736) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291179273090748661770) (lf 13690830912) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8523735147) (lf 6494001586253917896712) (lf 8523735147) (lf 8523735147))) (node (node (lf 112709673787531) (lf 13826023502) (lf 112709673787531) (lf 112709673787531)) (node (lf 11611234469) (lf 1144006672784883740) (lf 11611234469) (lf 11611234469)) (node (lf 53331750412305) (lf 8264979114614571089974) (lf 53331750412305) (lf 53331750412305)) (node (lf 2072797) (lf 8707655913298387664908) (lf 2072797) (lf 2072797))) (node (node (lf 7674566190327676371080) (lf 1008922877850550356) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11437512784544503480342) (lf 756691603112132638) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 761883) (lf 8265060189303468556360) (lf 761883) (lf 761883)) (node (lf 3260709) (lf 765702107344224292) (lf 3260709) (lf 3260709))) (node (node (lf 720660063086346376) (lf 7527091316375616405520) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1144019321196298398) (lf 8264952085320225423400) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1892515) (lf 950352990869733412) (lf 1892515) (lf 1892515)) (node (lf 3359067) (lf 792723702155706404) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548871) (lf 3244397) (lf 936839988938145830) (lf 548871)) (node (lf 1279072873654419468) (lf 9372080975723843518480) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 97926681115943859833552900) (lf 9372080988917983051816) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 129757741613220) (lf 1062972119015325738) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 84122371432583) (lf 109964249595932) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112241189) (lf 9297996766251510611992) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886871749) (lf 138552693194836) (lf 130305886871749) (lf 130305886871749)) (node (lf 1657385143260479568) (lf 1062924286098735112) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 113810124972175) (lf 900827140072210486) (lf 113810124972175) (lf 113810124972175)) (node (lf 3288702993) (lf 100059853537308) (lf 3288702993) (lf 3288702993)) (node (lf 123709085524113) (lf 9298167919530025418806) (lf 123709085524113) (lf 123709085524113)) (node (lf 3293443) (lf 6493992582353198022670) (lf 3293443) (lf 3293443))) (node (node (lf 46732801187861) (lf 774698303697944592) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104751532957909034) (lf 6863008537417445982238) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510321741) (lf 1004379691844468744) (lf 6510321741) (lf 6510321741)) (node (lf 3424567) (lf 1062942981286101034) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 3375485) (lf 801737498480230448) (lf 872488965)) (node (lf 8191210140077751713934) (lf 6715326495137909162008) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 98531217785703672605851654) (lf 9371900847131911159852) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040960235) (lf 129756532998252) (lf 16040960235) (lf 16040960235))) (node (node (lf 1138699) (lf 819744752982736926) (lf 1138699) (lf 1138699)) (node (lf 11342749833) (lf 9371864807339775852568) (lf 11342749833) (lf 11342749833)) (node (lf 1695823) (lf 9371783757939645825076) (lf 1695823) (lf 1695823)) (node (lf 112434676543674628493180980) (lf 747685508469276684) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 26939175837705) (lf 1008913531397734458) (lf 26939175837705) (lf 26939175837705)) (node (lf 92487031301390908245950482) (lf 116553870213148) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510330671253) (lf 9298086856935755857978) (lf 121510330671253) (lf 121510330671253)) (node (lf 3440913) (lf 6493992585651732906004) (lf 3440913) (lf 3440913))) (node (node (lf 1677910035) (lf 6862900443329807499280) (lf 1677910035) (lf 1677910035)) (node (lf 12550840493) (lf 1134993975837982750) (lf 12550840493) (lf 12550840493)) (node (lf 794719) (lf 1062972117002059788) (lf 794719) (lf 794719)) (node (lf 3178821) (lf 104464342908990) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221601413) (lf 79167186239504) (lf 855781793520402482) (lf 13221601413)) (node (lf 1368227) (lf 7527046284777389129752) (lf 1368227) (lf 1368227)) (node (lf 99135754527527676485861384) (lf 123157516910646) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315497005) (lf 792721504474628104) (lf 7315497005) (lf 7315497005))) (node (node (lf 15944059559941) (lf 1008900880973979692) (lf 15944059559941) (lf 15944059559941)) (node (lf 26941055131661) (lf 927828389891653660) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092566125297806) (lf 9371864822732938641460) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114816699) (lf 8707610877302113878028) (lf 17114816699) (lf 17114816699))) (node (node (lf 114910844559503) (lf 138551552344128) (lf 114910844559503) (lf 114910844559503)) (node (lf 1387137825643986964) (lf 1008919572671741980) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1728711) (lf 1144026463994478656) (lf 1728711) (lf 1728711)) (node (lf 3473693) (lf 7674647256766074994708) (lf 3473693) (lf 3473693))) (node (node (lf 1261021641035644936) (lf 112159850332176) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 69823350956063) (lf 100066832859176) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101206689) (lf 122606553661476) (lf 15101206689) (lf 15101206689)) (node (lf 3408207) (lf 747687705076613156) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13356032135) (lf 83567178965016) (lf 8781713142954398154832) (lf 13356032135)) (node (lf 8412490009117514285188) (lf 810731500105793560) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893197963) (lf 16912449600) (lf 13893197963) (lf 13893197963)) (node (lf 140203773452495) (lf 6494019600652427411464) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 112711552835717) (lf 15033172003) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879686309) (lf 12080021532) (lf 11879686309) (lf 11879686309)) (node (lf 6510223437) (lf 918834384642506806) (lf 6510223437) (lf 6510223437)) (node (lf 14093884496544902398014) (lf 8707745985290935238668) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1204243) (lf 1135030259721961539) (lf 1204243) (lf 1204243)) (node (lf 12819292327) (lf 6641602572536254922782) (lf 12819292327) (lf 12819292327)) (node (lf 614427) (lf 9298167929425630068808) (lf 614427) (lf 614427)) (node (lf 3211559) (lf 882795697656070180) (lf 3211559) (lf 3211559))) (node (node (lf 1946378251) (lf 837748699823554576) (lf 1946378251) (lf 1946378251)) (node (lf 21475369022) (lf 9371765736944066543656) (lf 21475369022) (lf 21475369022)) (node (lf 1990851) (lf 950357388916310052) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 8707664933691781955620) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 7231916403891613597738) (lf 1204357)) (node (lf 10551960982613777399822) (lf 10200776728) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 117111478853765) (lf 11543248940) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927719) (lf 1004400585250062384) (lf 7449927719) (lf 7449927719))) (node (node (lf 92918464454789) (lf 116559171977244) (lf 92918464454789) (lf 92918464454789)) (node (lf 26940786647049) (lf 927825091357048856) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724033677) (lf 139654889193596) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657384043480219696) (lf 7674485122781442850828) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 7600770206283894702214) (lf 1008913531129298998) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4362477585) (lf 1008906378532012060) (lf 4362477585) (lf 4362477585)) (node (lf 1008921229187940496) (lf 918836583665762362) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3547567) (lf 738678309751390228) (lf 3547567) (lf 3547567))) (node (node (lf 117108257235091) (lf 837748699420655632) (lf 117108257235091) (lf 117108257235091)) (node (lf 94905178124557991190806554) (lf 7822239229252087496734) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389369941) (lf 1004417075240370184) (lf 8389369941) (lf 8389369941)) (node (lf 3391803) (lf 882802294725836848) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409392645) (lf 3473789) (lf 936845486496284720) (lf 1409392645)) (node (lf 123705863905425) (lf 8264852997332330070040) (lf 123705863905425) (lf 123705863905425)) (node (lf 15503843527) (lf 12080119860) (lf 15503843527) (lf 15503843527)) (node (lf 16846282987) (lf 6493884492663606050824) (lf 16846282987) (lf 16846282987))) (node (node (lf 2885804043) (lf 900827138461597726) (lf 2885804043) (lf 2885804043)) (node (lf 10994520700901422022666) (lf 9371900836136794882072) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 100949364644900102929432590) (lf 954862082686713908) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523800631) (lf 882793497290637324) (lf 8523800631) (lf 8523800631))) (node (node (lf 10035389090457605750796) (lf 1144021520219095098) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 102816619585683) (lf 918844280247222300) (lf 102816619585683) (lf 102816619585683)) (node (lf 117112082825364) (lf 9298167921729048674362) (lf 117112082825364) (lf 117112082825364)) (node (lf 3178773) (lf 8707601874500905631764) (lf 3178773) (lf 3178773))) (node (node (lf 3691241495) (lf 7600770206279531741200) (lf 3691241495) (lf 3691241495)) (node (lf 12483723436) (lf 8265060166213724373022) (lf 12483723436) (lf 12483723436)) (node (lf 1843423) (lf 950352989393338382) (lf 1843423) (lf 1843423)) (node (lf 3293509) (lf 1071964474192019524) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7231862348606289805445) (lf 878288798419763216) (lf 1062947376379822130) (lf 7231862348606289805445)) (node (lf 29140078370853) (lf 9371720692151699734552) (lf 29140078370853) (lf 29140078370853)) (node (lf 114362699792580) (lf 109963645616186) (lf 114362699792580) (lf 114362699792580)) (node (lf 130307497500845) (lf 1062937482117349384) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 42334217805837) (lf 12215148598) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403964941) (lf 1144001175226662940) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523156041) (lf 9371900851529957670964) (lf 44535523156041) (lf 44535523156041)) (node (lf 2072701) (lf 7674611223571009454092) (lf 2072701) (lf 2072701))) (node (node (lf 97317584773261) (lf 1135017070347386952) (lf 97317584773261) (lf 97317584773261)) (node (lf 12148170917) (lf 1135023662652096540) (lf 12148170917) (lf 12148170917)) (node (lf 6510288981) (lf 1144027563506122816) (lf 6510288981) (lf 6510288981)) (node (lf 3408159) (lf 8707745989688981749780) (lf 3408159) (lf 3408159))) (node (node (lf 1261056275853246472) (lf 139647641436176) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 69823216672799) (lf 112161460944936) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892581) (lf 122607493185586) (lf 1892581) (lf 1892581)) (node (lf 3375445) (lf 7674611236765148987428) (lf 3375445) (lf 3375445)))) (node (node (node (lf 22541666164743) (lf 918841536568459288) (lf 22541666164743) (lf 22541666164743)) (node (lf 10847144912192706764834) (lf 6863008534118911098904) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 59928551710733) (lf 138551887888456) (lf 59928551710733) (lf 59928551710733)) (node (lf 139654017663182) (lf 792708308187611144) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 918828891648401546) (lf 16913031292) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 15906250925) (lf 13690830876) (lf 15906250925) (lf 15906250925)) (node (lf 53331750363153) (lf 1135007169977516086) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718399) (lf 1062926485121990668) (lf 17114718399) (lf 17114718399))) (node (node (lf 12013707411) (lf 1144052856904466556) (lf 12013707411) (lf 12013707411)) (node (lf 12282405017) (lf 102265185058846) (lf 12282405017) (lf 12282405017)) (node (lf 1810643) (lf 9371873843126332932172) (lf 1810643) (lf 1810643)) (node (lf 3195179) (lf 90170691846180) (lf 3195179) (lf 3195179))) (node (node (lf 3959676955) (lf 927820693310537744) (lf 3959676955) (lf 3959676955)) (node (lf 1597507) (lf 900812289283194920) (lf 1597507) (lf 1597507)) (node (lf 7852597349) (lf 1062965521542905892) (lf 7852597349) (lf 7852597349)) (node (lf 3473761) (lf 8707745998485074772004) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204359) (lf 3539313) (lf 8707664936990316838954) (lf 1204359)) (node (lf 105014166282395) (lf 900803493189877784) (lf 105014166282395) (lf 105014166282395)) (node (lf 7822338331541218279556) (lf 139649520484396) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15503777959) (lf 122607358607408) (lf 15503777959) (lf 15503777959))) (node (node (lf 110512261177481) (lf 138549404860444) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318121824421) (lf 1143997876692058136) (lf 97318121824421) (lf 97318121824421)) (node (lf 130305886822541) (lf 7822239241346715402292) (lf 130305886822541) (lf 130305886822541)) (node (lf 137455262646450) (lf 6051198665889813790732) (lf 137455262646450) (lf 137455262646450))) (node (node (lf 927828394254614662) (lf 102265520652346) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 97318323159184) (lf 918836583665713180) (lf 97318323159184) (lf 97318323159184)) (node (lf 1728707) (lf 1135009369000771642) (lf 1728707) (lf 1728707)) (node (lf 3178765) (lf 801728704534691860) (lf 3178765) (lf 3178765))) (node (node (lf 117110136283269) (lf 927820693310242832) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550824107) (lf 7822257243650597011486) (lf 12550824107) (lf 12550824107)) (node (lf 8389369885) (lf 950340894631034892) (lf 8389369885) (lf 8389369885)) (node (lf 3350935) (lf 1071953479075741744) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 1062946276331290672) (lf 4630683653)) (node (lf 123156108132496) (lf 756688304577249304) (lf 123156108132496) (lf 123156108132496)) (node (lf 1646665) (lf 138550545711156) (lf 1646665) (lf 1646665)) (node (lf 15772246187) (lf 6493893499862860808200) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624254603) (lf 954870333990141982) (lf 13624254603) (lf 13624254603)) (node (lf 102815948431499) (lf 756691601501437980) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912858267791) (lf 7527172400960118521908) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523833451) (lf 87970326413324) (lf 8523833451) (lf 8523833451))) (node (node (lf 88520417992845) (lf 112161125400640) (lf 88520417992845) (lf 88520417992845)) (node (lf 8929061901273753084066) (lf 1135017065582231580) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 729111) (lf 927851479636181056) (lf 729111) (lf 729111)) (node (lf 3375385) (lf 8707628896098669903892) (lf 3375385) (lf 3375385))) (node (node (lf 12282175639) (lf 7822176171160722800656) (lf 12282175639) (lf 12282175639)) (node (lf 138550948823212) (lf 8265096195010743402526) (lf 138550948823212) (lf 138550948823212)) (node (lf 1843297) (lf 1004392886789505044) (lf 1843297) (lf 1843297)) (node (lf 3424585) (lf 114359947657296) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9597689991) (lf 107212047908880) (lf 936853183882985534) (lf 9597689991)) (node (lf 88255274414894044026257412) (lf 10201071640) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 114362699776136) (lf 123157785346106) (lf 114362699776136) (lf 114362699776136)) (node (lf 1135037413930401964) (lf 6493992579054663139336) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 81000834017453136398098442) (lf 1335360) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 59926403915789) (lf 918826688060915740) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412361) (lf 837769590544482358) (lf 53331750412361) (lf 53331750412361)) (node (lf 1711436585663037532) (lf 6567833600744187363340) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 114909770817673) (lf 1008918479804039244) (lf 114909770817673) (lf 114909770817673)) (node (lf 12148056213) (lf 1144052852273938460) (lf 12148056213) (lf 12148056213)) (node (lf 6510288921) (lf 1135030259721961536) (lf 6510288921) (lf 6510288921)) (node (lf 3522847) (lf 936830094138802196) (lf 3522847) (lf 3522847))) (node (node (lf 88520954912905) (lf 9297969740255699828752) (lf 88520954912905) (lf 88520954912905)) (node (lf 140200551866527) (lf 138549740404776) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876131) (lf 129756533358700) (lf 1876131) (lf 1876131)) (node (lf 3490133) (lf 7231916400593078714404) (lf 3490133) (lf 3490133)))) (node (node (node (lf 40133852274697) (lf 107212987154460) (lf 40133852274697) (lf 40133852274697)) (node (lf 819747502366670982) (lf 8264961083723387158552) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 59928551661581) (lf 123158993305676) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976881) (lf 8707664918298619166728) (lf 7449976881) (lf 7449976881))) (node (node (lf 43432789811215) (lf 107214463828020) (lf 43432789811215) (lf 43432789811215)) (node (lf 130303739076749) (lf 16912449564) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573325) (lf 8265060179407863906358) (lf 123709085573325) (lf 123709085573325)) (node (lf 2072801) (lf 738678309348737038) (lf 2072801) (lf 2072801))) (node (node (lf 1220629) (lf 6715299469142098378768) (lf 1220629) (lf 1220629)) (node (lf 1499289) (lf 116558836432926) (lf 1499289) (lf 1499289)) (node (lf 1728715) (lf 9371900865823608832078) (lf 1728715) (lf 1728715)) (node (lf 3391789) (lf 936839992696242214) (lf 3391789) (lf 3391789))) (node (node (lf 12550627475) (lf 7527172381168909221904) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 1134999473396121640) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 950352991003951142) (lf 7315693637) (lf 7315693637)) (node (lf 3162467) (lf 1062939679798427684) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 90117) (lf 3211625) (lf 8707655927592038826022) (lf 90117)) (node (lf 1279072873654468628) (lf 8265069165716397735952) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 55530505183301) (lf 9371864816135868874792) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676933) (lf 950373881993625642) (lf 15906676933) (lf 15906676933))) (node (node (lf 79791760605869319544422404) (lf 100066497314844) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1384489) (lf 7527109335172172431384) (lf 1384489) (lf 1384489)) (node (lf 114912724082885) (lf 138552290541646) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315726385) (lf 8707800026287440527368) (lf 7315726385) (lf 7315726385))) (node (node (lf 87420906365067) (lf 878304194132918326) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288703017) (lf 1135006070465789980) (lf 3288703017) (lf 3288703017)) (node (lf 123709085556937) (lf 8265096208204882935862) (lf 123709085556937) (lf 123709085556937)) (node (lf 3227907) (lf 1062937482520002574) (lf 3227907) (lf 3227907))) (node (node (lf 46731190542357) (lf 9297843639466133225488) (lf 46731190542357) (lf 46731190542357)) (node (lf 100067639099544) (lf 7822230222052832739358) (lf 100067639099544) (lf 100067639099544)) (node (lf 9224371956932425629850) (lf 9372081013107238862932) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3391797) (lf 882798996190953514) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597587) (lf 3449251) (lf 1062942978333311018) (lf 1597587)) (node (lf 8191210140627843104918) (lf 1134990677302804504) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5302198343) (lf 7527172396562072010796) (lf 5302198343) (lf 5302198343)) (node (lf 7449976939) (lf 1071972723750453328) (lf 7449976939) (lf 7449976939))) (node (node (lf 7379454317793297612932) (lf 756694358199435294) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11342766217) (lf 7600977376260437671960) (lf 11342766217) (lf 11342766217)) (node (lf 8707854109071898132620) (lf 7822257255745224917044) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727329169461) (lf 666609717644263436) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 26939175854089) (lf 954870335869190202) (lf 26939175854089) (lf 26939175854089)) (node (lf 32439284441139) (lf 109955995140124) (lf 32439284441139) (lf 32439284441139)) (node (lf 102762974726248130400632900) (lf 8265060181606887161914) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3293455) (lf 1071944682177413140) (lf 3293455) (lf 3293455))) (node (node (lf 954862087049461892) (lf 86871082516496) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015911211163) (lf 927828389891932190) (lf 105015911211163) (lf 105015911211163)) (node (lf 16980353237) (lf 950357387305697292) (lf 16980353237) (lf 16980353237)) (node (lf 3506497) (lf 1062947379332612146) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221568645) (lf 3539327) (lf 7674701316454277955634) (lf 13221568645)) (node (lf 352291) (lf 6641602569237720039448) (lf 352291) (lf 352291)) (node (lf 99135164195684672269221896) (lf 112162400469046) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315693645) (lf 738678308946083848) (lf 7315693645) (lf 7315693645))) (node (node (lf 7453250302387237781643) (lf 13087604776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1053944578863022218) (lf 86865713807388) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131405532684431) (lf 7822338320538517733428) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980598971) (lf 8707601870102859120652) (lf 16980598971) (lf 16980598971))) (node (node (lf 114908697059465) (lf 116561319460928) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987412517) (lf 1135019264605519900) (lf 64324987412517) (lf 64324987412517)) (node (lf 581655) (lf 927853678659469376) (lf 581655) (lf 581655)) (node (lf 3375389) (lf 8781442893991406600212) (lf 3375389) (lf 3375389))) (node (node (lf 12282159239) (lf 102264245534736) (lf 12282159239) (lf 12282159239)) (node (lf 69823350956091) (lf 9372080983420424912926) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401457315920) (lf 116008409694228) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457357) (lf 6494001601647080685604) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11208351879) (lf 878288798956634136) (lf 1062963868517335120) (lf 11208351879)) (node (lf 125906229436549) (lf 123155503644696) (lf 125906229436549) (lf 125906229436549)) (node (lf 13893214411) (lf 13825065024) (lf 13893214411) (lf 13893214411)) (node (lf 8523735143) (lf 6567788562548890320904) (lf 8523735143) (lf 8523735143))) (node (node (lf 95117487743109) (lf 14227767331) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119232770189) (lf 11543085084) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465169) (lf 9297996782744185028662) (lf 5436465169) (lf 5436465169)) (node (lf 16980484317) (lf 792710508016173068) (lf 16980484317) (lf 16980484317))) (node (node (lf 7674638247921714299016) (lf 1144030862041055267) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12819292339) (lf 7527028273677414498334) (lf 12819292339) (lf 12819292339)) (node (lf 680011) (lf 9371864833728054919240) (lf 680011) (lf 680011)) (node (lf 3309861) (lf 792723705108496420) (lf 3309861) (lf 3309861))) (node (node (lf 1269787) (lf 8264961079325340647440) (lf 1269787) (lf 1269787)) (node (lf 139650796044446) (lf 9297969753449839362088) (lf 139650796044446) (lf 139650796044446)) (node (lf 1990891) (lf 1004396186398179364) (lf 1990891) (lf 1990891)) (node (lf 3391835) (lf 7010564478907416199204) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342701) (lf 8707800042780114944038) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 711652306021744664) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 98967589650476) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 1071972721200316458) (lf 1892455) (lf 1892455))) (node (node (lf 92918464454791) (lf 112155286593564) (lf 92918464454791) (lf 92918464454791)) (node (lf 26940786663433) (lf 9371783742546483036184) (lf 26940786663433) (lf 26940786663433)) (node (lf 112713566560397) (lf 139652204838996) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657385143260479536) (lf 1062924286635638792) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 113810124955787) (lf 918841538581725238) (lf 113810124955787) (lf 113810124955787)) (node (lf 35737416572945) (lf 918834384642424860) (lf 35737416572945) (lf 35737416572945)) (node (lf 1008921229322191048) (lf 9371954895824997842998) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3318163) (lf 7674638246268285353998) (lf 3318163) (lf 3318163))) (node (node (lf 83418980840614172431630340) (lf 9663905808) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11585104751532957909018) (lf 819741997895434270) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8389402717) (lf 950349690455752712) (lf 8389402717) (lf 8389402717)) (node (lf 3506487) (lf 93469226729514) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1409359877) (lf 3391869) (lf 7674701315354766327856) (lf 1409359877)) (node (lf 88521357598865) (lf 6862900447727854010392) (lf 88521357598865) (lf 88521357598865)) (node (lf 13893181639) (lf 9371954890327439704108) (lf 13893181639) (lf 13893181639)) (node (lf 16846266603) (lf 5239505895649074839560) (lf 16846266603) (lf 16846266603))) (node (node (lf 1006739467) (lf 878301993499017246) (lf 1006739467) (lf 1006739467)) (node (lf 11879653513) (lf 9298086838244058185752) (lf 11879653513) (lf 11879653513)) (node (lf 100949364644900102929465414) (lf 900818886352961588) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13724936101521842143284) (lf 765699906978791436) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 44531361882121) (lf 1135014320964337722) (lf 44531361882121) (lf 44531361882121)) (node (lf 92487031319405306755432466) (lf 123151745286172) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 120960574963908) (lf 8265096210403906191418) (lf 120960574963908) (lf 120960574963908)) (node (lf 3457297) (lf 7010501419716539875348) (lf 3457297) (lf 3457297))) (node (node (lf 2080579607) (lf 711647910256951312) (lf 2080579607) (lf 2080579607)) (node (lf 16980074677) (lf 1144001175226941470) (lf 16980074677) (lf 16980074677)) (node (lf 778319) (lf 116007872921612) (lf 778319) (lf 778319)) (node (lf 3195205) (lf 1062953976402378814) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074183301) (lf 79169333723152) (lf 8707746006181656166450) (lf 11074183301)) (node (lf 1400995) (lf 7600833261072361553944) (lf 1400995) (lf 1400995)) (node (lf 114912455614661) (lf 138550679928886) (lf 114912455614661) (lf 114912455614661)) (node (lf 68726792233005) (lf 801728703729385480) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 24740957921293) (lf 1144008874291871788) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926672416811) (lf 954849988058529820) (lf 59926672416811) (lf 59926672416811)) (node (lf 8781650092566125265038) (lf 9298086853637220974644) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846315707) (lf 6494019602851450667020) (lf 16846315707) (lf 16846315707))) (node (node (lf 88520417976457) (lf 139648916504640) (lf 88520417976457) (lf 88520417976457)) (node (lf 1482931) (lf 1135020364117164060) (lf 1482931) (lf 1482931)) (node (lf 1728663) (lf 954876376337989696) (lf 1728663) (lf 1728663)) (node (lf 3490077) (lf 8707664924895688933396) (lf 3490077) (lf 3490077))) (node (node (lf 10330573011789929414664) (lf 116557896908816) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638576148511) (lf 102265856147496) (lf 34638576148511) (lf 34638576148511)) (node (lf 1013431976714698912) (lf 116009886548010) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3440975) (lf 6494019616045590200356) (lf 3440975) (lf 3440975)))) (node (node (node (lf 7305658333200028598407) (lf 83567380529176) (lf 1071986461069115496) (lf 7305658333200028598407)) (node (lf 8412526037914533249156) (lf 7527082313574408159256) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8634004080183119200394) (lf 17046683712) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1144045712696983758) (lf 7674611221371986198536) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 774698310208405636) (lf 15033172035) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390243469) (lf 12214255644) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395921) (lf 927841584031465526) (lf 53331750395921) (lf 53331750395921)) (node (lf 14093884496544365527102) (lf 8707800028486463782924) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3422724115) (lf 1135030264486920288) (lf 3422724115) (lf 3422724115)) (node (lf 12282290327) (lf 9371720695450234617886) (lf 12282290327) (lf 12282290327)) (node (lf 1007643) (lf 9371954905720602493000) (lf 1007643) (lf 1007643)) (node (lf 3309863) (lf 936838893184614436) (lf 3309863) (lf 3309863))) (node (node (lf 3959660571) (lf 9371783738148436525072) (lf 3959660571) (lf 3959660571)) (node (lf 175926223028272) (lf 837761893963087912) (lf 175926223028272) (lf 175926223028272)) (node (lf 8929278100447367282850) (lf 1004400584444756004) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375457) (lf 7674701308757696561188) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335429) (lf 3441009) (lf 792726999885283370) (lf 1335429)) (node (lf 10551960982613777367054) (lf 819738698689249304) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 125908377247941) (lf 116559775957036) (lf 125908377247941) (lf 125908377247941)) (node (lf 6912794663) (lf 950367285326413872) (lf 6912794663) (lf 6912794663))) (node (node (lf 110510650499205) (lf 116561319460892) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727649128485) (lf 954846689523925016) (lf 57727649128485) (lf 57727649128485)) (node (lf 130306960662733) (lf 6863008549512073887796) (lf 130306960662733) (lf 130306960662733)) (node (lf 1990771) (lf 8707502790911056789516) (lf 1990771) (lf 1990771))) (node (node (lf 927820697673220230) (lf 1135014320695902262) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 97318390276241) (lf 1135007169977434140) (lf 97318390276241) (lf 97318390276241)) (node (lf 696403) (lf 927843783054721082) (lf 696403) (lf 696403)) (node (lf 3178761) (lf 747685509006147604) (lf 3178761) (lf 3178761))) (node (node (lf 117110136283283) (lf 79169132396560) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819325107) (lf 8264961087021922041886) (lf 12819325107) (lf 12819325107)) (node (lf 6241820701) (lf 116007604387848) (lf 6241820701) (lf 6241820701)) (node (lf 3522875) (lf 936845490254381104) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483134469) (lf 3506557) (lf 8707800048277673082928) (lf 2483134469)) (node (lf 88521290481808) (lf 9297870665461944008728) (lf 88521290481808) (lf 88521290481808)) (node (lf 13893165191) (lf 112162266251316) (lf 13893165191) (lf 13893165191)) (node (lf 16040943819) (lf 7674476113383164837896) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597722763) (lf 918841536971112478) (lf 9597722763) (lf 9597722763)) (node (lf 10994736881380184383522) (lf 9298167903037351002136) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 100949364644899552838074382) (lf 1008905279020466228) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056315) (lf 936836692819181580) (lf 2056315) (lf 2056315))) (node (node (lf 10035389090457605750792) (lf 109962102112320) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 133603213631667) (lf 927851479636181020) (lf 133603213631667) (lf 133603213631667)) (node (lf 729171) (lf 9371954898024021098554) (lf 729171) (lf 729171)) (node (lf 3227925) (lf 8707610881700160389140) (lf 3227925) (lf 3227925))) (node (node (lf 10268893331) (lf 9297870661063897497616) (lf 10268893331) (lf 10268893331)) (node (lf 138550948823212) (lf 9371864810638310735902) (lf 138550948823212) (lf 138550948823212)) (node (lf 1827023) (lf 116009215361044) (lf 1827023) (lf 1827023)) (node (lf 3342661) (lf 114359947558992) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1006706695) (lf 13087408144) (lf 8707746012778725933118) (lf 1006706695)) (node (lf 88255274414894044227608610) (lf 98966247473176) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 936859236700815496) (lf 112162668904506) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104127393965) (lf 1071944681372106760) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 80999653353768227677749252) (lf 12214362166) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 11274616860) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412365) (lf 9298167918430513791028) (lf 53331750412365) (lf 53331750412365)) (node (lf 1711436586065756268) (lf 765688909446594572) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 114909770817677) (lf 1144024264971190307) (lf 114909770817677) (lf 114909770817677)) (node (lf 1482917) (lf 1144030862041055260) (lf 1482917) (lf 1482917)) (node (lf 5973385289) (lf 1008922871206674496) (lf 5973385289) (lf 5973385289)) (node (lf 3440927) (lf 936830093333495828) (lf 3440927) (lf 3440927))) (node (node (lf 10268893333) (lf 6715425569931664982032) (lf 10268893333) (lf 10268893333)) (node (lf 11732696719070832541726) (lf 113260972589096) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1925349) (lf 122608298491966) (lf 1925349) (lf 1925349)) (node (lf 3391829) (lf 8707628904894762926116) (lf 3391829) (lf 3391829)))) (node (node (node (lf 40133852209159) (lf 1008913529116033048) (lf 40133852209159) (lf 40133852209159)) (node (lf 10847144904496058220550) (lf 819738699360550936) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 59928820162629) (lf 139651399532616) (lf 59928820162629) (lf 59928820162629)) (node (lf 139654017630414) (lf 8707655911099364409352) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 918828891447050372) (lf 17046986878) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130304007577741) (lf 13825064988) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436416017) (lf 1144014369366474806) (lf 5436416017) (lf 5436416017)) (node (lf 1148555359906676926) (lf 76973599424524) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12013723795) (lf 684626310076760080) (lf 12013723795) (lf 12013723795)) (node (lf 1499317) (lf 10603724830) (lf 1499317) (lf 1499317)) (node (lf 1810635) (lf 9298167931624653324364) (lf 1810635) (lf 1810635)) (node (lf 3244331) (lf 765703206855852070) (lf 3244331) (lf 3244331))) (node (node (lf 10671579283) (lf 1008885487811166224) (lf 10671579283) (lf 10671579283)) (node (lf 565315) (lf 918826688061112360) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 1062972118612672548) (lf 7047258181) (lf 7047258181)) (node (lf 3490145) (lf 936838889426518052) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597575) (lf 3178869) (lf 8707746001783609655338) (lf 1597575)) (node (lf 88521357582479) (lf 918817891967795224) (lf 88521357582479) (lf 88521357582479)) (node (lf 8412634141899923931268) (lf 8264952087519248678956) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274537) (lf 950363986925699122) (lf 7047274537) (lf 7047274537))) (node (node (lf 110512261243017) (lf 138546787147804) (lf 110512261243017) (lf 110512261243017)) (node (lf 11342766245) (lf 7822320290746845429784) (lf 11342766245) (lf 11342766245)) (node (lf 130306960629901) (lf 8264961099116549947444) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727329415253) (lf 6272559594774731063308) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1187857) (lf 102259078201402) (lf 1187857) (lf 1187857)) (node (lf 11879678096) (lf 954865381221548060) (lf 11879678096) (lf 11879678096)) (node (lf 1990867) (lf 1144016568389730362) (lf 1990867) (lf 1990867)) (node (lf 3195149) (lf 855771900063236116) (lf 3195149) (lf 3195149))) (node (node (lf 810731505810817156) (lf 1008885487810871312) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12550824091) (lf 9297996769550045495326) (lf 12550824091) (lf 12550824091)) (node (lf 15101305045) (lf 116009215295500) (lf 15101305045) (lf 15101305045)) (node (lf 3375425) (lf 96767761612848) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630814725) (lf 3408255) (lf 1071953475720249392) (lf 4630814725)) (node (lf 1008894837821472912) (lf 7822176175558769311768) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 57729796874309) (lf 139650057355316) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 7674485120582419595272) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 1008913529518686238) (lf 11476787339) (lf 11476787339)) (node (lf 837764100167843978) (lf 10603446300) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 131405666967695) (lf 7822320306140008218676) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523833403) (lf 6272631652368769122316) (lf 8523833403) (lf 8523833403))) (node (node (lf 97316511015053) (lf 112163272884288) (lf 97316511015053) (lf 97316511015053)) (node (lf 8929043885775664726162) (lf 1144024264971190300) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 974931) (lf 954873077803057216) (lf 974931) (lf 974931)) (node (lf 3408153) (lf 6567833605142233874452) (lf 3408153) (lf 3408153))) (node (node (lf 10671546515) (lf 94567664025616) (lf 10671546515) (lf 10671546515)) (node (lf 16912908460) (lf 9298113863140357341214) (lf 16912908460) (lf 16912908460)) (node (lf 12986944728738600517712) (lf 950352989795991572) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3539273) (lf 129753110380648) (lf 3539273) (lf 3539273)))) (node (node (node (lf 10134560903) (lf 1008913528579162128) (lf 104461390118974) (lf 10134560903)) (node (lf 99517413531813) (lf 109961363914776) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663051) (lf 138550948364346) (lf 1663051) (lf 1663051)) (node (lf 9298226494919463764140) (lf 6567779555349635563528) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 81000834017453136196747268) (lf 1597504) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11068532859376786292772) (lf 927833887449874460) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436465225) (lf 7379535399074901999670) (lf 5436465225) (lf 5436465225)) (node (lf 2072827) (lf 7231916387398939181068) (lf 2072827) (lf 2072827))) (node (node (lf 114910844559497) (lf 1135019269370642508) (lf 114910844559497) (lf 114910844559497)) (node (lf 1499191) (lf 92369580261406) (lf 1499191) (lf 1499191)) (node (lf 5973286937) (lf 1144037459110920256) (lf 5973286937) (lf 5973286937)) (node (lf 3178789) (lf 1062930883168501780) (lf 3178789) (lf 3178789))) (node (node (lf 10805780629) (lf 9371756716550672252944) (lf 10805780629) (lf 10805780629)) (node (lf 140200551833759) (lf 139649252048936) (lf 140200551833759) (lf 140200551833759)) (node (lf 1925351) (lf 129757338665068) (lf 1925351) (lf 1925351)) (node (lf 3539285) (lf 7674638258362913259556) (lf 3539285) (lf 3539285)))) (node (node (node (lf 40134926016521) (lf 286748) (lf 40134926016521) (lf 40134926016521)) (node (lf 1035927981128999074) (lf 9297978751853001097240) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 100344827939109294114947140) (lf 138552156323916) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449944145) (lf 7674701293364533772296) (lf 7449944145) (lf 7449944145))) (node (node (lf 43432789794827) (lf 1008913530995081268) (lf 43432789794827) (lf 43432789794827)) (node (lf 15906218125) (lf 17046683676) (lf 15906218125) (lf 15906218125)) (node (lf 114912858316945) (lf 9298077847537477845046) (lf 114912858316945) (lf 114912858316945)) (node (lf 17047716064) (lf 747685508603494414) (lf 17047716064) (lf 17047716064))) (node (node (lf 15944596496403) (lf 6862873421732043227152) (lf 15944596496403) (lf 15944596496403)) (node (lf 12148088985) (lf 123155906297886) (lf 12148088985) (lf 12148088985)) (node (lf 2056403) (lf 9298167932724164952142) (lf 2056403) (lf 2056403)) (node (lf 3162419) (lf 91270203375654) (lf 3162419) (lf 3162419))) (node (node (lf 12550627467) (lf 7822320286348798918672) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 1144006672785080360) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 1062965521677123622) (lf 7315693605) (lf 7315693605)) (node (lf 3195235) (lf 6494019617145101828134) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 90119) (lf 3309929) (lf 801732000116785190) (lf 90119)) (node (lf 1279072873654468620) (lf 9298086833846011674640) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 97926681079912863791333380) (lf 8265096200508301541416) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 116009886089258) (lf 15906676901) (lf 15906676901))) (node (node (lf 79791760605869320014209030) (lf 107214597963804) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26940786663461) (lf 7822257240352062128152) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323595) (lf 139651802185806) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315529777) (lf 8781587002582412951560) (lf 7315529777) (lf 7315529777))) (node (node (lf 87420906365063) (lf 100066497396790) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416605713) (lf 1144013269854748700) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912724066449) (lf 9298113876334496874550) (lf 114912724066449) (lf 114912724066449)) (node (lf 3252619) (lf 1071944681774759950) (lf 3252619) (lf 3252619))) (node (node (lf 46732801155093) (lf 9371630615761105649680) (lf 46732801155093) (lf 46732801155093)) (node (lf 1531963) (lf 8264952079822667284510) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 9372081019704308629600) (lf 1810525) (lf 1810525)) (node (lf 3359031) (lf 936842191719497770) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7010564485504485965872) (lf 7158066364012550996100)) (node (lf 8191210140627843104910) (lf 1143997876691763224) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4899528711) (lf 7822320301741961707564) (lf 4899528711) (lf 4899528711)) (node (lf 7315742763) (lf 129756532932712) (lf 7315742763) (lf 7315742763))) (node (node (lf 7379454317793767399558) (lf 13087522846) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879653541) (lf 8265060162915189489688) (lf 11879653541) (lf 11879653541)) (node (lf 8707854107422429315212) (lf 8264979113515059462196) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13724936101522781798452) (lf 8707529812508821061644) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 44531361898505) (lf 1008908577555300387) (lf 44531361898505) (lf 44531361898505)) (node (lf 63225610018867) (lf 112155286831132) (lf 63225610018867) (lf 63225610018867)) (node (lf 102762089264516544363790356) (lf 9298077849736501100602) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3375377) (lf 87970863284244) (lf 3375377) (lf 3375377))) (node (node (lf 954862087250813060) (lf 6641539514444890226704) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 138001528610987) (lf 954849988058808350) (lf 138001528610987) (lf 138001528610987)) (node (lf 16980353229) (lf 950367282910494732) (lf 16980353229) (lf 16980353229)) (node (lf 3522881) (lf 97867273240626) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000375941) (lf 1597475) (lf 855781792715096114) (lf 10000375941)) (node (lf 417827) (lf 6715389545532692463640) (lf 417827) (lf 417827)) (node (lf 99135754491495030974873608) (lf 113261912113206) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 8389501005) (lf 747685508200841224) (lf 8389501005) (lf 8389501005))) (node (node (lf 1155085) (lf 1008913530189774888) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 900806791724777500) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297862) (lf 8265060178308352278580) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114816755) (lf 6272640659568023879692) (lf 17114816755) (lf 17114816755))) (node (node (lf 97317584773263) (lf 123158389325888) (lf 97317584773263) (lf 97317584773263)) (node (lf 64324987412501) (lf 1144026463994478620) (lf 64324987412501) (lf 64324987412501)) (node (lf 974871) (lf 1008918473160097856) (lf 974871) (lf 974871)) (node (lf 3391773) (lf 792714906062684180) (lf 3391773) (lf 3391773))) (node (node (lf 6715326495144419672198) (lf 9664200720) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738356211743) (lf 94569274638376) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101305041) (lf 1062965520469164052) (lf 15101305041) (lf 15101305041)) (node (lf 3490125) (lf 6567788577942053109796) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13355835527) (lf 13087473688) (lf 1071971067906293840) (lf 13355835527)) (node (lf 6641602578041397330052) (lf 138548666662936) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15772262603) (lf 14227767360) (lf 15772262603) (lf 15772262603)) (node (lf 8523735119) (lf 7674593206973476683784) (lf 8523735119) (lf 8523735119))) (node (node (lf 112709673787525) (lf 14227767363) (lf 112709673787525) (lf 112709673787525)) (node (lf 11611234445) (lf 819749693805658140) (lf 11611234445) (lf 11611234445)) (node (lf 53331750395977) (lf 9371783759039157452854) (lf 53331750395977) (lf 53331750395977)) (node (lf 2089087) (lf 801717706465624076) (lf 2089087) (lf 2089087))) (node (node (lf 7674638256168252850316) (lf 1144030862041055299) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12282388647) (lf 8264898036627138740254) (lf 12282388647) (lf 12282388647)) (node (lf 679963) (lf 9298086864632337252424) (lf 679963) (lf 679963)) (node (lf 3326245) (lf 801730904363253796) (lf 3326245) (lf 3326245))) (node (node (lf 2080612379) (lf 9297978747454954586128) (lf 2080612379) (lf 2080612379)) (node (lf 175926223028272) (lf 9371756729744811786280) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925315) (lf 950356289404665892) (lf 1925315) (lf 1925315)) (node (lf 3490139) (lf 7674647265562168016932) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1062940779310055462) (lf 1106053)) (node (lf 10551960965571011592206) (lf 756688302966538264) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 112713432342661) (lf 100067101294636) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274535) (lf 116009886187562) (lf 7047274535) (lf 7047274535))) (node (node (lf 110510650499207) (lf 112155286855708) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727649128487) (lf 900803493190172696) (lf 57727649128487) (lf 57727649128487)) (node (lf 130305886871693) (lf 138553498501216) (lf 130305886871693) (lf 130305886871693)) (node (lf 1657385143260282928) (lf 720654015100207116) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 113810124955783) (lf 954870335600754742) (lf 113810124955783) (lf 113810124955783)) (node (lf 4362477609) (lf 927841584031383580) (lf 4362477609) (lf 4362477609)) (node (lf 1008921229322190992) (lf 9372080996614564446262) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3326211) (lf 8707800029585975410702) (lf 3326211) (lf 3326211))) (node (node (lf 83418980840616371454885892) (lf 810727101253779472) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11585104751532957843482) (lf 7379517371482252951582) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510321693) (lf 950352988990685192) (lf 6510321693) (lf 6510321693)) (node (lf 3522871) (lf 801737501433020464) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 855780694008774704) (lf 2483101701)) (node (lf 123705863954585) (lf 711652308303462424) (lf 123705863954585) (lf 123705863954585)) (node (lf 15503794375) (lf 100067638165556) (lf 15503794375) (lf 15503794375)) (node (lf 15906726091) (lf 720652915320127496) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885787659) (lf 878304192522305566) (lf 2885787659) (lf 2885787659)) (node (lf 792726454291169416) (lf 8265096191712208519192) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 100948774286038799349235726) (lf 918833285130879028) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8523800691) (lf 792721504743063564) (lf 8523800691) (lf 8523800691))) (node (node (lf 44533509398541) (lf 1144016568389681187) (lf 44533509398541) (lf 44533509398541)) (node (lf 102816619602099) (lf 138546787123228) (lf 102816619602099) (lf 102816619602099)) (node (lf 990909030104334484) (lf 9298113878533520130106) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3490065) (lf 7231862348601457147924) (lf 3490065) (lf 3490065))) (node (node (lf 1677910023) (lf 7379409277394614468624) (lf 1677910023) (lf 1677910023)) (node (lf 16980074669) (lf 9371846796239801221150) (lf 16980074669) (lf 16980074669)) (node (lf 1040479) (lf 116009215311886) (lf 1040479) (lf 1040479)) (node (lf 3227973) (lf 104464343007294) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221666949) (lf 107212047613968) (lf 936846586813218866) (lf 13221666949)) (node (lf 1466531) (lf 7822194189957278826520) (lf 1466531) (lf 1466531)) (node (lf 114912455614601) (lf 139650191573046) (lf 114912455614601) (lf 114912455614601)) (node (lf 110016824868412175078228012) (lf 936836692550746120) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 42333143965709) (lf 13087703092) (lf 42333143965709) (lf 42333143965709)) (node (lf 24741897609229) (lf 1008893184392282140) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092016033906830) (lf 8265096207105371308084) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846250171) (lf 6567806579146423091212) (lf 16846250171) (lf 16846250171))) (node (node (lf 97316510998665) (lf 139651063988288) (lf 97316510998665) (lf 97316510998665)) (node (lf 12148170917) (lf 1144027563506122780) (lf 12148170917) (lf 12148170917)) (node (lf 1630359) (lf 1008919572671742016) (lf 1630359) (lf 1630359)) (node (lf 3522845) (lf 855765300040679444) (lf 3522845) (lf 3522845))) (node (node (lf 1261056275853262868) (lf 123154966773776) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 69823216705591) (lf 11274813480) (lf 69823216705591) (lf 69823216705591)) (node (lf 876647) (lf 116010289201200) (lf 876647) (lf 876647)) (node (lf 3457359) (lf 6567806592340562624548) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1122313) (lf 107212584779800) (lf 129750157590632) (lf 1122313)) (node (lf 8412526040113556504708) (lf 7822230218754297856024) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679437) (lf 112163608428616) (lf 1679437) (lf 1679437)) (node (lf 139654017663206) (lf 8707628889501600137224) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 918813498284261508) (lf 15033983072) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130304007577765) (lf 12482723868) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436448785) (lf 954863182198341686) (lf 5436448785) (lf 5436448785)) (node (lf 14093884494345342271550) (lf 8781587004781436207116) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10134659219) (lf 1144037461594194016) (lf 10134659219) (lf 10134659219)) (node (lf 855784546461073558) (lf 98966650126366) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 104576584825608356753915930) (lf 9372081006510169096264) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3326247) (lf 90170691747876) (lf 3326247) (lf 3326247))) (node (node (lf 2080595987) (lf 900799095143661584) (lf 2080595987) (lf 2080595987)) (node (lf 175926223028272) (lf 8264979106917989695528) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 950363985986175012) (lf 1876069) (lf 1876069)) (node (lf 3408225) (lf 855774096939008036) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 8707655929791062081578) (lf 1597573)) (node (lf 86441664369572064459407374) (lf 837753097467166744) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 117111747289221) (lf 123156845821996) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911047) (lf 1062965522348212272) (lf 16040911047) (lf 16040911047))) (node (node (lf 92919001391241) (lf 123158389325852) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727112224777) (lf 1008889885857677336) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306960629957) (lf 819754092523339828) (lf 130306960629957) (lf 130306960629957)) (node (lf 7852679219) (lf 8781289767206029213708) (lf 7852679219) (lf 7852679219))) (node (node (lf 927828394321764490) (lf 1144021519950659638) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 97318323159184) (lf 1144014369366392860) (lf 97318323159184) (lf 97318323159184)) (node (lf 680003) (lf 954865381221597242) (lf 680003) (lf 680003)) (node (lf 3211529) (lf 765699907515662356) (lf 3211529) (lf 3211529))) (node (node (lf 117108257235077) (lf 900799095143366672) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819325099) (lf 9371765731446508404766) (lf 12819325099) (lf 12819325099)) (node (lf 8389369933) (lf 1062965519663857672) (lf 8389369933) (lf 8389369933)) (node (lf 3162431) (lf 96767761514544) (lf 3162431) (lf 3162431)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 8781587024572645507120) (lf 4630618117)) (node (lf 1008894837821472912) (lf 9371657641756916432920) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15503777927) (lf 116560312827956) (lf 15503777927) (lf 15503777927)) (node (lf 16040943787) (lf 8707493781512778776584) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403029131) (lf 954849988058570782) (lf 10403029131) (lf 10403029131)) (node (lf 10994736873683535806474) (lf 9371954879332323426328) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 131405666967755) (lf 1135006070465888308) (lf 131405666967755) (lf 131405666967755)) (node (lf 8523849851) (lf 87970326315020) (lf 8523849851) (lf 8523849851))) (node (node (lf 10035389090457605734408) (lf 109964249595968) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 133603213598867) (lf 954873077803057180) (lf 133603213598867) (lf 133603213598867)) (node (lf 729159) (lf 9372080998813587701818) (lf 729159) (lf 729159)) (node (lf 3277077) (lf 6494019607249497178132) (lf 3277077) (lf 3277077))) (node (node (lf 10671562903) (lf 9371657637358869921808) (lf 10671562903) (lf 10671562903)) (node (lf 16912957620) (lf 8265069173412979130398) (lf 16912957620) (lf 16912957620)) (node (lf 2089183) (lf 122606285127700) (lf 2089183) (lf 2089183)) (node (lf 3211591) (lf 1062963872007028816) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617319431) (lf 878301992559493136) (lf 936853183077679166) (lf 2617319431)) (node (lf 88255274378863047984037892) (lf 100065759117336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 110514207752328) (lf 113262180548666) (lf 110514207752328) (lf 110514207752328)) (node (lf 1135037413930598604) (lf 87970057977864) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 81000833945388945089052676) (lf 13087719478) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926672416805) (lf 837761893560287260) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436465229) (lf 9371954894725486215220) (lf 5436465229) (lf 5436465229)) (node (lf 1711436586065756252) (lf 8707628891700623392780) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 114910844559501) (lf 1144024264971190339) (lf 114910844559501) (lf 114910844559501)) (node (lf 1482901) (lf 1135030259721961500) (lf 1482901) (lf 1482901)) (node (lf 5973385241) (lf 1135023662652096576) (lf 5973385241) (lf 5973385241)) (node (lf 3473695) (lf 8707800032884510294036) (lf 3473695) (lf 3473695))) (node (node (lf 10805780631) (lf 6862999522521609830416) (lf 10805780631) (lf 10805780631)) (node (lf 105015911309471) (lf 116559507521576) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990885) (lf 116011631378500) (lf 1990885) (lf 1990885)) (node (lf 3424597) (lf 765702104391434276) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13745036271621) (lf 1135014318682636312) (lf 13745036271621) (lf 13745036271621)) (node (lf 88859811120682653817520134) (lf 7527091320773662916632) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388872717) (lf 113263388508236) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976937) (lf 7674647250169005228040) (lf 7449976937) (lf 7449976937))) (node (node (lf 918828891648401540) (lf 17047249022) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11611185293) (lf 14227767324) (lf 11611185293) (lf 11611185293)) (node (lf 6510223377) (lf 9298059833138968330294) (lf 6510223377) (lf 6510223377)) (node (lf 2089213) (lf 1062926485658894348) (lf 2089213) (lf 2089213))) (node (node (lf 12013756563) (lf 5829855753602429288464) (lf 12013756563) (lf 12013756563)) (node (lf 12282306713) (lf 109961766567966) (lf 12282306713) (lf 12282306713)) (node (lf 2056413) (lf 9371954907919625748556) (lf 2056413) (lf 2056413)) (node (lf 3309867) (lf 792724804620124198) (lf 3309867) (lf 3309867))) (node (node (lf 10671579275) (lf 1134986279256588304) (lf 10671579275) (lf 10671579275)) (node (lf 581699) (lf 954855485616947240) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 116009483534372) (lf 7047258149) (lf 7047258149)) (node (lf 3514795) (lf 8707800041680603316260) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204363) (lf 3277173) (lf 8707800044979138199594) (lf 1204363)) (node (lf 87421577519247) (lf 927825091356753944) (lf 87421577519247) (lf 87421577519247)) (node (lf 8412670170696942895236) (lf 9371756731943835041836) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258185) (lf 1062965522482430002) (lf 7047258185) (lf 7047258185))) (node (node (lf 6198790635083801870468) (lf 138551552344092) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 92919941079177) (lf 8265042148516679974936) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707854109071898132676) (lf 9297978767246163886132) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727329415221) (lf 6493920523659648335884) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9346855575561) (lf 107214866481210) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879645328) (lf 1008908577555300380) (lf 11879645328) (lf 11879645328)) (node (lf 1728659) (lf 8265042167208377647162) (lf 1728659) (lf 1728659)) (node (lf 3244301) (lf 936836693356052500) (lf 3244301) (lf 3244301))) (node (node (lf 954846693886673028) (lf 1134986279256293392) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16845856947) (lf 9371783745845017919518) (lf 16845856947) (lf 16845856947)) (node (lf 15101305037) (lf 950349690724188172) (lf 15101305037) (lf 15101305037)) (node (lf 3408193) (lf 855781796473192498) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9463472261) (lf 3441023) (lf 96764808724528) (lf 9463472261)) (node (lf 123156108083344) (lf 9297915701458217795608) (lf 123156108083344) (lf 123156108083344)) (node (lf 57729259970569) (lf 102266795671606) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389501035) (lf 720657313366704136) (lf 8389501035) (lf 8389501035))) (node (node (lf 13624270987) (lf 1134996726899245086) (lf 13624270987) (lf 13624270987)) (node (lf 1053944578930204834) (lf 810734797835190300) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 131405532717255) (lf 8265042163909842763828) (lf 131405532717255) (lf 131405532717255)) (node (lf 17114833147) (lf 6493992581253686394892) (lf 17114833147) (lf 17114833147))) (node (node (lf 114908697059469) (lf 113254932676643) (lf 114908697059469) (lf 114908697059469)) (node (lf 8929061900174174208146) (lf 927853678659469340) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 679959) (lf 1008916274136809536) (lf 679959) (lf 679959)) (node (lf 3424537) (lf 7674638249566820237332) (lf 3424537) (lf 3424537))) (node (node (lf 12282159251) (lf 6715389541134645952528) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 9371900839435329765406) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 950356288330924052) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244363) (lf 130852622024808) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208302727) (lf 1135014318145765392) (lf 1062953973449588798) (lf 11208302727)) (node (lf 95119098552453) (lf 112160387203096) (lf 95119098552453) (lf 95119098552453)) (node (lf 5302231115) (lf 139650460008506) (lf 5302231115) (lf 5302231115)) (node (lf 1135037413527748780) (lf 7674584199774221926408) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 81000834017453136398098436) (lf 13423370312) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11879686315) (lf 954855485616750620) (lf 11879686315) (lf 11879686315)) (node (lf 44535523123217) (lf 7527109351664846848054) (lf 44535523123217) (lf 44535523123217)) (node (lf 16980599021) (lf 7674638245168773726220) (lf 16980599021) (lf 16980599021))) (node (node (lf 114910844690577) (lf 1144026468625399884) (lf 114910844690577) (lf 114910844690577)) (node (lf 34638307680295) (lf 6715371534432717832222) (lf 34638307680295) (lf 34638307680295)) (node (lf 761931) (lf 1144052852273938496) (lf 761931) (lf 761931)) (node (lf 3195173) (lf 1062930883705405460) (lf 3195173) (lf 3195173))) (node (node (lf 10268876937) (lf 6863008529720864587792) (lf 10268876937) (lf 10268876937)) (node (lf 105015844192414) (lf 7527082322370501181480) (lf 105015844192414) (lf 105015844192414)) (node (lf 1990887) (lf 14161281140) (lf 1990887) (lf 1990887)) (node (lf 3359063) (lf 792723701350400036) (lf 3359063) (lf 3359063)))) (node (node (node (lf 40134926082057) (lf 1335324) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035920284480454790) (lf 9371765728147973521432) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100344237589254090412032012) (lf 139651667968076) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449944113) (lf 8707718961494147710984) (lf 7449944113) (lf 7449944113))) (node (node (lf 43432789794823) (lf 1144013269854748707) (lf 43432789794823) (lf 43432789794823)) (node (lf 8707655931444491223180) (lf 98960341893148) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085573321) (lf 9371864823832450269238) (lf 123709085573321) (lf 123709085573321)) (node (lf 3162371) (lf 792721504877281294) (lf 3162371) (lf 3162371))) (node (node (lf 46731190509587) (lf 684626312492679184) (lf 46731190509587) (lf 46731190509587)) (node (lf 1482921) (lf 138549069316126) (lf 1482921) (lf 1482921)) (node (lf 1728667) (lf 9372081009808703979598) (lf 1728667) (lf 1728667)) (node (lf 3227955) (lf 1062940782262845478) (lf 3227955) (lf 3227955))) (node (node (lf 837756402512576650) (lf 8265042144118633463824) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1663171) (lf 7822320299542938452008) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 950356289807319082) (lf 7852564549) (lf 7852564549)) (node (lf 3228003) (lf 8707628905994274553894) (lf 3228003) (lf 3228003)))))) (node (node (node (node (node (lf 155655) (lf 3342697) (lf 8707664934791293583398) (lf 155655)) (node (lf 10478164980977407000588) (lf 9371954874934276915216) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681115941660810297348) (lf 9298167911833444024360) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 1062965521945559082) (lf 15369543845) (lf 15369543845))) (node (node (lf 79791760605869320014209028) (lf 13086752796) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 22542605918217) (lf 8264979098121896673304) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082829) (lf 123159530176596) (lf 114912724082829) (lf 114912724082829)) (node (lf 7047094321) (lf 936823497069035528) (lf 7047094321) (lf 7047094321))) (node (node (lf 113809185431687) (lf 107214598045750) (lf 113809185431687) (lf 113809185431687)) (node (lf 4362477613) (lf 837769590141796380) (lf 4362477613) (lf 4362477613)) (node (lf 123709085556881) (lf 9371900852629469298742) (lf 123709085556881) (lf 123709085556881)) (node (lf 3285391) (lf 87970460631054) (lf 3285391) (lf 3285391))) (node (node (lf 46731190509573) (lf 711647907975233552) (lf 46731190509573) (lf 46731190509573)) (node (lf 11584834533905444192282) (lf 9371756724247253647390) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6510321749) (lf 950336496316022792) (lf 6510321749) (lf 6510321749)) (node (lf 3408183) (lf 93469226631210) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1089541) (lf 3219847) (lf 8707664940288851722288) (lf 1089541)) (node (lf 8191210140627843072142) (lf 86871619387416) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 6912860231) (lf 8265096202707324796972) (lf 6912860231) (lf 6912860231)) (node (lf 7449960491) (lf 14160920680) (lf 7449960491) (lf 7449960491))) (node (node (lf 7379454317793767399556) (lf 878300893987373086) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318121808009) (lf 9298077831044803428376) (lf 97318121808009) (lf 97318121808009)) (node (lf 8707854109071898083468) (lf 9297996781644673400884) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13724904574675183108148) (lf 738678309214519308) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 44533509398543) (lf 1008908577555374138) (lf 44533509398543) (lf 44533509398543)) (node (lf 63225878470707) (lf 113254932676636) (lf 63225878470707) (lf 63225878470707)) (node (lf 102762974726248130400632852) (lf 9371864826031473524794) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3408145) (lf 6272631656766815633428) (lf 3408145) (lf 3408145))) (node (node (lf 1237015) (lf 6715326490739862650896) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 1008893184392560670) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135030266232471756) (lf 116007872823308) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3547567) (lf 936853186835775550) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 878285499884830736) (lf 8707718984583891894322) (lf 11074117765)) (node (lf 1351843) (lf 7379472332187444281368) (lf 1351843) (lf 1351843)) (node (lf 99135754527527676485877768) (lf 116560447045686) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8389500973) (lf 765699906710355976) (lf 8389500973) (lf 8389500973))) (node (node (lf 15944059559947) (lf 1144006675268616232) (lf 15944059559947) (lf 15944059559947)) (node (lf 26941055131685) (lf 918821190502694940) (lf 26941055131685) (lf 26941055131685)) (node (lf 8191291231262545068174) (lf 9298077846437966217268) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114816747) (lf 6494001588452941152268) (lf 17114816747) (lf 17114816747))) (node (node (lf 114909770817679) (lf 138549404860480) (lf 114909770817679) (lf 114909770817679)) (node (lf 64324987297813) (lf 954876376337989660) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038938879508502) (lf 1135019264605519936) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3440925) (lf 7010564470111323176980) (lf 3440925) (lf 3440925))) (node (node (lf 1253401) (lf 109960827043856) (lf 1253401) (lf 1253401)) (node (lf 69823350956087) (lf 98967321215016) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101304993) (lf 116009483894820) (lf 15101304993) (lf 15101304993)) (node (lf 3359055) (lf 7674593222366639472676) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208417415) (lf 878301993096364056) (lf 114356994768976) (lf 11208417415)) (node (lf 8412526040113757855906) (lf 139648178307096) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13758980235) (lf 15033172032) (lf 13758980235) (lf 13758980235)) (node (lf 140203773485263) (lf 747672311913824264) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 112711552868493) (lf 14228676692) (lf 112711552868493) (lf 112711552868493)) (node (lf 15906218155) (lf 918828887084204060) (lf 15906218155) (lf 15906218155)) (node (lf 5436448841) (lf 900819985864589366) (lf 5436448841) (lf 5436448841)) (node (lf 14093884496544902529118) (lf 8707664920497642422284) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7674638256168252833928) (lf 1144030866671910996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282388631) (lf 94568603549726) (lf 12282388631) (lf 12282388631)) (node (lf 1007691) (lf 9371900862525073948744) (lf 1007691) (lf 1007691)) (node (lf 3162407) (lf 855774099891798052) (lf 3162407) (lf 3162407))) (node (node (lf 1946378259) (lf 9371765723749927010320) (lf 1946378259) (lf 1946378259)) (node (lf 175926223028272) (lf 7822239234749645635624) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925283) (lf 1004399484933111844) (lf 1925283) (lf 1925283)) (node (lf 3539291) (lf 801730900605157412) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 6567833617236861780010) (lf 1138821)) (node (lf 10551960982613777399830) (lf 774702701744455704) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125908377215173) (lf 102266124582956) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927751) (lf 950357389721616432) (lf 7449927751) (lf 7449927751))) (node (node (lf 84122371432581) (lf 112163272884252) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727112241161) (lf 918817891968090136) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306155323589) (lf 139653010145376) (lf 130306155323589) (lf 130306155323589)) (node (lf 1657385142991847472) (lf 6493893502061884063756) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 711647915559436422) (lf 1008906383028650038) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3288670225) (lf 954863182198259740) (lf 3288670225) (lf 3288670225)) (node (lf 1008921229322158224) (lf 900822184887844922) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3350935) (lf 8781587005880947834894) (lf 3350935) (lf 3350935))) (node (node (lf 83418980840616371656237060) (lf 819734300642738192) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11585104749883086422042) (lf 7527091324072197799966) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241820749) (lf 950373879711924232) (lf 6241820749) (lf 6241820749)) (node (lf 3359035) (lf 855780696961564720) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630585349) (lf 3441021) (lf 8707746005082144538672) (lf 4630585349)) (node (lf 123705863954577) (lf 7822131139562495524888) (lf 123705863954577) (lf 123705863954577)) (node (lf 13490512007) (lf 102266661453876) (lf 13490512007) (lf 13490512007)) (node (lf 15906726059) (lf 6272523563778688778248) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033271307) (lf 107212987432990) (lf 5033271307) (lf 5033271307)) (node (lf 1400875) (lf 9298113859841822457880) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 927840484519837748) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523800679) (lf 801728703997820940) (lf 8523800679) (lf 8523800679))) (node (node (lf 44533509398537) (lf 1144016568389754938) (lf 44533509398537) (lf 44533509398537)) (node (lf 102816485367955) (lf 139646432968732) (lf 102816485367955) (lf 102816485367955)) (node (lf 120960574963860) (lf 9371900854828492554298) (lf 120960574963860) (lf 120960574963860)) (node (lf 3522833) (lf 7674584206371291693076) (lf 3522833) (lf 3522833))) (node (node (lf 3691192343) (lf 7526983229984559317008) (lf 3691192343) (lf 3691192343)) (node (lf 16980025517) (lf 7600977379558972555294) (lf 16980025517) (lf 16980025517)) (node (lf 778271) (lf 122606285078542) (lf 778271) (lf 778271)) (node (lf 3260741) (lf 1062957274937262148) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221798021) (lf 734173610343907344) (lf 1062947375842918450) (lf 13221798021)) (node (lf 1351717) (lf 8264916047727113371672) (lf 1351717) (lf 1351717)) (node (lf 114912455598217) (lf 12482773050) (lf 114912455598217) (lf 114912455598217)) (node (lf 130307900154029) (lf 87970057879560) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 42334217707533) (lf 12214255651) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926403964965) (lf 1134993975837704220) (lf 59926403964965) (lf 59926403964965)) (node (lf 1712209) (lf 9298113875234985246772) (lf 1712209) (lf 1712209)) (node (lf 9372081034555501134010) (lf 7231889365801174908940) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 114908697043081) (lf 954873085252239432) (lf 114908697043081) (lf 114908697043081)) (node (lf 12148170901) (lf 1008922871206674460) (lf 12148170901) (lf 12148170901)) (node (lf 122059885166742) (lf 1135020364117164096) (lf 122059885166742) (lf 122059885166742)) (node (lf 3359007) (lf 855765300845985812) (lf 3359007) (lf 3359007))) (node (node (lf 1261056275853262856) (lf 138548129792016) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 69823216705567) (lf 109962437656616) (lf 69823216705567) (lf 69823216705567)) (node (lf 106994141370981130044981282) (lf 116010423418930) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3539279) (lf 7231889378995314442276) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13745036271623) (lf 900827138058944536) (lf 13745036271623) (lf 13745036271623)) (node (lf 10846928731713944436742) (lf 9371756720948718764056) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 42336231399437) (lf 116561655005256) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407344877774) (lf 7674638242969750470664) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 7527046280383705464964) (lf 16912769148) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879686285) (lf 524316) (lf 11879686285) (lf 11879686285)) (node (lf 6510223433) (lf 1008906378532094006) (lf 6510223433) (lf 6510223433)) (node (lf 115457101795695841518534718) (lf 936825696092291084) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10403094675) (lf 1144037463741677664) (lf 10403094675) (lf 10403094675)) (node (lf 12282405033) (lf 100066161770526) (lf 12282405033) (lf 12282405033)) (node (lf 1827037) (lf 8265069198701746569292) (lf 1827037) (lf 1827037)) (node (lf 3162411) (lf 1062939682751217700) (lf 3162411) (lf 3162411))) (node (node (lf 2080595979) (lf 918813493921579024) (lf 2080595979) (lf 2080595979)) (node (lf 21475369008) (lf 9297996775047603634216) (lf 21475369008) (lf 21475369008)) (node (lf 7315726437) (lf 116009483436068) (lf 7315726437) (lf 7315726437)) (node (lf 3440993) (lf 7674728330355460833316) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 792727000690589738) (lf 1138823)) (node (lf 88521357615255) (lf 83567178907672) (lf 88521357615255) (lf 88521357615255)) (node (lf 8412670172896167502018) (lf 138550008840236) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911015) (lf 116010288840752) (lf 16040911015) (lf 16040911015))) (node (node (lf 110511187435657) (lf 138546786885660) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727649128457) (lf 1134990677303099416) (lf 57727649128457) (lf 57727649128457)) (node (lf 121509793800333) (lf 7527091336166825705524) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846315699) (lf 720657313635139596) (lf 16846315699) (lf 16846315699))) (node (node (lf 927828394321764486) (lf 102258876825635) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11879678120) (lf 102258876825628) (lf 11879678120) (lf 11879678120)) (node (lf 1745107) (lf 1008908577555349562) (lf 1745107) (lf 1745107)) (node (lf 3293449) (lf 792721505279934484) (lf 3293449) (lf 3293449))) (node (node (lf 117110136316053) (lf 918813493921284112) (lf 117110136316053) (lf 117110136316053)) (node (lf 16845889723) (lf 837756396404949022) (lf 16845889723) (lf 16845889723)) (node (lf 6241755165) (lf 1062972116733624328) (lf 6241755165) (lf 6241755165)) (node (lf 3244351) (lf 1062946279820984368) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2483200005) (lf 3359103) (lf 936845487301591088) (lf 2483200005)) (node (lf 123156108132504) (lf 92369177608216) (lf 123156108132504) (lf 123156108132504)) (node (lf 8486430125394151096454) (lf 123157382692916) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846250155) (lf 720654014831771656) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476770955) (lf 954849988058832926) (lf 11476770955) (lf 11476770955)) (node (lf 90068884532266470469812234) (lf 9372080980121890029592) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405666967751) (lf 1144013269854847028) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389615675) (lf 1062937482385784844) (lf 8389615675) (lf 8389615675))) (node (node (lf 79724190736521) (lf 112155286831139) (lf 79724190736521) (lf 79724190736521)) (node (lf 6863008549520194945170) (lf 1008916274136809500) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 974937) (lf 918844280247222336) (lf 974937) (lf 974937)) (node (lf 3293461) (lf 7674611227969055965204) (lf 3293461) (lf 3293461))) (node (node (lf 10268893319) (lf 756683906530738192) (lf 10268893319) (lf 10268893319)) (node (lf 16912957612) (lf 9371873817837565493278) (lf 16912957612) (lf 16912957612)) (node (lf 1826975) (lf 950349691261059092) (lf 1826975) (lf 1826975)) (node (lf 3408201) (lf 1071971071261786192) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2617368583) (lf 89619861864464) (lf 8707800055974254477374) (lf 2617368583)) (node (lf 88255274414891845003001860) (lf 102264782405656) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114362699792520) (lf 116560715481146) (lf 114362699792520) (lf 114362699792520)) (node (lf 1135037413930598572) (lf 6125057697579801018376) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 81000834017446539126980612) (lf 13087752250) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926672416781) (lf 92363272028188) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535523155985) (lf 9372080995515052818484) (lf 44535523155985) (lf 44535523155985)) (node (lf 1711436586065690716) (lf 765688910251900940) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 97317584773257) (lf 1144024269602144328) (lf 97317584773257) (lf 97317584773257)) (node (lf 12148056213) (lf 1144037459110920220) (lf 12148056213) (lf 12148056213)) (node (lf 6510288969) (lf 1144030862041055296) (lf 6510288969) (lf 6510288969)) (node (lf 3490079) (lf 8781587009179482718228) (lf 3490079) (lf 3490079))) (node (node (lf 10268893321) (lf 810727102059282448) (lf 10268893321) (lf 10268893321)) (node (lf 140200551866551) (lf 123156577386536) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876163) (lf 14161281128) (lf 1876163) (lf 1876163)) (node (lf 3473749) (lf 6567833613938326896676) (lf 3473749) (lf 3473749)))) (node (node (node (lf 22541666230281) (lf 1144021517937393688) (lf 22541666230281) (lf 22541666230281)) (node (lf 100616656707719) (lf 7822239225953552613400) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928820162573) (lf 116561923440716) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976913) (lf 801715507442368520) (lf 7449976913) (lf 7449976913))) (node (node (lf 1171471) (lf 98966985769012) (lf 1171471) (lf 1171471)) (node (lf 15906218149) (lf 15033171996) (lf 15906218149) (lf 15906218149)) (node (lf 114912858317001) (lf 9371846809433940754486) (lf 114912858317001) (lf 114912858317001)) (node (lf 2089185) (lf 720657313769357326) (lf 2089185) (lf 2089185))) (node (node (lf 7748434236364146507923) (lf 83572547584016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499305) (lf 112160789856286) (lf 1499305) (lf 1499305)) (node (lf 1810587) (lf 9372081008709192351820) (lf 1810587) (lf 1810587)) (node (lf 3326251) (lf 801732003874881574) (lf 3326251) (lf 3326251))) (node (node (lf 12550660251) (lf 1143993478645547024) (lf 12550660251) (lf 12550660251)) (node (lf 614467) (lf 1008898681950699560) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 122606553301028) (lf 7852630117) (lf 7852630117)) (node (lf 3539297) (lf 936838890231824420) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597579) (lf 3309941) (lf 936842188766707754) (lf 1597579)) (node (lf 105014031999119) (lf 954846689523630104) (lf 105014031999119) (lf 105014031999119)) (node (lf 8412670172895966150788) (lf 7527091331768779194412) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047028777) (lf 116011228364862) (lf 7047028777) (lf 7047028777))) (node (node (lf 7379382255801213173892) (lf 139648916504604) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879653543) (lf 9298059816646293913624) (lf 11879653543) (lf 11879653543)) (node (lf 8117504253868195217548) (lf 9371765743541136310324) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727329300565) (lf 7231790286609372577804) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 26939175854093) (lf 918841538850160698) (lf 26939175854093) (lf 26939175854093)) (node (lf 97318323159184) (lf 1135009369000722460) (lf 97318323159184) (lf 97318323159184)) (node (lf 1744981) (lf 9298059835337991585850) (lf 1744981) (lf 1744981)) (node (lf 3293453) (lf 87970863185940) (lf 3293453) (lf 3293453))) (node (node (lf 954862087250813074) (lf 1143993478645252112) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12550758555) (lf 900806791725056030) (lf 12550758555) (lf 12550758555)) (node (lf 16980386013) (lf 950350790235832332) (lf 16980386013) (lf 16980386013)) (node (lf 3440961) (lf 936846589766008882) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000343173) (lf 3473791) (lf 8781713125362212110384) (lf 10000343173)) (node (lf 303139) (lf 9371702677753190219800) (lf 303139) (lf 303139)) (node (lf 57729796874249) (lf 12214337590) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742765) (lf 7674512142180183867400) (lf 7315742765) (lf 7315742765))) (node (node (lf 11476885643) (lf 1135014319085289502) (lf 11476885643) (lf 11476885643)) (node (lf 1053936882281627786) (lf 819741997224149020) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 113813078204559) (lf 9298059832039456702516) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980599027) (lf 7231862344203410636812) (lf 16980599027) (lf 16980599027))) (node (node (lf 88520417992841) (lf 113260637044800) (lf 88520417992841) (lf 88520417992841)) (node (lf 1482805) (lf 954875276826345500) (lf 1482805) (lf 1482805)) (node (lf 778263) (lf 1135017065582231616) (lf 778263) (lf 778263)) (node (lf 3490073) (lf 792714905257377812) (lf 3490073) (lf 3490073))) (node (node (lf 10671546503) (lf 98965710602256) (lf 10671546503) (lf 10671546503)) (node (lf 35738356244535) (lf 9298167906335885885470) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457348696) (lf 1004399483859370004) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3375437) (lf 1071986464424575084) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13355786375) (lf 1144021517400522768) (lf 8707800059272789360708) (lf 13355786375)) (node (lf 125905692598437) (lf 113259898847256) (lf 125905692598437) (lf 125905692598437)) (node (lf 7181295691) (lf 13422362688) (lf 7181295691) (lf 7181295691)) (node (lf 1957999) (lf 738665112659066888) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743115) (lf 13691805772) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304007577771) (lf 1008898681950502940) (lf 130304007577771) (lf 130304007577771)) (node (lf 6510223439) (lf 7600896327959819272246) (lf 6510223439) (lf 6510223439)) (node (lf 2072813) (lf 792710507210866700) (lf 2072813) (lf 2072813))) (node (node (lf 6493974569610265067656) (lf 1144027565989544014) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11437512784544503578646) (lf 6862945487022662680606) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1007709) (lf 7822338331533634011208) (lf 1007709) (lf 1007709)) (node (lf 3227941) (lf 747687708834709540) (lf 3227941) (lf 3227941))) (node (node (lf 10805780617) (lf 819734301314039824) (lf 10805780617) (lf 10805780617)) (node (lf 139650796044470) (lf 7822230227550390878248) (lf 139650796044470) (lf 139650796044470)) (node (lf 1892547) (lf 14966587508) (lf 1892547) (lf 1892547)) (node (lf 3490135) (lf 8707655926492527198244) (lf 3490135) (lf 3490135)))) (node (node (node (lf 79790579942186610048679940) (lf 548892) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486322021408760414342) (lf 837753097870065688) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344827939109294114947084) (lf 116562057658446) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449747505) (lf 7674728314962298044424) (lf 7449747505) (lf 7449747505))) (node (node (lf 9961376916589078724614) (lf 1144013269854871604) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1450033) (lf 918833285130780700) (lf 1450033) (lf 1450033)) (node (lf 114912858284177) (lf 9298086854736732602422) (lf 114912858284177) (lf 114912858284177)) (node (lf 3187075) (lf 882793497424855054) (lf 3187075) (lf 3187075))) (node (node (lf 15944596496389) (lf 7526956208386795044880) (lf 15944596496389) (lf 15944596496389)) (node (lf 1482905) (lf 139648580960286) (lf 1482905) (lf 1482905)) (node (lf 1663131) (lf 9298167936022699835476) (lf 1663131) (lf 1663131)) (node (lf 3309875) (lf 792727003643379754) (lf 3309875) (lf 3309875))) (node (node (lf 1279038238836817932) (lf 7600977371862391160848) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1613893) (lf 9371846801737359360040) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 950357389318963242) (lf 7852564517) (lf 7852564517)) (node (lf 3309923) (lf 7674638259462424887334) (lf 3309923) (lf 3309923)))))))
set_option maxRecDepth 524288 in
private def p29692 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41bc14282f11cdd0e86740875b00123974019823f0bea41bc12c8283067e09240048e5d1b1e36441d08e7506ca0e0c74383471c7e41c40e985dd0a9e129e034827e892f18642a743a1801239741a18e8683f707ec0fc80248013430c0044351904e1c6a131c6fd00150026131800906a6302a131c2631cde091c16283510ba6181474182d7059638cc2538e6a86a30b143178e3f06a200c43984351858a18bc71f82631cde091c1d08e8305ae0b2c7198e6b008e02dc13680f306a239d474380b7048e363c6c886370a42125a31bc46d1d0617dc05b8009048e363c6c887070cb6125e73f84970916424431b8583073e0aea1d0c2c507421cc671986ff808e1b76123835304d9126637186dd0169107e1fc8499083d196e1f985fd0a4210221d0c2c50c5e38fc1d08e868c5f091c025835904d90e8616282631cde0b2473582470c5e423c0048d8f1b2205e437f826d06a239d43988e7f0cb60e84244465b87f2107c32d84958b4614ba244c4950912160a1d0c62f048e0e8415e473182d61a5416283f30bfa1484383840908da034432d86d1103d1bfe1318e6f059239ac1628009048e003c02790db058239fc73a838507e617f429082450d2a05ac195877b0dfe1cc43d4818d01a21022871c8250ef51c463888740903f1aa40c6870b8e16207a3bec77d10421dca862c3f9083d39ee034854e903b1ebc400c80d10391c1e34a87af0e0e20743534771848e011c17a82648bdb018c13e45db84f209ec00b85db0585002619f90c30bda00241c283b087731bfc1dc47018986153a316c8250ecd17b61218e6b05c2091473a824321ee39aa004c33f0012091c2f6860505ee099a2f6ce8304c639bc3418e80864b091c027860704d5002673d82e11cf617b4740829b1cca18343168e75050639ac87990f1064a1dc4380876904e600248628e830bde2002862c2f71cf718b473a90fb1d020cfc1318e6f048e431413648018d2618943bb870f8b9e1c3c40045ed867e098c7378247058a17b48778e6a8bdb0b14740829b1cca18343168e7505060cfc12390ed21f23a1487e826d0ba617b4302860705823a0c73f8e870c460fcc34a85cf072a1fec73d870106ba438a87ec62d1cea43ee0258e3f068a3a1a87cc33f21da0b1412390c6a1db0b141318e6f048e003c05b826d1c66181416b8e82a19b076c72647fd87f601942618615086d1c161cc8e6a8d271894159462da19a38fc123833f009618b413685d520e20d6c0b8833d073243b4735462da19a38fc141833f048e0b84735829b21e63994740835b21e2183483887710ee61a4c38087051d0e1da43fe85f104e600242e7862505ee3a0a315c6550c5618b42c150f1858a098c8788e6ea1e739ac162828304c643cc73750cda19a39ac17090f7867e091c87b85d30baa0e6419e801d058143de19f90f5848e09b4007801107320cf42f182c0a1b7011c719800f04c639bc12382d71d060e6486d50cd867e098c737824721864334877c2c9059638cc74180470c0a09b2866d0ef06b6430c7408263053639941418e6f218a0cfc74385f10c1a091c1368011004e011c027833b1c6639fc2f183f3219a11b423c8e830dbe196a861c2631cde3a0417b90c2a1df0a0c1318e6f21de0b14879c29b1cca3a0430682710ed21c043b890f1a1d60acc719862505f23a0a877c33f21db0a0c1318e6f048e0a6c7328e810c1a09c43b487010ee243ac719804704da1814741862505960aca875c0ad05920ac2131c2e904c543a63b490e7904e1dc2872c62f057d438e3b48270a1c3436438c50df87f2013c303841aa1bb0fe402786070839436e31782c08e6f062c385c70b0e6d4366412876ea1af054472644a7816e0afa250c4a70ae6128238fc7e90e3d202638e87ad90421eb21dcc76f0569098e152824721a639fc86b826306a6099a131c04b1c7e011c7198027001e0fcc12385d30bda18141318e831d0e11e429084090f521eb437f87050ede202415f8e6b0486189405682d1056e19341c286d10771435e15290d5848e0d4c13250d3848e013c3038268a1a317ec01b8258a19f18e406082c0a19b02b486586ff0ece1dbc13882b106b60c8c1c283371ce9432e38c87a901b6062420450c98e0a1ff42e750c78c6a0afa862c60521871a0c741465d8b36172a32cc6590ba61972860c24300ae09ca08bc8390e9d045608a8017022d42fe02a860d04e542f60608582a17716c428485caa17316c485bc5170a9d397e14682851cbd42d67ef84731fb542ce31a866ea1631b3436585eaa15f423411490ad83ea0092318c6330c62160a855c7ed215320b43e950a783ea030a852c7d510461d1a851c745214320b43f6509f9ed20a947c84c739d4e0a947564c5198a20f64639453f8a8a14fc374509d8b6610ac23184f7098d132e2d884fd0856132a339c635058519c633985db0ce1426e3a788390e71426637490978eae1fd4420509583d60e2a849c6390b05424684782c10742160a847c39f017e0b02846c1bb03e608a2845c31109da033409850898b5e079483e508783ee088a842c3bf21070c8c1af50818136115283fc3f309de13a4202507d878a41e283dc5a90aa2161c2df50798362083a83bc58909d611f283ac5a909ea15642e140b98ab216ea05ac0b50172160a839c5e70ba6012c136507182e20cea837c23f04a9) (ReplayFast.packedGroup 6 0xb7e28b82dea2af43fc0d587f7041e1d663d38758a2ab167428385ca8f13208c3c451538b1a156487f81cd22a31fbc8a7c8230e79453684b91029b233644107482b905a20ac36b514b8d6a45128a4c6bb2289451e3cd87a310721fd43a787f3041e15842df5145878e43ec88447778eee20da8a1c79b07cd44be2d6858d225d446e88d874ea21f12ec33746c58a361b1434c45318a2e14c23abc757221e0faa8a0c5b50d920f64379513f8212131a89ec5170b4214ba89dc5170a5d44e6205852aa26f13ec231849ea26b01b40e751338a2e14aa898c7f50fe544be2ac912da22616fa895c1eb040544a610191279cca1cea3afc1e503561d7c107509ba1360732892c1ab21dd448e0df80a7885e153a052c0a5001a029a890c5390b7d447e0c18e878a263a1a88ec6b70da944662d69118a23720e43f550918b5a424288cc5bf0fd620e4848c74f106e4242850c5992141445e0fa8103044142f62aa851321791e363d3878ca22b41ec889c3e922231fcc887c7f50f45441e2c39106a21b1fac885c839106d44262d686b1078e1ba2883c185215544163f5907aa20716b435883d10dd144061ea81c1210d42861e490a0a1ff15642df50fd8dd243ee41b883921f31e6c1f450f78d620f1c86b50f38856115a878c82d105543be2d783c103e2083a876c82f0faa149a873c7ed20f543963ec87f510661b523e9c0cd0c8a3ada3dbc7d3105a1eda86dc6d51d0241ea3eac8230fa942ae28985510a4e42ac83d50d78b5a1ad43b786e921a320ac866c82d107542f629381cd0fa620b439d50a18b5a1ad43b7882b105a1d4441d9091841e15143744e878a4e1f54411874704053a06850882a9cff0cb41dd4e758fea1d5a735d0a30405399641687449c670f148448d9187d2202e3a7877790721e6a3b7c6b50da91d9e0f290890ebf080c39fc74f0e3720e43a14707836a421a32ec5b10cb91c160fa822284ab00ec12a46fd8b42102c296461981021d9c4128712894f092430c84a6856f09242a78619056d19362f185e702ea0cf224cc24b211e42f415f448d808a03ca1dcc7f50e7d03d609d80ea81e303c400780f48743189c197c0b105690b7e2cd852e856f01a413e4253856e0d9473283a106620cb41c28253049a002472e823f1b1e36443838399073a0e6c735832f05be3a0c31286930ee61ddc41087990ebe202c1dc8e3305de123424c8045077603cc0d185a3016912660048e5d047e38fc38d90d0891b0bbc236864d0da20eea1dcc0091cba08fc73286930ee620843af803309190b7e0048e5d047e363c6c882f109320ee4719803305be0ac43b988210ebe123637e8254877312341dc44998012397471f80371ce90cbe15b83a1073239ac129839b073a0cb40048e5d1b1e36441628e81059e38cc741848d065e435c07843b9808a03cc197c49907750ade1d080091cba424474182b7059e1c1215bd0911d06002472e8e870bfe0e841c28253047e0cbc719803306960e647358625015a0adc1dc8773068e208471f875f04aa0a0c8668382865f094c177832f074209340048e5d1b1e36443b78027007600dc73f8e3f069e41c434b834f07360eec0d185a32187160c05a90da8edf0cbc743824d001239746c78d9121861dbc19f8347067638fc34b804503460eec2d18583016a14ac86dc48b01e51dbe0048e5d1d0e17fc1d0823f04b21c143ad88250ede424474180091cba0e841c2823f0d25430e1cd83a0a123094c1a582f10dbe0eea3d8c7e90f613a060048e5d059a1c1216fc0a9015a39ac16f90e4893718b43ad432f8742002472e8d8f1b2200740088175065e0b141cc839d1cd60b341678e331d0603cc246c48d0936160a197c0091cba05c471f803707420cbc1c282530e0e0e647358e7587721c6e1a38e868773002472e823f04b21d6c412876f0d263a0c1788c0a87431c6c1a582530012397411f83b105de0b741788e331cd63a0c31280ad07720e8271dc171008a066a40fc48b0b051dee30686208e370d2c16283b08c6f10bc012463587e6148420342539cde002472e86371cde18d438d838506ca09340048e5d0ef6207c14086171d023a142fa8705049a002472e823f058e189c159877310421d7c1298255067e00dc8388e3e903f0d94126801906960cea3bdc365049a363c6c885dd050201a4033854e8e3718d41b2824d0e361774140801906960cda38dc24d06ca0d2c19c46359cca39bc12680091cba08fc6c78d910c6a20943ad834b0ef61c1c12a80270002000c01d8037006639fc71f8e3307f205c40cd81a303a6076c294871b0baa1a5c05a854f004a10bc032841b0916160c1cd81fd066e0d8c113471b82e209340048e5d047e41c419e835b070a0e641378e6b0ed2439c1584707801239742ff8e868c6b3994737863506961c6a31ac76f0ece09340048e5d047e0d6c383826f0b9a184400280571d0a38ec3bd82b51cd618d405d839905851dee12680091cba0b1416982c71c6639ac05b839905751c6e7328e6f049a002472e871b066e1dec0048e5d070a08fc382876f0ece0acc15885cd000a09ca3bdc2c70e091cc611f82c705611c6e0048e5d02e238fc7438347055a2f1a383c0091cba08fc1ad83651cca0a14138463785263a021d0c3a11cca1d6c0048e5d006618dc74185fb20de1bf61448e808c6f3a1c0048e5d0bfe)) (q (ReplayFast.packedGroup 6 0x462e35d81f1231547ae3068275848209d22ddc5a90b7547a60d8820f8b5e083a2dec5a90b79479e00e833ca273168489c46ed8b5a1bb283ec5af20f945562d891548e0b16dc382465b8072196a1d0c243074117b612485eca3cb185c8594673849619ca136c24704d909ae123826a882f0fe420b441d87f2107234cc51b0d31423e125908e82ef14740bb4267848e099a134c24704d10996123826484ff092413f428184920a0215dc24b0575172e2d885ca84fb092413e427b849209ea13cc24904f114b628b852c88d70ff4235441987f2106220dc3f90835131e2d984c6886f0fec21b42c384960b0a15ec24b05790b0612582c0857f092c15f44c98b661322262c5b3098913362d984cc8de716d43794e5d8012397219ec24d06790cee126833a866f093419b4339849a0ce2838c24d20e1089e2db8226844316dc11050878b6e421a111c5b7044508962db8224a30f0f548c350cf8496433a846c5b72119478e0d981e0a3c3103424f42298b6e08a2216c42d0a9d477e10685690959477621584ff08ad476e00c81a0817306bc2ac85a9039e454405c51d988c6128a8ebd117004914ae28b852aa3ab16cc215854ea22f16dc88b51d388b6031425151d18a42385a8e7c0c507fe18ec25050ed8d4643b28e6c5b10b3a140c2e5519f8b52467a743c5992255204e3518e868f7307948a6468f8d1e204c3dc51cb90661f163fa87c4a1db144c2cc90eca3931f6441950ed8daa062487647b78f6e110287fc5a921fd471e081810500493a1e2cc8e86a38b06d48b245bf8b5216fa8e1d1290391470611691008e0f16c411687068e8b1bd43a250a586aa0e0a614c5af0356083a607c593030644aa3f9d14f039d1d163a286f918291b063d283e68d7f1b0435f85ea8e9f13ec24e47458b1a30443a78bc5181e1eec18683ef0f3a1e8c41687f50e8a1fcc895907b02f230a2411c8230f71149628981832256429429251bfa2a207228dec3e52346073a614c49518511cf639e88230f3e0fa23ddc3c30d7644b429b90fc8e831d0422187a70f7546ee3fb912b0e9b1e9c3a651b986aa0ec241bc8390b5a20dc374512d8b1a16a41e1912ca19b1aec2d683cd0d621ba23c8d0cd0f2146de2c686bb03d60f3c88cd119236b14e429b9098a3671aec1e69166a27f16dc21584ff227d46be0728024a35b144c292518d819a08123a7c6f90e9d460e0c0917fa34e0fba8bdc183217930862d7917a983b39943ce4a51901e1a3a394c7b910461ca2524c423088d291e3e387249487165c8c148139046204a520c23121751d3e5208bc5182246bc5218a4f0356291c3a788390f361bd461583c92335291e0f285af041e0f2437a8c2a948b05e424a4a43a35e290460885af0b1a290c29c85370aa215642ab8a4d148e168c89c8a490dea29441e4917f09d220e43f585c09487290460891af231a291437a8a4306e63072521d18d079246841b98a42948b290460891af148a1bd45288c21078a4682522c58d03ca16bc1e485bf23421fac52288390e9e41f28c6d1ad231a156437a8a50a31b46b42c681e50dea29440d5918ca3630fa46c8879d0a8a20b487e8745149546be5208c1106f246ba743c1891d0d46be7198c0ca35b16340f285af079244841f451ab8312080a8d4c34504051c2600587e90e1146862c681e522af16bc8ab50c78496431a8cec1ab0399307e1e483e8937b26f40668c1ea0f305e41014c138b5e0f4483c47279cca1c9a520c6f914811f663fa87d88e5f1e9c3974b67a29e1ca23e3c8390f8d074601e80ea8393074429c81c894832d9c1d58a411815292e2b5855f0405290660a8bc5182216a42c68a4107aa461c8808379047a042418683ef0f461fd43f990ff0b8241ec52584d309b22934524919d148d29066088c130dea29042d48a51234230828d3c1cd2347453c3cf4c138b1a16dc6098707045616a45e291a307de1e8c3fa87f30b8213d44dd4c1387b230642c685a9077a0fa43d187f50fe616fc29b907b0f3a20b43a290fd0ad6080c0bc8495182544e628b9138a34b033426b81308dfb145c37e51a3861626ea40ac817102946860c0919f835e454a295c40f0a55467628b85a32271290660683c7148145b62aa916c8a5f145c2d1852ea3370c341f651998fe61fd43d183ee948344bc52051978306080a6c8c5af1b21465628b852ea3270f040d5880b87d2202c8775191a1e21e728c7c599231b06048ae91270399462e1e790998b5a426287ec5ad21f946260bc81ca832706640c98024a30f16dc0e081f7045146160f5915ca3070334100518188c6160a8b5c5a90b161ad48b5517f8e9e20dc107856b0dd145f63a587f51065426684c820ea20316dc880517b8eae083a8bcc4bb022945de3bb83ea8113023c04480248f0f1e1c8bac82d0f21148e28984010a451e1641c87848fbb20e43ee8546a2e744441f651038ad6440a3d2c7a70f4945c641f87cd902e1f328b7c079039d45b60c181cca29b16bc1e8914c892b145c24a516b8dd244342df5169877e0fa28b3c323212945962db83d9210d14be0cb852e8b77155c27785baa2c7042484e51618a36160a8afc6b5220545760c08202a2b7150c0e5509180f2072a38dc1e50d6a0f3c101871b2121453635a914d20f145662ab84f10b7943fe2c690fea2431e6c3d188390fea1d3c3f99121041d) (ReplayFast.packedGroup 6 0x451e273845d0846451a3ebc4e708ba47e43eb509b830615540f2909aa36746cc8ba883b21994bfe2848456a5fb026422b517b8b2606bc8bd52fb8c761b5a97cc1e518514bde32286b70dad4b260c292c8a40f1ac490347bd8f7a20ca85ec5912179426e0d8909b23d11f2e21187caa1cb439429346c78d8e1bca97ac64b0dad4bce0b681c4a3b700348ed52f1879a0f445b852ef8356426c61447cb80f21f2a976c83d21994bae2af85bea5d31ac4886c6ed221a16f2973c7c108fd439e87385bca5cb181417c826ca5c706bc0e652e1880246b28e4d1c90edd4b262c892c88f1b1e344214781a19a442c3c04787835e0c8c1e686b123661e1c1af52df835e45b296ec1eb0b32081296dce8d1c6e04a477e52d989ea1702942c58d25094b5e1e281b125ab205c1f452d3a1b20ad2968c18103994b3e8a7916ca1cf20dc3f541a59cca439a0cfc1a50022067a966c18310414b2e93784b0a59306bc35190bca58f43c43a852c5801e027a864d0f10da91f860c088208e131c243f040eb808e03aa387c0bb00491186864846080171c3c037800aa58712ec28752c18d6a43b23f0c6610fc14afe0c1919ea57b060c2c981e51cd739ac87f52bb9d0e4ae685190fea56f02dc15f52b5a46a1faa959c3fd0b054ac62c385bca55f446c83d52ada12e1bb2881c63901820afa3c5c78b0f1239d441e9102a55707c41e786bb22314aa6023826ca54f1f843d88404a4cf03e493384aea54b15a423f525d81f20832613c1f124b92b9e3228ae6949b4a945268559184d4a962aa8551149d4a8e3d98764a54319a433385eaa53f180c20d529d83ea042c1104c1383ca304a94dc1e5041d4a6621b854ea49306c492452978c760ffc252479387161e4c41a5295877a421a949d285214616fa948d1310b7d4a3e07c8f00a51b02cc075528b8d921bca944c42b0989483e73290f1241d4a1e2b3847ea50b0794101528390664a0689885c08833012420c527f8afe128a93ec0f9042149ee21191eea4f3161c2a884e50802485290bd2170a4d49de03182808d330ccc34c52758d624842939c607218949c67d98f7905123daa937c7cd0fe149b626991eea4d70f2c0f891e8a4d3199425884af0a86499e2b4820ca4cb10ac28652639cca080223ec0cd08f949861ed8222a4bf1f3441f86eca4bb0f3c61445478b5a06bc358854710821b9a92dc4ab22e21b9a3e5c1ab01f2072c8a787caa4b31c4441a515b8892111c290915aa4af19c47df52558b2206143518526a4a7150c0e752518086027a927c3db0de5493623f924b8f861d22863d0c722d949260f89206a48f016404f5245813e490e00c819aa4831f343aa40a780c2029a91fc6b50dcd48f6021803d094111f62cb8e650f8208042b4847ca477159c37352398ad61ba291bc0b501dd48d608b910b2207440c609523383ee08a2918c01d033548be21087dca18f1c4442148278176431a3e5c7530f96209a916c49502f244cc0e583ff2457150c22152298c761a32260c631098211aa913c42b098d489608e84aca447119c24f5221884612b272fc4650b05070e0e18e5ea43f16342df81e5243b1fac08b820ca43702648ee5219a21a16fa90bd0a90fda16fa3ebc401235a11ec3e187d6a42b46b485487ed0b791ede2c784010f6e46b2909c1bb0049484635a86e8a41f292c36a520d8c8a1a32905c0c3004920be41786d4a413118c26252078d760f2c84c520588ba12b2901c569095948062fa906ea3ff06ec0bb51fd8c6219ba8fdc7090fc147e633a84aaa3ef166488e51f5870a0eda8f9c6450d1147c6027860704d947be22e84aaa3db39943fc51dfa26644ec0cc841aa2bb013420d5159a246035a8a9c463098d12162428582a28f199425551238e061c72890c42b08a1447e0bc913ca1d7028c01f80430a61436e01f80430a59432e0e190bf80be153a857c413226542ae0bc85309cbf06f4012483989aa191423d84ab0f8e1efa416c3f32195209e2d591de904b162c86d471b8b321c6a410c5a922a5205e2d491468ebf16bc3af480d8b26447a403c5a922411ffe2db90ae8ff7161c85547f98b3245723fac5a922b1095630082548fd316643b747e78b6e448a2edc24b0bb50cbe120832e8fcb0a2c72f47e3851e42fa3d3c24321d51a4e1218692842316bc108426f848209ba2e1c5a90b850ca61228328865709141954273848209ca138c24104e10ad612182b48563090c15842b384860aca202c3f30809101e1f9840688130fcc2044259847e0962256c5ab0959149e28985268b8316a42e046e98b5a1ba210ac5af042908362d7820c842716bc10946eb8b5a1baa373c5ad0dcd1bbe2d686ee896716ac25944b18b5612c2255c5ab095512be2d584ae84af08fc12b47938f4e1e4a3dec7f50f79151e3fa85468e5b1fd4396474b8fea1d2a381c8210e051cce41087328fbf209c3ef47ab904e1eaa3aec8270eb91f0e40b87c28e57205c395470d905a1c323e0c82d0f811e0e41687828ef320b43bc47b590721ed23c7c8390f1d1e663cc88068f671e643d947238fd21c8a38bc7e90e2d1cd640687348b9f20942e74263904a098a3cac8250f29173e3fc85ce8fc31ffc2e747df8ff6173a2b6c7e70ad91ef63f2856c8f6b1f842b6470d8fc615b22a3c7df0a8d11863de846088531ed4214400b8e1a002a381c7030015))) (q (q (ReplayFast.packedGroup 6 0x42da867d0cf0b054f760b8834f06754f6e302826aa7b303e425653d780b202729eac5d50bc6195292fd25f0dd94f4e302826c885716cc21590b6a7a3181c954535f99b601e44ee526588aa499422c46c7a6be1b1c32a518b8356462a9bec3c507823392449d37d11262e7297bc59525ee4f3e8c883ea89fb13f487953cd861a0c1c5e253cb860a0fba9e4c3c91b2215ac87e53c183e20f0461052878dae478e2af92868da71914369505b8c921a3206fc0df01c60092822c19123c53d368228f4d068a416a808c4330a153f567ea901105aa0b1c8115011a0820b3c80b4a039dc6148474e41b383660b5c164901a836740bc168901082ef06cc0bb489387824f02448c4ed09d213545014883907645d41c546438a26163c38640879122224c0124085910a220c0124001810a0004043440389ce190c201847a915719943769171260122a645488ab004922f645e88bf0049489e27f9226a78f13f42e553c587860efc58a53c38a02172a970c58f25c14f061df83c317294efe2c69328a17b1a8c85e52d18b2a4bda8c6c597231920960d792d088531a8c41243f587ea10a2850c1e521414ef62da93aea6b71ad4884446988d24d6a9a0c041268149860e09260a4ab155492a4255847e09529ddc5e30bba19bc34b86f2a42b15442c39214a64b199499286eaa76306249d851198d6a0f2488c47578eae08429dcc5bb09de1fc440a8690a76f136421184aa8983160c05e84c0907311742ca8838a1db204c2b590eca76b07dc2db86c30b4a160a9d9c1f704414ec62c3855125254ebe28c83fb0a9d4eb635d9350a75715642aa8960a1cb1a8c87253a98b3644ca738c3fd0bca0fec2ef85011ce14e9e1fc83fd0b3a141c24e50658a0a4002831c6cf0b053f2683190310cf24192738c66d0989399e33684cc84d30a9c1344e578cca23d23f2ce571ce21f947e482911ccd4e961e793a38dd24e862a2820e87470e8c2c1508187f20fec840527d879e49f2800c3f907f6025c2294e719cae39c47ee828720014e7e1fc83fb08a1483628c83fb037306e42a74f198312164c3b347d79e320d0c78847b78846165c2ad8401030646b43db87d10f8e1f5a406c4ed24190e262cd852c870f0e242b583868db3155440646d38da6157c36c539d8c8e1a329cdc5c1223608429ccc55f0ad6455a20fc0490c06107a477c8ef11e217aa3f1c2410fc54e5e0a68314a69b011c9a653698aa24ca224dd19920f50cae34a832a87c74da41f1426f893609ba399c7330ee50d461a880d6a70f025411b4dd381021c5c3b143e3a72e0f8c1d593871ba50f8e2da85b7272e0eac1f153978b6a16c437d4c2388f2308a9bdd37b17554e561e78cd88efb1df419453938d2a05ac19453918c4a0ad2641c66519054e3e3328af2a71b018c13c538b96e6318c07c89c4a7130f241e88c3ea70f16d42db938718ba0f245b853878b6a16dc1e083c316fd4e1602e8278a707014c040407f823a014c03f52498d6249229c0c5571a754dfe2ff86950d494df61e483c707862e22955c58725554dbe02a936ea6f70f2c68d5379854201749bbc61704f94dd605882b4a6e7015413a537180ae09ca159c75b21b20aca9b7c61104e52f3e21f8bce8c9f193c2f5536d817619ca9b5c5c10b86157429a84aca563154495853698b6216dc1bf82368edb1e643b6480980b204422f6c6170bd9035601a8405101203529b3c02d20dd01a60348063098d443e3148617221d4d96019906ea6c708c48aa536189be12ba9afc6290ca94d762d19132a6b7042c85353598aae13642de53278aae4c9a9abc5570b854d56031932aa6a731148668c54a6a3137c332925f0dce14dc2a085bd269f49bc255525f907e21043e69131095614d42de50058cca451c358925e811f023c0ca81e09f8716347ded1130b7d3e662ab84ef21cd39de7df8f990d063ef2730c14b02b2127a72cc8150fe1395e72c8293051a0a5c72b4e599cb20a541448e609cb33f0c72c4e639cee0a541448e629cef40141438e769f4300fc0514f779eca3ddc1448fa0a69b18141344e9f806e00ec0198e9e937b26f4572534b8e5e1fda9a4c0cd02694d1e0238264a68b1cec73281fe9fab3f547fc82cb1fc13f0e1478fc2a6874ae48c25341854e09927e6cfcd2682409c1638fe8a6830b2c1678fd6a67f00740d14fcda032403c16a8fcca67b44cc0d1533b821219ba99cc60504cd49de02281a28413185c93b41ff83fe158410453378b1216f299ac58909d216f2999c10d02160092998c049016603b2997c04b009e14b2996c5df0bca19ba995c2810c2e1bca994d2b50b7d4b9e97387eca64f162c2de52638ea203342cb9262a64b159c2555323907e1f348a352ada2664ab489d5321a24e3a1a98fd13b226605c4956c04d0335304e1e892ad18254c7624b8280a637423498d82290ffe15fc21984c6a63715340df84c708d2009298cc045009214b28e3d313238e42b69898227044a06fc856408b8122022c01252e5808e4b9298bc5211f814c562ea8338a55f07dc11251e9a55e47a2083c433020e131a8b5c6b122d54c4e0f981bb04454c4635187faa42f161c90b52a3a54610128ffc1f323fd4c3e0d587e0a61b06ac410530b835e1f82984c1f30b054c1e25d850ca60b00f4076530389a64c0622e84aea17b061485e52138cca1bb28fcc1bf2425) (ReplayFast.packedGroup 6 0xfac2a28836a9ff1f1c8859170a9fb0f2435a86eb212e30a2a7dc59129bd53e67328f2ca9ef1d0c796ce871d7f05e416f40a38146432c1c14e9f85c2435274cce9f1e5a3a6401c8ebe9e5b00c401a8f2ca99f125c94c53c38d620d82933c1810ebd448627b9120a453427407b8311245146962c484eb0b81291e52391a482df05bc0cd40e981d2304291dc09b09f945c625884af0a8248ea896c55922591bbe08493c3045e15cc2bb84c70a9a0882106c4e124ce1faca67820c8967084c10885430a8a15a42b584b322e21bbaa7ac0290bde11e4a79c43d080953c608d94ad09e634f2a77c3c722ee4d6aa76c3c5036253ae0f28c20a9d30c44a73d19925b1435e29b90d6a9cb16342df54e383f64602a70c0f11d6d537e0c1875ea99b0f24a66490586f224128dac1f10d7646d42e154cda216045ca6654dd8cca346a933c7c7022e499a106c5c10b86157410654c98b1617029efd4bb0fd653229bec58b2945224e9be8892a78708bc9e152e18aa64b8231cc63927bd48b62d1922ca2b7156c8ad482d806a20b288cc58b2231536e0d7918e8f6f13543db54d98a821bbaa6bc06d08a952962c594a4a74b07c488581170d764e92a6ac3c90cca4e82334c5b50cd148a609880c5245152fe0d894bea9a70f2464554d1878a0f2468354c981f21384a6485c30ac2157429a821124824f62106c5390419533e2b085c0841b03e410684aea99b0844109856b0a7d532e18083eea99313842e094bb0fd54326864879c906f20dc3cd53a1822e442c37586ed0ad64e82a63c3c90f361e8c40b910b22624bae975853ea773187c9dc511ba23617024dcc9b900f22ff2785c6b50dad3a4674881291e15511628e851b06751a96a2286a4a98b1bb42a09324a987156496b549d89de5272a59c6472965530603b81cea73315640d583d10d624ca49cc8561213152fe3589098a97b4a0442040b980fa02e2a5dc7c7022e03e410982112407150c90154b98356084aa5bc559283d52d688885c2a967137c34652b38a324aca35fc4310d7d52c627a85c2a95f27b42708d38a95b13bc27a89eca957185433754a9894a1284231850ea94f13c426c89f08993118c26454a59d021b5a3d7c7350f5d519e1e09466a857118ca1584cca9471adca50c6470dad46062d99180a93f1054296526981f249a2944c7ab1005499e07c9266a453118c27b91610946197c9145267a4ce150c258516188c613dc944466988c619a42f590b122c14a4e2c69292a93b137c69c549b8862153aa4cc665164d525e0c18526a92b060c9425493830632c2010c0130042066a079c0b501e5524627784e91a6d431630190c4a91f43f4a36d46d07d1523602581a2a9171fac08b908914a9522618383eaa90f1e94a1a548585b23e5a9abc4ef26ad520e27785c2a6af1fac9ab548182f244aa936c42326ae1fac3e3926ca7f70f049fd547fa5221e8aa3ec3c107922c82a3dc5a501ce194ca1f547980960992a3bc3c915f551d60d883c5042551ce888907aa633065498c5471a0f62bd283cd079227551be126824906d9207e2d185170d860e6c40f9132a8db1e74a35ce65149551a688d9088a8cf0f1461e537d87924df2a32c80707d14dbe145936e949f0c1c5274fa78de23e9aa31cb05030a2d4aa13c505284d47961eb928b06da47941d35461a08a0092a2fc603226508363e787590419492e893919ca3c75174a21924b23c551762cc864b288645f68be86d6a8b713ec8a954598796455aa2bd2b925b94fd62c893f4a2af162c8ab545580b20092a29c3eb183a0812a28c1ab036229eaa27c02d04ad513618889ce8833124420c544b878a06c46105449861a2f62a23c5070cb951162e7881aa887165c0688204a88350748d0473782d61cdaa1fc46309f6128aa1ec30d15b94f3e18893cea8770c441f547378e6e1dfa93ec1f124f950e68d183eea86f032c1025435860e0fbaa19c3c515d550c6415879ca85f4fe423d53198822436c98c932f00a150b63228599019a13b410292878e921d343e18835250d49ee1d482bf074d1346268927aa85715242c1542981ce128288ec5912239509e07381668dab1adc9e786d4a8471674a114757862203e43ab5425878230baa11c4f90b955086284865c8827104c9d4541f8b1616fa9a7c42309b24d3aa0ec3c51895506e0d590bc896f12dc2a754198b2a1b5c2b3847aa82f0c444e05415862225da185cad30616262aa09c7fd0a9d504626a8b4aa81f0c341f7524d819a49348c6540d95d2060c529520589a648129cac3d12729502e0db842e97af0c2c5eb5237858a48daa04c3d72515105e3018416a5eb165497a54078a8a084aa02c7c308f5500e1e48a66a80318e423553ff86220fba97bc3c125ed204632f928a8d2320443484481a7f2120231bc3fb0c6d3c1678785c91e094ff63cf83eca7f70f2462e53f987fe4ea29fbc5010cb94fd60c290e4a7e71ad435b8d1aa7e3117432153ef8fc6015430c53ed861a2f5a9f5c3e91b224fa63ce856b10554f9e1e28c48a7cb4f9468b83c91a654f961e083cf1ab51e4e3c9911ca4e70a0421886170999418e2f485e507fa418a733c5df07f617941fe8e66930328ec03d89808723013c939424586ae012c1354243848609141c853e380964f4a033c27904f6019c24b53e18c920c240678ee0a7bf0304161442f885e)) (q (ReplayFast.packedGroup 6 0x17e413a82d12aee0b148608eab100620143d58717080a11b431782a100a6020408d8f61053203c47534f6181e23aa2317c28304ea0b2cabb8f631eea18bc14e811b27063922755c2830bf21882150c2a11c8a0a6472142a185420a9c7af4cb98bf255e43b44bdd8d5609d416882cb2aee0b1407a8137054e3a9c77c803d029a4a3209bc2c51ec63ab477e8041026d03d61628e431c9238b471b804701e91aae21e802f0c92540213fc0390c8e1aaa13ad0d51f0632e4abb8f61058a09d4152958284eb3e2c1a985f9087209943b88267001a004402580411d5617442ea8f151c8e11e47c385210c6a1ea431690e304ea3e2c5ee828f1ee609fc1ad836527263e025eecbdd22722f7a31ac0390c694356abb8f610dbb013c16286070db932e6abb8f612b060a9465c44078f56101a65ccf872aee3d841628cb91977012c1ac82649973560472395771ec20b148698f83087a3c54ac28eab08f253d43d4862d21aa00441a982671f1617542908cb904eb0d147c0833b06b60d947b980550c1a0a3c13a4cb9997632e42d0932eab0b011c86a4407805e10f420386110a3e11b40d1801d0919560e7bf86831f0d56067c395810d063dfa09bc13725195606abb8f61058a4d061a99340aaff0aac18a557d88da1012abbc63b2aee0b541678f7f05b23aac16286811f0a55ee0aa831a865705ac19540f5816603d2abcc7ab0c921012abbcf87059e3eea134c04104d11db63b68620aaeb0b1418d55719f7610f47d746e3858a55d2317d5732ae20b147bf862f0dc6196259fc377067518be75682cd1ec60b14302862f1e2e2cfcabac35327a52cfe7cd932f009e3e4429089cb0196033c59f5573858a03c2ab8c2c52ade03c4ab6556faade0b5c1688f7eaadf3e241648f96aadb3ab475b82cb1d5535c62568d70888f1e7c411914f088e45baab5c71f01ad55a61179100a7431cb40e4509987924e8229ec53d0a7642628b8c75910861d543e680f90cca45c2aaac83b0ea21aec29f90ee80eb018c089400b80ea002a970d55525c116069308581249d559e11e8239036a48ca84dc3c5213555962c9818307821d7aab1d1f90a9d55861e493a52285557e35d86eaa54f4a9c958555d83ca30841f585450f361e748858e6514961ba2a79c58d01960c14a79555b830646b2aacc3c92341555e95c912aaaab1f443e384d0aa370f64364951b0449472e8e586d689031d243a687c3106a1b5c2b38480aaa7510c2b592f4aaa307dc2c154978b26525a417c7d50ad620baaa7c1812a9e07fc3a38e65229e1e740e4812f07dd553e096812b2a9b0fbcaa5d1a303911d062ad913d226605e41ff87408813031c13187a9081155262c9818304011d063a081c8a39f473c36b5547832644eaaa2c5a30b0544660f29118aa871d0c732910b0fda1ba429b85beaa8307dc0da822b044554fe0da822b276554f61ff817908f953ce9a585c0a8e703dc08f8229077a0faa9fed4732a3918ce319846a8e5b453c9fe46278e5a1e8a308c5f329e509ce308862704e5173631690d9218217341974a4788ba291c256553b8b42102c24e51bfa37e16faa9cd11321fd54de28691390a1d54d62338112849b093412583a6aa67146c19e444188f619d422047938d461e4a4dbc303061226da05ec0bd022554c6756811d1c91519ea338b6f077e2dc20dcc5b5037106de0db90be9f970b447e5444d889a017c21b544f8bfe513aa97cc4f16e60f2c61f54ab8a9e18c4a554c198792079435a90fd0a8a364260acc15181754bc60586f71832304437c8c1722960dcc606552f8df20cfc1dd552d8ab64b8aa95c151027608828d5c593235554a611591c4aa4f00ac2f8843d0a42101c944d2890c4107560ea854eaa2f0a94a8b551985d24d029b2d51900cd4a962fd82d926c9203e0da822d27651f162cc80cd1e1620cc3a587c5254a0812406c66509c61ad4406880f2a4b1f1c88591ef0a821b9aa50c5992941548e27485c0a66f00fc0d150d1a1a24b42740ce81266d4aee0c092baaa43060473548838d760f3419188832199425635b9094aa3f51fc1f552918a6e4a42a8ec3c307d1397e72f85ea899313e4264551b89821bca4fdc36f13f5531e35883c7291d4dd62c5855928fe45a23c9c6b706461e4a953d4ff0fd548e63cd94c7100e442c29b92388eef1ddc86651b5a36a4e943f54a9b8ab252d41f449fb8de617b41b649b987e64a9a355c5fd0d5526064c089b900fa01dc4fd498193022a6a40ec62526e91aae2908635103a1aaa7b8c341068a3dc2a8cc36b056d545e174835304cd545600b800f0141062e0b5818a8eeb1a5419442b58bfe0d1c01b8256820302c41d081010e461dd2139c273000a0ad2a89c3c90ebd45be2ad916eaa230f44802482b8c8a166435a914710561f22377c5010ddd543e0db822b020a0882911c0970b42102c37e85052632114c0c8863701c2488a455c4d511551c2e0b585210d2a062c38586a88f5f062c3d78408a4cb4994288550d80320074089550b8b0e16242c68b3ea43b079490e85c0aa13165c2cc8d72a73707949cd52e788ba134c32292e70b8142ee11790baaa0f46949a5d34b026143a615890e904e1541628e85170345540e0298029023a0202a80c5f30fc610143d58768a6ab1384a6444478a72150c223532ba6564d540df8228906f1ad41e481e51842) (ReplayFast.packedGroup 6 0x22ec2d8920d11520efc9e888b90b22144c35b83850bca17a40f5879310164b44a6786f70d9d202e2d58829106a1ed43d2845d07d622cc188936310a11e4e2c8879287c72384ac0958907c60fe440588bf26ba22e483d87eb2216229c37a88c0914f0f0ca6f480b91c25604ac483e3114e202c9de81a721de045c3f5907b2b0a1634a9348a78782238426f91b490170f0488a958287c7162c1f18429878207c4a3243e390161adc1fc80150046007c00d935511821fac88590cd115248342b783e32266229c21488b890174ef40d383fb0a3206e400a8023003e006c40588a9077e444c9aac58b26b217049aa88b1099e4004428480b8782202a9cfd359273e1702ac4c21710c94e7e43784cf273d561e2c685872a4d561647084df0b81560610b88652aab16dc0da93aea2af06d49de4217a2ae085c470453d8786555429e870ca9bf1aec33286ea842f464c44094df042e5604ac186bb2afa44b4abb558387f2259c9ae8970aaef0fe4abb55818aaa303c0c187471cca453c3f692e321fe53d4abfc96f122a070497754f5981e39943ce951ca9bf085c1fc80150046007c00d8879118222f41e1935d1172303ca62ce65254f1e741f44217842e4a9c43c94f511721fb49e890ff11754a9e35b85b72afa4a9c00a8023003e006ca6283f90b3255fca6f90ab121955fe8a5937512dd55f69e892eb12ce45144864217910200540e380230a3e067435b93830b22155428985e9070a179436886cf0b5607ac60781830e861d1c732910b0f6a453c3f6845d25c643fca67821725d6537a10bc6b70b6e1b441c2851925d6242c48a859d07861bac831865f25de4bac10b89152af3199479154cf914e22cc45d83e30b3a0a828abd4cf22ae21e437a88bf29ea1fb487f86f7117553d61fc8e65181e3a1c85588b8a2af0fe41e091570dee53d4a9391a12aef25ac9ae8960aa4f0fe400a8023003e006c043935d113953d689281170fd65594a9351578dee07c41e09157224a1d4473283f9112a303c74390ab12c1533ea6786f72aee53d46078e650fda41ec37a896aaaef1bdca6785551102303c73287ed283e23b2a93d07b112953d637a889ca5a71a9c969881aa99f239c1fc85310dee4bac2da93af034e05e41fc935d22661614a6f94cf12d6208444e54df802a008c00f801b1222555c04254cfa6ea22548958c1d22d1531644a937501094f461fc93a8a25344a48ce53938d864c529c1c55527e94cbe9969140a62b16dc0fb92b2a6134cb4a0452ef8b624eba975c5b7254f07049d752638aa6204a3cbc1e524c64a6a381c7030f2d499e16e83169c5b17c421e8634823f047c7165245a83e14dc90851bda27a310a8a8d31504d5450e9dd833aa247442c7328a4b2211441626f8665254d43a62ac83e90f361e7c3d1910b229e44c497581cc8f1b0f34358878d21994356110857f227d43060d790c0a187183487450c180f2156c8de509f86220f1c7c09142a1270604aa6509188ae116420686368d4b525caad85fd0d49421635d8efa9cff461c0fb94090d9239fa841c00f04d91e363c681af210531ce63991a49f1703348d290a303fd3e0e84c9104832f065c89e478b83621e2c9e14f6989c63da27c0d10b0f8e199427194c481a7448c0694e7f904e39fc1d34f69879212ca7b0c4d50c8a1ad478586652a4a20a23dec7bd25a13d7e0da83df044512ce332917101f212ca3e2c64509da1f12109c1ab01f20f248b882129df745dc3754ef9830a467275ac55b21213ac62c991969cf739eca674eab83ca1b6239fc1e5250a1cfc1074cb98a3a4c22639d0a323192f7684983a68f5f449c0e5476d8f0a4212391c03f24891c2e607862fa24e45b2308c02f0c21124600d8023038a4eba203c50509450ce62ac8824862b15640d794c0854f166493342a1803e008c0fe92b2853b0794409429980ee470a13fc59329bd09d60f281ab231d05360f292ee826f454497140ff87260d2c19c405780ae430407f87230ed5012602490c2804f009c13a82d1059655dc1628137029a3ac463990d2829b0d4c95487710c0e427a09bc14d1ec63a9c7b481370d023dac24880f084fb18b43f1414d9eda0d4c0a68f9127a23ab2013c27505a20b2cabb80271eda3e540a6c353054a1dc475a40f58a4217e40b5870b0c961eba013c27505a20b2cabb82c5004e10f421d80f506a605343b88265008238b20a6c2a50552392207acf631d4e390cabf814d02aa3932013c27505a20b2cabb802701ea3d8c7568771067e0d647cd827f1e2d03d6013827501ea0b44162813b05320994a8c8267001a38b42e8827d0d563aa214cc33f06b23a5c13f8eb882770d4c3b840f584ea55dc1688ea701ea04de0aa86811ed503d61628027062903be09d8314804f17e413a82d12aee0b1414180ef004e00bc09b82a10c1a03d47538e43029a4a3414c8ef881eb04dc150860d050617e416882cb054e0a6407a4137850617e416882cb1ec6392414e81371eea183414cc76d218103be13a82cb2aee03bc3068299054a55dc077860d19710a667b1829b1ee903be14185f904ea0b441659577058a18bc0778f631d5a04dc02380f51f36549c3108f1710060d6420340ef8c5e2f7414185f904ea0b441628eab05323aa477d8621008e02cc09d880301de1eacabe4eabaaee18bc5ee8cb9853e3d7a317c2831972)))) (q (q (q (ReplayFast.packedGroup 6 0x19947ab420f810a2512106c8db010a06e4470820d041e0fc437c88f1088316547b043f1810a23b2107c3fd0a32083c117822b1252256443994d910e222549da93ab12c225ac0c186b521ca452c47d83731221083e47686f922aa4bac4ad914b1215034e967879e810b034c042820d90c24cbc47a4085810a034c46f88e109a6162422e820d11f21ac4332925e841b4bac46a83c711b503ee07b94fe81a7021446f81b911ae083422088a502361bd4470932d28124a2c1de88f10c8a134c2c4845d07e2170497387eb0fda1fdc08b87c10f4a083c23d88db108a235401a948928ea41f407e80fb03da034a220c8e1114a134c2c485c10fd6236ca6a88f4841b021426888e110a616e41fc83fb0a1a0834368849101f222cc447844108a222c2248c20d0b72143400d801f0222238442984e10bca177c37a866b1e1e1994460895d0472135a106c5b90a1a006c00f811111c2214c27081b90bca175c32a84d90b7a124478684e110ea4f7c10683bd102121d64598645117d16f62dc86fa89b3175c2f28655123e24ac45680f90c8a3c32268c8db010a134443088e110a613842dc83f9002a179400f85df0b7a4d74a8580ed09b2143433588790b821fac43a890b078e3e0243ac4e110ea220243cc015003e03b4270895d114221d60668e571dd916f62de920689a321842de88e10b720fe41fd86f522ae4504286895b10ea197c2ac84d108a225422dec8610da216e499786fa810f06d400f801b010d13662db9101241a08f2042c4d910a613642dc80852aaa08e4aaa88e10b7a069c24884e10b722294438921d110116f647095550922006c26c801f022236bc9d7449181f22292043c11327650216432849109b2006c4308087003e4d542ac88e109c216e443885bd0fde453c00a802329b2067426c801b013e143c04281af11ce21e48b7888890f31fbc8a794ce810b0054011801f00362424042890d00f2060c71f44918b72124426c823c8923021c97588610ab2238427085b907f2005401183fb003e006c43894d90b7a06743f7914f046a21e4248808490f315641fc83fb03062434248c1af226a115211ac8e1265e4cb472b8f22810f218426c85b911c20054011801f00360444a6c8235033a021c43c88b9030622bc6da93090921021e2ac84e10b7221c42de87eb022e0fe400a8023003e006c07c81ab24ba3bfc77b81e5010e1484783486380f2218a48ac6650d621b9a431c1831c79136626c88618372235a26cc4d906f223842dc887110c22204a3287ed1cca53640f288e725722192430d4bd2236136400a802310f221841bc886329b222e40ce8183115f230447085e50bbe19acabc48a98c3e2922430d4bd09b216e4405c379046d136688d85b911c20054011801f003621c426c880b09be228404283d10d6222a435a90e70aae2182454c5b910e24da4a93480b89b2446c47088a91016079448a958323d20f144a6480b8b7221c41fc880b122619949ae89071f062432405c1e507a24efc91a939923d2155c3f5939f20ca202a454c4d903ca446c47a914d11a9136688d94bd11c20054011801f0036230445488af0b7221c41e392cd20ca22c421184d926b21fac3e3910b2649446ea5e911b11494b3643c886329b206bc96688b8a9b30fe49dec5a12265083e0f2820f034e4ef288dc5b910e22384996940911b6220446a908909be446a430c8890ab2419443054bd8bca177ca5e866f2281533e0c192e2a97b16e41fe8519276a1beaa32d0ff273d511e1fc83fd0a0e167424f53558226461a95cc58d232d4a3e791926d8b923d5a903c5e50bd2177c2eb88eea36b127424f90f781ce195a26bc4d7251d43a61df9452a1c34ae46075063878643a2268d33524de1342220c4df25621fbc41187ed0f82161c2ab842308ba1004220926c8f7b1adc2d5845d0f7925be117944683fb03e435d84e303f9253e1fc8179030614c44b348f9a5d6235245ed4bd2199223e1fc80150046007c00d88b926ba22f2438c793112a16642c9957690170fe44a7935d12a11e4e2c595868eaf23e48d9894c8d9f08bc8aa41b98372236a29ec8a112ce1edc4ab42a1a7a2250a10bc6f7129907f63ac88430eaa1f3433283cf29b212c20dcc217037207f415086f910e90a8615081fd037216c490686f912250a860fe81b92b021e4c0f8838511c216ac0d8853d0d9e11743ab907d240e0a843a847579c662272367c1b10df207c41e0895b26c63084188885c854316c42cf82a10d661af432195828a7b0d6c2d8849083fb06e4ac0821711c214f436885b1070a1464011801f0d9e21c42ce81fd10151b3e2ca8f610dee21da29ec1b92b021e4c47086cf0b6248341c280150046007c00d81fd010a166437b86b70da216c40f883850b56146483189150b3a14f422e890a8d9f06e4ac0879311c21b3c0d886b703e20f043ab888f253653ac3a883071cca45d487888c50719223e44793631099231635b859925ba3a1c36b8031015a035c87093908d9f1adc0f885ab08ba1b3c321875120f91b3e36885b1070a17942f486f70d9e23142cd82a0918b16547b0896687c705e43b341b9842e0f8c43995810f26238428c83fb112a38cc48881b912de53543cd8375281e2312877c6a321ed22ee732912a90171bdc831479387c622ec37c88e107c6085c43188790036007c00a8023117a) (ReplayFast.packedGroup 6 0x217407b908b1101005604283fd0bca0fec2ef88ed002a236c088866d10ba23d426280f7021213fc45288dd299a4d5a088c6f511e20054476808507fa0fec08888a5021244fc26684c711ba197c26784fb10f2155c99388df0fda1fbc3f887c121e2453c40a92d10d12235c0fb953f07b221dc1148865087a223a088c8db002a23b404283fd07f604c446e84ef0caa237c27d8111098e220446b80f7078212ca32ac5d70bca23b4478801511b604c446e84ef264e1fc440a87ed21e21fac08b808507fa0fec23692d10c8a195446b879310c6133432f86890c3e21d4461488f834e073a43bc645283121d61fd808507fa133446d86f110ea0f1444a4863810a03dc25d9475281223523c9c08507f20ff41fd84c7098a3ed482f865f027e1a2421e8e82826302141fe84ff244e400407b88650ab206ac90f888080470c240984015802a223c47340158a3e21dc46e8853002a008c00d88810f26219404f819d047a218a3c9c5df0bae17942f488ed11b621dc46e880d0fd6442c08b879311ae02142d983fd0a320fec90688d5211222948ab866d11ea13149ad8511276a23ba43bc8ed11b602142d9888f11ce41ec3f587f7022e1e944408877241a420446a88c32112466c45283c722ae23d243bc87711da223c473907b11021fbc8a78551002a008c432819d047a060c78b92e3063a22561bb88d4911f23b442988db09ea0fe49ae88f1299222263fb88878f4a4ffa3c9c8ed10a613d444388890f261702444c87710a60fe41fd87f70e5e222407b94d7026522263f690f1010a17942f485df0bae217484e88df25a21bd4477488791da236c43b88dd23322032442c7a507dd044604283fd07f6131c08488a50bbe175c2f288ed098a19b407b83f911e246d444085770b42239c2a890ed243e23340d8811111a921e604284fb0c8a237a43bc8db0622214a43ac3f920a60ff404283fb098e489c46e843d1cfa05647d54075816604f425d807490e70f2491c4871a8ce54ba437c02f2a01095601d825480ff00a403f42358aa208d2436c5991e150a862ad82a090cf1554aad481d86864dfa1b1c2cb10390cae1a2832a81ff0d8c07f48618aaa525a31ac5fd0c69217e2c6950890bb399c04248599ce2021242ac2f92699030606094008cd3168485746678cce19a2426c55b24592116271926890631b248f248118b6650aa406c55729051f4e1e4939486b30d64025819a8f97077c156475989d6541a2b3c5970eb215a42b3917d23191d662cb80cd08fe49343e1856b10621b5a3aace651d7e07fa34cc1e5286d18060da808f238d09be365869884ab18049518254800b0014001826f20dd190e16a82d71d4d1036208840d0b4d167e2d0949e850b167c1428fdb051a3fca142c289050a40c22cfd0091ffe0a4c7e345918b6e160c2a582228a83092c007801f017642b229ec5fb26cd136673b84d789ae19e433e8fba89af3e5c33a8f9489a314c42d344b38b1a4e6a07ec0ab01fa45621f8c6b528b90a8626e87ca8263032c09842358306485a10bc5a32725083eab392ae82230f5c364832d0bca007c93d4085810a22941f8820f042e0fc4088859d041e238449d84d5041e0fc4088859b1286221c0f288e10b56167c4a486b50b3a24ec22e864310761f2433291ef0a8248fa088c6e5041e0fc404288e10bca007c2ef801b0cd6199411a811110b203e42718f04846b16c41508235241a29049b18907126a544449d42a187f20ff41fd84cf09aa136c2e5893b096624d211ac665054221b4443851f002a008c0c1819d251d083e26883f10b6208d4906808511c2179400f85d70036083c26b811110be1be407c84e312e213644ae86550c8a3c342e48f0289b3217c43b8015003613642818957013e01e42e48e3689b308cc78044d78bca175c26b895d274e511c37c90f689af21dc26a84d70a124f4429e44d788da21dc00a85e50046175c37c89710caa22849e8819d0c8a253c7aa44d191c23da442988e107920fc497781a709a20f2494d888089a319941fc83fd07f61d543ac87cd1086484c37585410d6a4c9426784d509b61be44ad895122aa1674259ce6108a508d611a88d48923138c259421183ca084211ac3f1041e23d411a888088f7164487742358bca17a42ef85d721121d64421935b0df223ba107c6f707e1021e2719170810b021404388ec841b009c7cb41b9819e3baa043c087045a4f44975820f041a021447085e50bbe1bdc33581b90cca08d442a89cb108e21341e386b1035e431c37642358cca00541168023033a138c9368865213e22140c1890c83734f4442f957f1142259c43b8311129e1554069d43925c5021e107820d010a06e437c823508f60c4437b89312afe021c43b81af09224c5435988a107de034cabe449192e200542f2801f0bae167445080ed0caa1f4c4ae447b846a1be497581b908f624ac48183c726b6210c3d2943a88f71b9411a86f925d623842f285df010e19ac23d909f122511ee18880150036203423d91cd013e199418884e307f23ec4729849110ce21bc1e3843d1f022942248c079213e242223dd09f121508d637c92eb10aa217437b914b10bd083e106820f0372247423d808710da0054011888727a2250c0ce8183046911ee42c88e109c60054011822d10da4f440ce88871286060c47085e50bbe1bdc2e4894d0cd6)) (q (ReplayFast.packedGroup 6 0xec0aa8dba8077383403a809d007604fc6e5403b813a00ec16280371c0a17d41a382590ec61ec403a807f00ba380431a843b1c0605646e5405d80ea00ec2be85790a321474021818f1bf2092402e80df241501fe04e807f00e9027601d82c5006e38142fa834704b21d6c3168075031a380404e8df9031e0aac077418f9c0a1834144807500861d6c316803b049e145c6fe93711b62063c20e844f0d0e380a0c7c5d90c06175c17e40ef9c0a183414480ef26e236c2077c075008603ba04ec07500860a8c02e86a90139063601d82c5006e38142fa834704b21d8c3d887610e6a1d6c31680750a36145c28e85210cb618d44e58439031e0a0c1518df90c1a4dc46d88255248e00f46d080cd031a001c0b591eb1bfe0d6c14fc34b0675095603a82a30556093c3e58dca831f11b428b89cb014a54540e3818f019a4c146d04155847e01d2077c6a927ad01fe0ab8dca80eb05546c6802d1c0a0a5415a87630e2e095408d8075087210fc07780791c06368403f832b1b62381c33a850f0976382a03ac0751bfa381412a811b1b1a00b414a82b50eca1e642fa831d053e1dec6fc42559b1a00b414a82b50ec61c5c38f80751bfa055401d82c504aa380c1798e0b0766020402980551b6237e414f85ec8767363421c80ef1b420ecc23680d7015636c40a492c2876710e43c9851085e7363401680751bfa0a5415a87630e2e095470182f306561792179c2551c06020402980551b6237e40a48257853e0c7212ac43f0102014c02a8db11bf20a7c2f6861a80eb09546c682ff00ea095c70240759b1a00b414882b50ec61c5c17f86551b6201d46d08129010201546fc82f31c0901d66c68e05052200b415a87630e2e19546d8875b0c5a19f470580750fc637e2179cdfd0076093c17e910f0cfa382a12bc03b049e03bc19582fc82ab05546fe825704ab380c3438e0482ab3634016803b02aa0a0c14f82b51c0a37e43b180550e2e095c701843f0d02095470382f31b410cae28b8439087a3804247841682ab055418e42b580760b1483785ff1c1905560aa82578b92372a0aacd8d0a92380c0aa8e0525fe2f3a01dc63f007505566c682951c0900ee195831b02aa302c01d4155865600ec0aa8da104ae381416c8e070cb245542838157028a0eec7018d8d1b620cfc21f86892a05095e01d832b18160ad46d0825702ab15c40aa81510b95095e18d832a81df145c20c403b865600ec14f8df91c0a0ecc6c68e0d0bfe00b431f887704ae1d8c38b80550636046c040843f10a500ee01d863f178a0ad46d083b31b1a00b470685ff0656107c12b87630e2e38140778db100a60c7c08d81550eba02021d9c63f00760cac1558bc5056a4e5c6d042b585b21b7c703423f8a2e14741aa93368077381401d8e07047e1a04701423f8076381c195957b1b4200cc16c832b1c0a1bec31f823f10ca38342ff857d0af6146c28b851d18222f1483782ab053e0df41c083770eb636346fc83b3149a0cec31693731bfe0e9c96b834307b22da201dc32b1c0a219470685ff0076196431f846d0b9e380415a8e0308764a2420242b58656219470685ff103a1ec43b18805056a18846dd8439087a195c6c6481d8cb618442028dbb1b1a10e432bc2ab02b6077405245cf8cae196211fce05047e19642e786578c06123c32b8e030c52186e33d8e0a8b9f0cac31f8e0d0a2e38042e7861b180a1a8c2908be106aa36ea30dce011c0a3834195851b0a3a1524155837d06ee363422a833b087a32f41a18dfe8b9f38047028549180e0aac6c68455087a35a211fc32b1c0a21947068e070c36173c31e823f103921963068df9053e0c5a2e7c5170d3a1a5434d8dff0696333211fce0d0bfe08fc2e78647119120761958e051c1a1d6c40e8289052a37e46c693790cea382a40ec2b5254a36ec6d085df86aa177a31fc32b05060c5a30dce071c0a383460b82d91b42107c669834b1bfe1a544b485ff047e0df440e8c07103618fc30d85ce90c710f4437480184fa37e2354c1df1b950cae7068dfd10c60b4c16a8da11c0e2194195841f867e0d1c2ef8dba865700ec2ff82570eb61d848718801083e1b441dd834b06aa37fc1958dba883f145c20f8e0110f20d2c1aa8dff1b761a5429086a890f3145c20f8e010bbe36ec29086df199d218e4318e0490ef145c19f8343068e37fc6dd944506ea067a431cdfd10c6305c36f88758d06381a432c2931c09218e3688862865747d419548639c0a0a4c5e2837d077500ee28b803b0066380420f8da090bb18a433748539c061e4e0ae8dca8ebb10fc70146898e2a1d74a278e0c883310e421e843f1c021064701465580a6048c04045e58cea381a2efc0452a09175e01e85190a3a02cca2a45c58b8a0b4c16b82c91fa517162e28ec3058e3b522e2c2cb05aa3aea291c5c7047113fe16982d71be1133686f9132898b154c29144bf897e13b427489fc897f27e427a8d60896716cc2a484bf0b050e96a54851087470e941d14255805204ac040413186222732088cf931f223e547b18ead08ea10ec12a401f94063b6a00dd4a50b85005600d86f70029006e46d81110e561e8400a885911ea02141fd83fd0bca177c33684c509f2237c429801b003e217408785e90bae22043e288ef0b8a4e4ca8e88d68223005442c808507f60ff42f285df0cda131427c88df10a6) (ReplayFast.packedGroup 6 0x315a0d6c32d0d9227ea0d4ca6112ae16e443281a92202461c1b9823d01ee042487f87eb0fda1f1c7328c35191231fc0c087f909be480c41041a992ae0dcc2dc823712ae2984432855906b6067c4b588e307ae30d487f87ef229e1fb473285590b1a060478d81ff039a46fc8ce820307a600a40d481ad116e22d40f4870291c72ef466882751b0521961d590ff0fee1e943f7914f0fda39942c68377186a319447188e517aa0604a1a886492d73194aac8b7892d3137ca7f49618fda53924abc95714c2258457a496781c246ba4b0d0ff0fee1e9463283ef061a0df45ea495d85fe01b414b8bd506a60ab24adc54d24652566a1b856b2941002e31e800a92af187457a4409878e15641f48409228918765308c4721fe1fbc8a783391869110e33293608813157ca3f43a3a7fe1e84395879f229e0c4403c83a322de072409a84430c3a06a40d6817f08111db61df8fc322d214e429b876d0f35254609683ea929f0c448b9494d8d6e22c24a2c09723b905ae0f590950b3247dc74392dd235205aa311c1ab07921ad460f869d0d421e6c3ce879f21fa364408b909921e2453c29b86af03da07bca5c8f0b039e46743118053005647ea4a1c5592226507a223d17722110e8e03c844707dd030606083a28ac7496c2b185468f7f199435a85950c8a1174a9287bf285d24ee1e794de9153156c03e88a8926b320c6484931845a06d40f0492b8b3a460205ec0650a92160c25980bc8d2f16dc19d8337288a1a5caa845eda92629a22bac5ed0aea285a494d50b0b7d247e2ac91be923b02142d992b292270d1c81449119b6e37a41a28df4921b37ac6dc83451bed242e9c6938502bd242677a83451dcd240e2b985770185163e21e8770898b163c262462f83ca06ac31795488b5716ac9f848df91be3ca247dc5172a8923e60138f888c8723e43218f6f05a63ada47ccf63290a3ab22e2d40d18690b362e282cc817f02fc11048f5a3e24d72478c5a30a5923be0c48181156123b679a82d71d35239e80b8ed705ae408a15ec2bd05920b447a042bd9d3a0b2c75242bb857a0aec2e9908285830b0487a48e1879e09fa166c2cd11c20b647e548e19d7a0b3c76548df91920b2c798405d815a017495248dd801e4cfa46dc1d911af00fc0cd42c18ba617548f382c091ab010413248cd859e3d02464cf391e6a0b5479348c585fe04bc0918e90918719ac26c48c189ea4d2c83a4005800a430a45fc8330e9607fa45cd0d1219922ce2c592d109d24a0a458c3bf22ce22be12a83e8915b45d484a441b883614c2452cc4b0dea313244ac4ed0c8a11fa3a7c4630e9d223e27491f29103292c36b487989d621d43f691a490ef46342b4907707fe14c243ac4952a7a4d72437c6c9074d0b362e28fdf202a0b34770486583fe080c0e4802903d2079c03b807122b121562cc84ed019a191423f918c90a7163440ed1bb20f5204e1ca908f219d2006ab7956c8f97166490747b1a752457416f44438ab6208c8a79253088517e62fc803508091e4e05d81128c0b3e4c72681291d6509a630282ed04d2123c22b90dc8ef713a451044779b8a11dc6e04771851e1dc23bac5a509451dc601493ee8ec7319c5bd8c37190e312478c8af68ec33be461b475d804e3adc7c482cd1edd1cde2d091808e6b16848ec471f8e3e13bc636471f89ca13ac4e346ffa03a3bac1668ff4887f01543f1843f0056186223fc5690ad6472c23f46a983d650b2344d2ad033d19e60bc875e801b0034921429983020a6232bc0e7094519562748e8125a118fe9be861ba5a223122ffc551102517b60c481811525179600792308b9f543c8eb4497892e0db205cc4ef017115d60c28b288a3307c4a2c444fa146107220fc58d268510762c687f4883315641df8fc2882f0ecc1f5416b82d600c439b877487670c444df434d8d7a1b241da432b81120782179c615086d0ad60da822d04450a8e86493fe84b316642ba8e6520f109563c7879a84931474a99423f8cf221b20c7c6bb07860fa487e92910f4506361b983de82ab371471485211c4103d607a82930522364a07acd8b052e37ba077c3a91821027628b8549218a105c021845680bb1d6c86c9390807700ec6f0809d008201746fe85790a36145c28e85711c0a03bc70080f51b42383411f8353055236ec9ed85211c0e129423c8c0119860a341a28df91bfe0d9419d40f5807637841a9803b1bc20274154877081df00ec6f0860701de0bd437f40ef8a2e00ec6f090dd013a113c1c885790ae2128c17b835323e1027601d8de100ba37f4702809d05ee21d204ece05013a00ec6f083531b1a15248f88e0108aa10f407a93e31c1a03bc6dd40f59c02368402e8dfd0af215c470384a505ae308a077cd8d007637841a991f11c0210f402e8dfd052e145c2908e2d17fa1ea414d8800813b01746fe803b1bc20d4c972887480ff145c28e948c80bb00ec6f082e900b901d621c90dc80bb00ec6f08e0d00ba0a9401d8cbb1bc101767028dbb0076378415290d31c02148402e8d8d0056145c2a4854b087a11546128075038e078403f8da1008e21541328e07067e0d3407a8dfe80ff145c61285790ae2031403f8d5f093e057418f407f81a22cd203ac54900ba11546c68e01087a15e428b85711302372c0a8815d1b42380c24f84751abd017601d8de1268200ec1748de08077))) (q (q (ReplayFast.packedGroup 6 0xdcc19e42358306155411a42258dea08f42da851f0d920f648a09101210e4abc11281a7053e12ec0c183f3104232321f9c1830b26130487f87ed1cca42a487881ff1496473c433429f87b2421c0df9313255e44040fb879310de4eec14f40518dee014206bcd291a3e4b8469240738bc619ba028c76100a201cc1f985510b2616fc3fb87a501ae29548b48a5681af15442c985bf0fee1e9406b81890bfb294c1f7830d06fa28da06bd1410cbe1bd453287fb0aa2164c2df87ed215246b42fe83ff21e239943f587c70236292c0ff820329421b5c06280350ad207a431d864501ae1c743d68405276e29744c08a5e87e71d840398a62844b07dc84382250a960982039c0510aaa060c0398235846a43fc3f687ef1cca453c60783d3a5c630f211acc49035e1c2c62c40738306155402886e50e0643fc3f7914f25c6229411a859321fe1fb485488670bfa060c2aa87ef229e4b8c3fb87a5104643c473283850416046c3728a4b257207fca5086d703ce07a401a864501ae1c7438c87ad0f2a101483f807322b61a0c1e983ea80e70fcc03988cf04c51c0e37a8c8d00a213062608c488c7f0424a2d44c18aaa43b40578647186e0e3e1d48c148653060c2aa859325c602bc39d863b215212841ff8866815f060c2aa859325c61cec04ece6521e22202028c6f500a202744548a6b09821bd453285510b2616fc3f690f11cca1fac3c785a906b6046c28990ed125205f40c38a5703d6358488e86b726fa1a6c31f87b5071e02bc3818328925315442c985bf0fda43c48548e6507b6070410191ad149607fc0f183ff12521b5a535caa5154e1544876837314d522a604e8051098215442c985bf0fda1bd427488a91b622992454c5510b2616fc3f690a91cca44ac8d68db7151113060288a62813b147c1b98df70139014628f818300a2027426086f5115243fc3f68e65181e316c2c990ff0fda42a443383ff21e239940c183db0382292c95c81ff0dae078c494c0c50c764984114891d828e1282454c6f518b207ac36c86c786e637a22d3c4db1151130663c90ff0fda39946078c52813b0f6c37a81c128de16d41b981f70d9248cc84391411cfe067c09c8109028a04140818147010a20c41988025013a098423b866f216618a417e804f094111de30a854e84c3169c260409d9b7a37043438dc280a3060c37a851f08da169c02881830aaa1bd404e90ff09d21fb43fb92151cca1e946078db706ee503c5f7409d8dea3164607874d106a4b44646405188da0f6c37a81c128de16d41b981f70d9248cc84391411cfe067c48e8139020a04fc0818147098214746cc8477004a1b1c04e826100a11d8637a86f712521d846fa8dbb144d37e67198a789b7736ec2a8948b29c936ee0f28a79078a36ea6fac9290ec2289c1b98df49bef06242e24df594c637be9d88a52977f18fc1c64b8587820794a6282028ec31bdc3b08b85030615545bd90ff0fde453c9718b6e970b08dc3b081830aaa046c37285930a3e0d6c1b9819f170a43fc3f68e652152303c4338bbf076a1c641eb879507a63c6a5dfc20303fe0eec0f48035058a035a5c2cbbf21da2e123b0d2bd0dee1d841b98deba13634249f394fa8ec307940c185550b26080c3a3914f0ec137a661b86a3191924a637a89289b9738cc52a4dbb94aa47a4531473d8e7a4b8a494c9291b76372a6f0d2590dad372e37b8b7a9b7724a46dc86f714c536e60f285930aaa060c8944db7949607fc23c801a9b6343c43e086451b6124a6274851f08da154449487ed1cca36dc5138db916f936de28f846d0aa224a43f690f10f823994a4a8db714c936c66d886d29b73060c3228a4b003536de32286d3250a36c629094189b5f295ca4a8b709b434a7408680249b2701e426e81329b1b1ac4455406b820a01aa6c5c1eb21d135860f582048e670f64107418ba7221ccc0c54d5fa86a3074a214cc3a1fe1fac3e3930318fd31b6338926c97c316640f586b7077e2f848b488b10f361e743c78e6521e242541c692dd23ee1b5c1938625015a19049694855a7fe307442a4c258c76474a611cd0322963602603d569190d05ae8ba816a980302f42a743a389e60e8a5f0c59929464644a1a4bdf802a471a456c8ad10752f3e07b875887e307941f84bc58a1213547db4b699916199463f45678c8a13b42b34a51a1e23994aa94a4d955e107c66741fd83fa49f2524c1810b89280e35885628e4f07fc393813486df0efc191825587ce09541c541a983520de41b741a98352311c632876d06de0dfc61a49fd8d7625424fdc58d25b10c16065830528a525460f5858d221222f4aa18843040a1e944a8494f929e4b624fcd1b71aad271e1bf83b48bcf179c012498189f612823bfd40f17bd1c0eab5877e86df06a43818a61083e43fc3fb87a518ca30d41b783ef061a2f524abc7eb0fda1e3c732816ba1e205aa472c3c312851c0e0d48c4714c2106463241a983522bd2106c22b220106a662b81a90e060de41068c6512ae2de4a9488e492e3311c4b5d14b1911255e645895707d21e6c3d1910b22624914644420d841a2394632420d98ca0eb41c083170e8a0c1c5bc81b50456421c1ca86df0419255e1e38c4691cb272c471c58d29d11c0e38181a8916f4a043d148b587925222381c3790e052196645911919111c0e632832d9c66311a0d4caf50352) (ReplayFast.packedGroup 6 0x1f1418886b50b5a164c28981eb0786421436a945307d6198433186650d361a7c063879b0f1e1ed412183f708c11306200829d015e13044e183c316b60dfc4df44c19386186c4bb44498e3a06da11fc6b50e861d3411f4401853a014426089c7177e0ddc2008a67178a2f6a200c18314cd0a7614e86950d7202bc02889cf0622324436c840116fa30e420bc3c903125572200cc91238228cc625407b89da154c03d861f08024d243948448854713e4904429d8d2a1ae40578593053a1ad420b8311106e53bc1bf872d16da1a8c151472d8e0e47041de8b5b1859105e1bf8417134626844df44178e0e47044c083bd10862d6c3d28416853b1a541bc829c898302bc02889d0853b1a5435c80af00a2274418886d90e5a13040f294ed193e0a7444092630a721d443ce8cf724ba503c680923b17d113062608b868e5b0c4438383bd07d61e744408c3a8db30dfc34ac051015e1cb434a8a6500a202bc39686950306273c352cbc506ee2f6234ac6950d4a25dc3e2837314a6297487688810a6e154c41d8a5b247e197c332916114bd1a9635a818327061a945e2837306ee2f1a352c6b527060dcc4df469594ce060c2aa90ed13a20c445c4837306ee2f92309c5930db10d7e2d68513035e155435892df0e721f741e387852786184c8bd835f0d2a1cec854910b0b2636bc35291088e5b20bc53280af105e014464888a90622312c1e3872d25bd2f1603b8bc3aa964ffa454c98313ca0f1c454482f815e20bc35a8861062253bc52a818327062e246168b9b86fa2f2245fc0cb117e5282430d14b138120be0578051189a2e6c4e846d98db220bc4304bbf989a2e6e53381830aaa08925c4c0772a9922060c4888096e30f0c62d4aa587863162519cdaf187126069ad89c089830c44260477793ce42244da46ed8eee466a06bcd2917de338c332830d078e1ac437640af815e271c06b45ab8416452c49a4525a366334a06bc525130202bc55280d7151207ac1e185ab14664e9487c45ab8d761bbc1178aab22aa229c2d58aa681af1494a7a8183015e26042928aa500a2164c06b95131735035e377822f190634a48aa867101ae2f146924aa596e22a922d5c5ab10752a962c98c19144e1bbc117915515492dc608d861b0b26060ca898b71146f1bbc1178c5522aa3d84629493597121bbc1178cdf22aa3d8466e4525930202bc0288593177e34d455b95650aaa2f0c29286ef045e35f48aa8c7d080213546b68671126a28da5dfc0af1302014453385930aaa3174ab286b7181e14943a683ff106a528c96886d70c762efc117915518f92efe5b58bb30a0e50a24c0c0af1b6e26045328c8d20f61fb47328c0f18b5260608d89811b7241ec3f587ed0f1e39948788a570d6a07ac1e18bbe9b73298c4c0c6b50236164c0c1861b18b241ec3f68e65215243c495c81ff10ce21b42b480c507fe18ec322935118a6260462a461b8d6a164c60783c30e861d3430d823fa21620d411f86ea9b6f01440578db1991e299c8708c5c96b7164c35190d725812a9652e8f6114bd02be0578379154a01446488b5b079209fc5324b5b8d7202bcab48aa516f91fee0f285550ff52a960578379015e1ae45ad8aa48a4f47242934b5b98321ad4ab48a270aaa4fd41b98b6c954b02bc02886b9154a36e45334aa5aad22dfa057c0af18961ae45528051015e32446d78b5b246a1e6c1e3919b18720dec5ec4daf8312531a5adc6b1078e2df43778381126a5124376d1770dd92a9602880af1922312c02886b916b62a9484d8a6496b71ac41e386ef126a1bb441e914f25be2992552c3c7115228ca057c6b90b2602bc53581e527124534850883704fe1a8c1868bc914aa0dec6164a6b8d6a4514194cb6f053f1bbc1179155188a3d8462140af80a202bc7198c4c815f02bc5bf8707077a0dfc61d81890d460a7c1f440af865208bc8aa80af189928de2848fb6815f31f432280af14cd0ca65ca8a35015e19143238bb316d6141c07383288d73014437d46a58d721a924d0c6a3214124a61d48c169153060c2aa873c91031a8c3e5464f8ca2193a3fdcef9224e46aa1a7c1c107b60d3c1b641ad87b606b23cac4f923b106b60e081ad230d1d8626f92708e17423419d4703983a303a339c3d903ee0e9a2ffcf751f2a0a3c72440bf8ce64db405f43f38a3e37da028c6f700a101ce2ee807287670c345ad40518bfe01441f9837f0aa2164c37a85bf0fee1e941f7944d21da0eca380c9c12112268a1f9c5ff0e0204c437a8c8d186e37a40c483f28bff014438185ff06fe1c2a2ffd5290dea0dfc1bc85510b2616fc3f581170ec2079483e8c2d0bfe312a3b0cb6d046a2df238ec57d04411c0e02887010e061c2e37a83b48e0754a41bc851f0ec51c061bf80508d8f0e049f6461b8d6e07ac1f5879b0f3a1e3c73290f1071a528c30d44c183121a8c1f9c3ef053f1f2c3ce423583124c42028c6f700a1089697191a327fd0146112805114c615442c985bf0fee1e94a0a83ee844b014411a86f5044a0a7c87f87ed1cca303c6d790ff0fda43c473292bd030615542c98a4b29d226cc87694a1134a0ea44d0429f96f61b1c75542358dea08940c185550b2608d487f92bd0fde453c97194e9134d08d66f58b7a844b08f42da8225046a07041ed858124c2089c38293130afa11dc3808063822619bc03185e306da)) (q (ReplayFast.packedGroup 6 0x54a491992af211a1534956833b0ae619cc17082b9055a022c0ac88c7898e02122fec2fd04ba47e21c7c85f067e0e3c463895b2a5213a42e087f70f4a17f24add52914b9231e463837d21fe1fdc3d287ed21e21f047328559281e2f644a6c4e90c8a006c475d41914960ffc85548c786fa43fc3fb87a5281e2f421c7cc8d18f20df49f683ef0f3a29441c7461d81a6217c0288c770c3a23ac4a6895b06f222f487f87ed21e2231c5268d2c92b7311c62b876d1166333a4a6cccd1afe34ac96886b7106622c43a58c47230a23ce1bc8aac91d7014430e8c77111e0dfc45e90ff0fda43c464488c7a5a2315a45ecaaf11662a12447c051190d187663b95292282197c643861d230e03dc0848cc314c11876643888f2a521872447d1410cbe1b241ec952903ee31dc0d68c87265632245308c4721fe1fc440a87f70f4a1fbc8a78559035e0fbc0e7895d111d034e36780d28ec716343b14821904222ee46388bb030222f2463ca8b14fa1db453748bba33e339420f8c9e904334cc6c28d0b129a33523b1d0ff233e1fb445d8ce4882b4c7c1b64277a33e299a069c46d00a2034c0da8381045609dc36886f50e5a560c28b852f092a4d740478191064a10543b0c37907be23cc8e34415836a08ac88b85b703ee083412193b52a1e019c241802512da257c3b088c684ef1bec236952904ee065c1da427786f254a40d488211a56311c1bf86b711623332069c46d00a2034c20a88eb0ec6125489c86f502f22ad413b8a8a91d71fec24a81790dea323c474c58d21fe1fb4732912b18b910562d2846d0dea07dc361872d0a2e44e49da83ab075a4c7c88183a7077a0fa43d19131191e0f4e2c690ff0b7e155c55040d3882a1bec23688e901a6298c1a7d13d02f244e452b82778b1a44ac73287ed0b7e155c52d40d388da23a4a6c83b50a2e44f40bc913907a6078c0fa827701a6163473542778a2e16dc0e083db28de0d3c0c98277056d0f4e0bc88eb01a616342ac90ff0fda1fbc732914f22560f4a069c1791892034c1be93ec91d716dc0e083db069e08a40848e7a81a7034c2ad8d1d105e35a2474c0510f0922a62c6855921fe1fb43f78e65229e447c45448bd9952106464f48a9a2564b8c672482f80a22f8220ac4150df51d8e0d48aac882b014420a8762904306a46bf4415882a2076073810308ce0ae48534415882a1fee2368784882b16dc28b914107b21fec0fb85a10c6219bc30a854f0d92021412691f9082a44ca3fdc10912b618fa3b1c46d00a21d8c3c2c1a9190d1d8e36481f70b6e145c2d08583220619cc1a583ba8e5b06a46c0449d87fe116c24e4729878e3122381c3c70786338234ac7eb2216316c8668c4a889306d42db929d1b421124012461b802a0092243d4c7189502be358948e80a302bc37c80508887121c07844179802461a121c1092a7d014612184430c36014434a841706f215442c987031b5e4ec45b7470396da4ca461644178a3e30dc5bd87630db2105a34acc3b191e4ec45bf461b8886090c02886950e061ca41bc907b0fda39943f5910b0b260f7c396861b09ea1e140c48daf225630f23c2cc2d117a30ba396c1b50456089c07b8109220a4d4a394cc3718b246cc38e47038b2630ec6478c5d0312207234ac24306f202bc121844300a21c0c394907b0fee1e9434a872d281e0e045e4472da0f61fdc3d28daf23360e045e34695877a55041d686948e5330dc6d7871d86f23122381cc8f20f61fdc3d2940f07022f6a35cc3c727122dba34ad07b0fee1e942c986632912253c4dd4663877a0f1c10789c1181a03dc27a94f289831ac4609444386fe090a1afc4ed2691090e22184c10486298c6f78a268487130422180af0da20144331835f0d2a41ec3fb87a5257a1c745b7824307dd1a5661b87fb16f5198e64792bd16fd110e22184c10d2a298c83d87ed1cca164c52b866314a51a5602886b90887130402886950e06298c83d87ed1cca1fac3e3872914aa294c8c39101235603dc11e85690886042452f47299b5e294a381c05109821a5428f819f015e1b440c1835f0e061ca48c39101047a042483d87f70f4a1fb473281830b26292c95c940f0ad24d441bb8bd28e5341ec3f68e650306164c61691ab14961f8489794e90ad2069c1de89c126a248cc0848c448e0731248c39101047a04240a28671190219947a186d986ee4fb234aca670d2a323c6269187220203dc11e810920f61fb473287eb0f8e30ec64291ab09be480c3f044c18db21c0c028837309811c0e02886d90d731ae46d887030e3b41ec3f68e65181e30f483d87ed1cca303c3fb87a5281e1182381d4f518b11ae602886b906b602bc368805106be130236cc3ab015d0d7e0c181af104223ac474835e8d73299c34ac183035e20846474663831244aa12ac1eb0d760f0c12a461b8c3607ac8d589d3219a276a30dc9d513d636bc4ee455389d2416a260c5930982154c538818f14f9154e2a983c72229154e83d87f70f4a45a454544c1950e2ad48a48a788803169489b429d87925572121c3ad06ee4f32057c29d0d7202bc0288593048651342008c5b03d632441e189cf210a0faca298c830f3603349d28c7b16fa08b4a11440180a2316c64883c307d61c0c5324243853a1004260831129de090c61e855306f2295a2a9c31129de090c61e8183178a11861bb8bca8487) (q (ReplayFast.packedGroup 6 0x55a436786f90416063c15b95691896166414f42b78d620f1c15b430187d21d843cd81810f8e332c6639147197d0ade47482de831f31dc2cb896b14d63412069c09d00a2034c15b8301031e12549ae817907f2013439e88f30b1a232c48781b50456064488b83791202180401283bd2a1e0fa460e853a921f12540bc88f311960c0452b48f38e7a4d741fc83010dca298c1158379121e0f7c30048e982f2523a465c3c30b1a1aecaa1912a8ec71e6c891879c8e7b12540bc94c6831f034c18083b501a60c041bf818f14c629942ecca5702d71ad42c683c312ae550c922816b1075063e238858d2296063c5444471a2962aca180c73d06020eac24a935d009a16dc28b81f70d86168c2c18217036a0e04115950f03220c9488b846b004a1224245824b0eba0eb43a243018e7a0eac24a817903ee16dc3b183d5298e295215bc051013a0c040e380d30b6e11c415b85a30bb207041b9931f119621b628b895c8bb343fc3f68e650b1a12540bc912b081230f215bc47101a6145c2db85d910da07041bb82b7225e43fc3fb87a50fda1e0c2ac858d077a0f0c1b68c2f17960c840c083ef06920a448df486d881221b420f8c3c90db324c4728c9c8bb30dcc2388409225a30f229dc57703c641e2238c0d308e212540bc8aa50ec111c606988e908e234c466986bb07861762238caa50d6a16642d683e90a8643f43cd879d02f2060429d8e6521e244f46528cc525ba21b40f584710f6923a61b980d3099b133469891491a11133638185ad0b321ad48a58ce103d60fa42a190fd0f361e740bc853b0f6a3994878913d1ac221b42388cf88603014404e84cd03ee071c06985b706021cf43b188cb877a44ba208c7fd082211623ddc40918590c061b9837d06011ca62048bc88603102487f87f70f4a0fbc5e4830107523032266c051013a13340fb81c701a616dc39483d50e7a1d8e28b86c30b464c7c1d38bdd075a126239ec6e50df5105628b85b706ee0adc20a472981a61cf464d81810e521d86a3685428e7b1ac41e3914b291e05e40c0849519a51336028809d06e6312406986b1078e452ca478179092a3232069c0d3099a311c39e88f30f760de4542461d8fee1e9430e473d990e43fc3fb87a501a618761f485e78786315a2ecc1810a8743f41f485450a6e469a266c0d30a8613341ad86e507be16341e386b10bb206d41159117262616340c7948f1242248c0bc832a8bb3063c5424543878e54e4266c0d3041b452469540d3899a034c1068c4681a713342ec87fb18ee034c623918701ee04242a140d381a6133626683c70ff631dc6438a610486165c63f896d07d113362ec83c7225e13322ecc3ab0ff631dc2ec896b0bce25c4106c20d14c1179e623918701ee04246038543a1fe1fac3e38c3518fe1f842a192048bb30dcc4b844cd999a06360c094c681a7301c681409d81a6027437c86f70bce13341da80d3013a1bdc2f384cd045e166ca1086ef010a477c16f85d9033206348e344cd845e50841c295690e7a313430e8a670b6e1be42cd81f70c5608bc32e94210a2e1bbc04281b50e0e203ca879117011e1334060813d0286052432182fd208a232c012462b8a2e517c315461d838e166c16f92ad02f21874989473daad20e14117859b28421bbc042837f23be0b7c2ec81790332471c6268a670c3b0ef439e855b18a1179e04e805104ef1bdc645409d81a6014404e861d0da2560c6478c8b0a2e168c24a935d009a09dc11581910ec211ae0da822b222e16dc0fb86c30486543c2c185e708d509de24a817904ee23a453346c7892a05e41b9858d0ec6256c5548e650fda548a13bc49502f2168c28b85b707564ab498f816d12be09dc3638a7c92db134c45b495f87aa25761b6837726c9256e3b1912b151523ae6ba8d27155210641b98cfc914b49bc2e046c7a1fe15643f7914f1876209462646378fda0f4a30ec09d0df50e3e6648d27083e2aa219cc4e90b821fb473287c121e217a204ec6f501a6217c30e809d0c6e0ce41bc838f0d8a17f487f87ed21e21f047328559129a316c20f8c388d8b297463d8c53257630ca1c7cc7914c6323462c81eb25a220cc3a587f9186d0ce604e80d30c3a18dc42f8339071e1b1427485fd0b820e043f687f71cca1f0487887a50bd251241f746c59886314c3b68c32871f298c36383ef0f3a31e464690f125a2316219cc339114a0e3a19cc3590672325c20f8cdc867343fc3f7914f06721064650463786e60dfc42f86370d8a17f41bf8a5c8d8b0dfc53146378c6e1b14452c8a51896106462d48a5a1fe1fb487887c11cca15644a646c598861064629463786b20e3e6468c4918b24b448c8916886b333e4691882f1ae5027630e80d310be54a41c78359013a298c4ad85fd89d217043f68e650f8243c453285e98c8a23ac36b43598d9207dc1ec824d228254a428b85b7038244048c38e7f08ee153c0818109028a04e433790b30ffa20c431482fd066218dc1ac85e3882214c204ec09d0ae643fc3f690f10f8239942ac894d114a43fc3f7914f067230e22b9cc4321fe1fbc8a7833918650276a948383191a31e41dd83130d920f640fb932b2282197c126885f013a48cc8468573037e17742f185e90d8a4f5433780df073211a42fe409d8c8a03dc0848c8108ba13542578c370f92060404e457386261b240fb83d9049a) (ReplayFast.packedGroup 6 0x51cc0ff4305860a0d3e0fb914b069e0f1c2c68517298e45141f481790d6616443d191310fea17042708c7b0b42460437e8d64869f452c4e7418f813a08f4880818f1896063c04e823d2202011406386b51382295487f834f0fd61eec88587e1034e4a5429f434fa202156487f87ef229e250c1de9087034e0df4a608728831f027402280c7031e1024532418fa2960112063c18f018e1c72194d0df05f9063e063823d22023122063d14b1919018e4e58063190e031c0c5c379188d031e0d491a50fd6442c9ad8c8880c7272c372823d2202018c0d491a50fee1e9462383c707d1018e6118d7e808b0274028804500c6031c37a818b0b56063c2c6849502f20ca41a7912b1cca1fb496c434f86f23392194c35d031f14bc2c694e913d61db44ed418b8b56062c11e86f5092a4d7402683ff07f2168c28b85b7031e07041b9854f255a00840b7832904420e3c05e950d0cd21afa0c7c58d0dea12540bc88bb12b61b1c73291390c6d062e2c686f5092a05e44f595571309031e4e586f50e5a360469781eb18e5018e022809d031e018c063818b069e27441ac81eb18e60de467e858d227a44e40bc8cf7089e44aa1acc045031e018c62e434f808a063c03180c703160dfc62e876d18750ca606691a518e61fb42b487c120ed062e04e8045031e018c063818b069e1d641948a7d115233f21a7c9eb130a279c20f837313b5062e04e8045031e018c063818b06b61634410875911d644f489c817907a6428c4ad418b941227ac9ba8984818f01140c78c8f00c70274063818b00c6238c182c3791381062e031837f11c6270c3b689be80c7018c0c5941713821634a73418b91c6270c2c68419069e17f44bf40c7813a031c38e80631891031e2f4805106b232340e38c59077e1adc0f585990622362c18288b107d6031c064879b0f3a1e3c73290f1212a0e34743818b0dad0d662f4809d02620d646988ab303d60efc0d783e50f3a1e7c732914f231a45bc6b991391ad10d662cc835b00a2035c2c083bf07d61e74732912b02f244f41ac45818b32035c49389251a462a1c1d191391a39018e28b85b70382153c1ed823d0b02089c989870508ee130c03145e9813a27320c7c04500a202744e5818f111d164688991a4831f06a4066858d234a1fb47328d61040a22546964045813a01440c780450b2206d424a85ab0bd2168c36186670a2e07dc2db8c008ccf16340da8179041e4ecc1de81d907d21e743d18e65226207fc2e0812d024204ac71c83ad063517a637a89d08b571bd46474591a6ba125402685b70a2e1b0c0fb85a30756085c11e80210bca12b68fc8c01276503b603284c30f250116028809d031e0114076435d86f2279a076c0ed0df50c0628b86690b4242c472f40ed8e6603dc076835d0602163427485c10fda1fdc73287c121e21cbc2f4908b13c90d76076858d2282197c39980f70a2e16dc1ae81b50a9e108426187fd227253a4333435d8e6603dc11e8591220245944f08a75034e0c4427a87e1118253cc64b83a9137903b68a0873301ee145c2db835d095a070407644ad8b2e278c06b8d0886bb450439985170b6e0d740da854f0ffa44e41bc8cf886bb1ccc11e8591220233e2069c58d0b821fac3f687c704b212b2022c051013a063c2d5804501a60d743acc0cd234a3e2c3f681791cca1f0443b435d8b2e0ce450440d38b2e281c06b8d84808b145c04e85b70e66450407b865f01a601140da854f09860d7406683110eb1134e26988a526050d762cb84e90b821fac3f687c71cca1f0487893030bd22812022c46d0e664504983835b041208f41ae80cd09d601121aed165034e165c27485c11f4e3de43f6835d1cca1f048788f9f0bd20d2c4c187e113b1034e04e873301ee450428b85b701a606d4076c54f0842130c4e68597062213b406b8a471af5034e04e846d0e664504983823d139a033406940459d664cc405980ed008a14c2069c31109da3e4c0698eb28b57063c2d586fa84b3145c2b4845b04b2160a3fdd181293642c22d5c5170b6e1ccc8a080f70cbe16ac3fd81b50a9e108426187fd2272217c42392d909ea1fac3e384b118e9211e6b784e30962221c3e747fb8b561ccc11e859110be53a463c459187b2421c0df81f70d9209348a094d90b2116ae8a0865f0e6603dc28b85b70b5606d42a7842109861ff489c885f1402199e4ff860189be4b2c2e045ab87b207dc364824d22821ccc11e9087037e16ac30088470b2225fa300d19f223e27222d5c3d9210e06fc0fb86c9049a4504500885b0b2319a42d085910cce54d20c7c18f0dea322a180d101056f0de411e429f9a0a340c2cc80d70351063e4e587fb10be31dc066831101ae360c6bf8bcf0e65035e06688952859034e177831a813b014404e80d30df21b3c0c78301056e035c14f832986e60ed214fc22f28421bbc105890f0b320ca206bc22f28421b3c37786f90b560f1c1ad829f07020dfc06b91b30dda2f8a14fcaab154e0a7c54f45ab86b616649ad883b29f216aa15bc051013a034c36786ef0df20ada180c18f0d9e08bc37786f904161804a1088e912020dcc377822f284224845b88300924316644798a3692032404487cce319fe33ec67a83c32646537a480c599126a23ce1e194f9254d23a61e38ebf0ec1180637782b798ee32242cb8f6118fd0a7e1e39004831f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd661be8a2721fe1fdc3d283b307dd0d3e26f88b7281d08960c5837f044909568c98ce0844b0dcc106ca6327ce07940c6c1ab1b21062e0058b7a82d74a1439f8e650a722582069cab1261e334204ec09d02d638cc53b409d97222e0c9858a2e80370144069800b00c6223c0d4801b013a062c1bc88bc831706ac8d087e10782328a00dc06306f206a42c68063003613a42e087ed031639945578ccf03024a120c5c8652812197c0d4858d09d219142e087ed0fee1fc473287a5102a4a14346830d06ee28ec0c0877e803706a45dd8b83145e13a4322855921fe060400d946b0fd905aea6181ab0fc23262069c00b00a20dcc031409d977622cc5cc40638f0a32246438c4716f213a4a3494c8808b2ee47198d028017011437c8045013a014400589c700a20274022800b00c6034c37b816b031629945b88373069e30e20c5c6f7192105ae4e7816b05be05e4243416b9a6a2adc68681eb062206bc1df83e50f3a1e7c732914f231a45bc6bb91391ad9034e022806300a2027437b800b031a034c0b588f3031a295c1888373185e06045c4846082d705ac37b8c5c81a7034c0c5831129de30f2069c16b01a62a2a0c6c6f713a223cc4e1418b878653e43ce943a82d753e43ce93fe81a724b449788551a4e0e8c89c8d2080c701446448051013a272c022800b02d61bdc031818b031a197c5b487c501a631dc8b08c6e831b01445368a8507860952031cab119a223bc031416b86e605aa0c5c6b50622179c77d416b80a20274022800b041a014437b8d2f105e341a005c5b703ee062c00581b50e0e203c063c59b018e42e2005c18b001608941ac859b0b6e05ac532818d193a0604243418d831a30e21acc37314ca51349d482df02f2273c1ac8c4b078e111c1f6856b0f3a39945218c7a86b3102c62583c7218231c213bd50d21190896005818b0b3616dc13b835d02d60894188835886bb002c0c582770b3616dc1ae816b83820f540b5435d8016452c0c582250f8a310c46788d322720e8c620427786e609dca0a8359a9de295213bc2df02f20dcc112914b178a2e6a112c22510c207041ea859b0829073635a84b129fe1f2439c8259039a151492d422586e621820c5c00b031632248e0820da296311a0c5c9cb0016062c106896b1a0908365578373199e0604352418b9396002c18894ef188e29841b98c3506ee06045e28bd481a701e45248bc280171bdc0058c8b101e1c1c2cd81b50a2e07dc2db854f018f0e5c05e400b8dee299c13b80d3018e1bdc0058cd7062206041f790930f3a01e47328d6d03fe44e40668d76801707dc37b85b70016062c1ac81810b322f1406b8c0306ee33f20c5c5b70dee07dc005913908da062c1888bc52a9a01e467b837717fd002e005835903020834aa781810b32166c18883ef044a035c849879b0f3a14d403687c71cca09640ff84fd023a35c21acc59901ae3322106c599044a035c2ad8d62801744e4236800b0317060447f88fd07463302005c6690b364f4428b82df255a008400c816902da153c3fd84370c16166418883ef044a1e743cf855b1cca43c43e5914f1982254c4aa87f914961b5c350869d039207a400540d386e6031c37b80d30dee299a069c2df02f2034c5e2837d17d1034e64882df02f2034c2cc80d7178a0df460140d385be05e489c8bc5044a156c1be8bfe818f1bdc4e84063aa9e16644b1896501ae0c449ff8c770746424c3cd879d0f4216746b3806d0f8e399439588152452140c22b87f903fe35e421085692449011604e8051008a018c06380d3041a062c1bc849502f21cf44658c3c841b034c2db823d0316145c2d1849526ba013410692ad02de0d62106c49502f2232c9ae83ff06e608341ae8a7121fe1fb43f78823229e13d423e8cdd2272336c9af884c86bb0f1c2c6894e841b27748cf897a8317034c4e581a90c3a4692069c0d30e3a034c4e6818b0b6e08f410685170b46125495681f306b305b4110854f0db602f2106cd2b199a311c55683c303020ddc6028bd700ee4e820c5c18b0a5e321a0c5c0d3190e12541b981790e061d8453c40d38e7a0832063c063008a027402880d3018e0ed20b5d31f10d9031e063818b06b20d740e38373032e05ac67d869523490d76063818b06b20dcc62585d911ca30f21acc37f06b1062e0c583731381062e1bf818a82d71d640b58cdc86b30f1c204835913fa2a221acc409078e1ad43ac916b12a22a0c2ab91391501062e204914b1305034e028809d008a018c06380d30e3a062c5528c3714c60d3e0c0876083170dfc06983730315034e1a7837f01a509562cc81eb0622095436a94c523510d3e8a585251a61062e2668a7881a70d6c2668470818f272c64381a918e607ac62b4063808a027402880630d86034c0da80c70316145c2d18305189216344e0894f075a198a182c1f70b6e105a0c5c0c70316034a063c73d018d063e1e3876307d5034e36181f70b6e08f4069818f047a4404623418f847a1b0c0fb85b7018e034e28b82170b4612549ae83ab0042179402684ac818f0f1c4e58c870b2206a2031c045013a014403180c7031e0d3c06983791895034e1a780d306f22342069c3050eb20d3c06983791885034e00a81b506f21684334851703ee16dc3fd854f0842034c89c8c4081a716842db84f1083a1fb43fb8e650f4a311489e80d302f2) (ReplayFast.packedGroup 6 0x2a246928201019a0a720a6c415047d034e1099249151254b468f40afa7520ffc16f81790df21bdc057865d0466034c0a6832d1a1a29ec67d85972a250cb60f2859904061d24732874d03321f0c3ce883519fa503c3228be9283213542738358829b034c16f817922720cb46868a7b19ea0f242ad814c865b0b7c0bc81e50b32080c0cc8c4c853b42243a88e6503ca0f14a5f855f040213043a9914f29da1e2c0e4805526de00a430c423f86fa3022109cab72a5a35b2057c2df02f21be437b84cf015e034c10694511a1a29ec4f283c904261e5c67f84f919f508360f2859904061d0c3a38117229e066453e87770356035c75a8cfd0a0633da0ccc3c9047e20da069c3c52112045c3cd94890752302a057c5c9099e4ea41ff82df033205e437c81e50a021424283806305fe53b40578d0d14f633d467f8cfb079230a49209146815f07942cc88370406340467e874908ba1914a0240998132116204ec00b0036014437b82df02f22dfca638b6e80c74ea428085090a0e1ec494f85d10ba6230a028c01b0df2014400d806300160de45bc86f729a632240f2818d18322ac2031c051065a002c0288b78808b3eb47b383431f39006e00d800b00a2018c022809d015e0de411b80d3092a163437a8179261a4a1473287ed0b7e14e4a01873e81a712549ae804d02de168c98f86f502f22db4069820d119628ac87f87f70f4a503c1bb8b5e81a712549ae804d02f21b0c069829f074e0ddc74f83ad05390a7e1de8761144d0a761d3837724ce4f3412acf8d1f360d0c7b140d384aa0eb45b540af813a018c1bc849516f6079437a8179015e0eb49f2818d044a2ad2057c1e5092a05e405780d307920a740c68a4e81a7079455a8c2b03560c1c8c18d5f0ab635d489c8d6a815f335460d8307053902760318c8716f21bd41bc80af01a50116005801b00a2011404e829f092a05e419c83c902d50ce62c686f5092a05e419c92851cca1e743f6940f13f617044068be913ce137c1acccf72436340219cc58d07c6125214fc29f0e7a2dba14fc6f516fd095624a8179286a1e743d18e65226207fc40680d1175a44e45d9409d8dea12540bc8255013908960f291b0813b2e4ca638bc0808b018c37a80450b1a06a411281e529a2027440384e90b821fac08b9089281e0e045f3422597222ef41e381a90b1a13a445b83e8841b163451a9557173902beaac8a6080c70dcc03186f5041a0df4057849502f214bc11283c90b1a21cca4483af0e8908960f2858d044a0f148cf8807233628fa112d30d14f902be24a81790a5e089414f80af14522d7487f830d22e50a7e297849502f21ae4112cb95233e28d2106c06316f216340d484e90b821fac08b9089188d018e1b98c8716f614bc106401b80c6002c00d8225072e0a7c471837912ee4c3c4df429f91c6268a0c5c29f139504c61ae89a680c70144005801b03160d64031833902621634a748e33138104c60c5800b003601441ac80630672312409894ec86732dec2c68339082e269c5ca86b9129d105e2c694e906bb26d48a589b286732dbc5bd88e3069a16d45bd858d1366269419c876d135e26a41ae87eb022e1c021aec5a1109e214428b85c1101a137c4d689b128164c64a71435986b20d742c68e3329d207944bc89e513a606ac2ac918e86bb08341accb7b0b1a53a44ba89a72616269214fcc730351062e1bf801b00a2062c14f81e528a25134a0e8c20853f0a7c1ae820c853f272c719829e8317002c1ac818a882b16643b343a39c6629f2126c517219643aa0e9c5572525006e005801b044a09341cb837903a6103c19c83811c6623446218bc92446503c1d18c40881f38cc62541d383a61bea1f6cbad22962e321e9cbb322962e3a0e9cb7d076a0d341c081d30b1a0ce45bb85170b4244f48c081950a760fb473288a30f3a503a0e9c38103a50ece0ca859e869f07ec01282b910dd074e1d985b50b1a145c19c834f0b4244e489e83d3077a4a2c0e983ef0a9e1e7430a8e650cde14ec31843ed8a2e168427d8463277a460408383f903f50f4e5ba83e907474444406434f975e0d3c5b14397849a002c5bd837904ab38cc624424d8df6002c112801b049a09541cb83a314ca06ac8d087e10782329a1d1c01b044a002c1268255072e0e8c2c683390d8a295c89e817917090e8e0d591a10fc250921cbc39714ca06ac3f08c38872f0e8c2da8dcb07ae0ce41cb8a5c8673163419c43a38ab206ac87f87e10fda39943e090f1250a25340bc913d186509561268b7d076a16d412a83d7072e289c2ac90ff0fda39943e090f1129a2dda12aca270ab243fc3f68e650f8243c44a68573227a05e48cf8b6e849b2dec12682551566464c698425583ca38cc12a83a3078238cc12a859907a631e436c92f687a7298c33c913c8747329454387f91cca0ddc3ce940f17d9095612a8df8849b32345bd824d041909d62ad8274849b502432f83d70b3207941a685b504de0e5c63c864506ee4fb41d1868d09ce13541f7879d1cca14ec101824d02f214c41fc83d3081e4a8464043d3997a060454e43a3910a20621cbc5a1227a0e3e956931f02da21b2112c37f0036002c112835906e607942c6835d071e29ec1e2880723360df451e438fa8820d761ae858d14aa17f452e911f0ecd0d762ac94c321fe1fb473287c121e24a144a681792379)) (q (ReplayFast.packedGroup 6 0x453461f402188260082085c61f1c9d03a63328c6281a7537468940cd88c654ea064c00b189d03069158eb48043030406383e3004208b203bc55b0d62079a010c00b038e06041f68021033e03246aa807713ea1bbc11791551a9e351c26a86650f6e34fc28486711ead01de010800b019235542aa851307da06040e68cf101a6351c06681ff0e921cac1bb8bf9061e01dc1af40d38016304401080c907da35542898555039a33c40e089471292071c0cf81810b3a07a427c846301a6475484e851d0216043401280e923c1034e27c800b0b3a070408d8947129216c40e38d3f00f213cc71f8dc1076a432c06941e98016353c33284e3076a31b488041cd8b5a060400581af0d62209439c873b22161f747328421149607fc37380cd0cbe351c15186651a9d032606483ec81a7027c19c86512479032635a9383017b002c63240218042018e0058c688043166c1f6800b0042070403180c9017a42ec21589ef04b227c205ec3ed0d6a002c05e80d30dde318a069c1c1217216642cd85b1001627bc4f886450dae20cc3a591850ff227a40f1918707aa12cc1ce886c817b02f4ab483b48193002c4b789c4817b002c4f6855b038242e4210859b030216c433284db01a607342a281e913d1018e0e090b90b324f442cd85170b62002c08d80c901ae018c295842d017a34440f5829906ee2fca05ec00b127207dc8c390b10179018e2cc80d70236070485c84210b62071c005832d1a6e01e427980631a860ed40e0918707aa12e4129886c867316c40fb87fa83d307ac8c741cd83ee461c07b81cc819303241da406389e6060433280d30a8a3ad439c873b0f8e399403184aa81a71ad492d86e70ad247b441d40c983824f441ea946f01a500861f6859b0016008406481e9217627120f4c00b03d227b469b86ef1a72096626a87be83d31ad42cc800b0ab607a437789df04b227ba180c55b0d6a002c332882b0846280c67441e98ab61ad42cc800b03d233ac6a18259904a19146f041e98ab61ad400586651056108c67485470aca536a064c00b12de277c89c89ed0ab603220f3c6650846158a064c6b50b32166c00588250e721cec88590f10eaa245436b80c5067227c2010c5990016008406b8c6080430fb41da8669038e4f442cd8517030216c400581f72272032449594230d9a1b2c0f381e9060219b4010893309e649b20f4d42308c613e40fb85b10bc210c43fd821b098d079e27c85b10cbe482446c854d0ff503260fb86b50b3616c400580c919ce34e435889150cca138c41d883d04b2453c92d85351049032635a85ad0302002c2ad841719d624f44a081af0d622094a6d87390e7615940f381e922161f743e587550dce183c212869d0d420324384441789e601e408d81c70cca105c2e486711e461c8c72944178ce23d5c3918e84882b155487640d3838e0f5406940c18182104e37c80c68183030460a440f971646cc5d540c181820ca61bc83d2845b002c61840c18182031e0058c668183030400580c7045a2e2c5cb8bab23662e02116c3df00160ad40f18c6b187e313c4418c30818f002c53f8a6914e646cc54c40c180162dcc00583d30e0e203c11683bd01ee031c37791550652030464a8cb7195e363465643299aba33c46a78d8d1a8d030611686ef101e1c1c00583ed187e1ad42cc915501ee0ef400592750d6220ec87888810dae18ec0608c771156352a060d1550b62145c2cd865d226650840608149027a0ca21f6c00b18d5031e38383bd036a203c0fb85b1001630fc6188c6918d649d441d8881018e31921f1c00b16e50f4e0058a58816302c423f944287470c1c8bf408f811e51821cbc517085e40442a7435d8d6a52821acc66512d10ce631d8794865b1c8c16f405d859e0172195c13925190a7e3648672853b11e42fc42758b26219a11fc14922f108962d0874084270f5473f40b18b2a4a1a02bc0b100ad048e2cc8698823f4b6ca988123023d07e603681c8829b192c0a640d38b3616c428b931f255a09bc20981f9037a125c069420d841a06bc5b3916e841b01e426e8134840343340ccd10b29ed06560fb951a831f425c49d414d8b3203442409442826347fc04ec1b50456445c19540638ad21fe2028c3112ac1006e89e841a8017018c1bc80510036002c031809d0b3616c416f86f702f20dcc956931f02da21b41de822503ca36440d58a66813b0de404e40d3a1622f742f5409d8dee0dcc2cd85b105be4ab498f817902da21b414f8b7e80c7006c028800b013a018c0698e330dee306462640d38df2103a031cb6f00c61be45be40af84624fda031c6f70b3646542cc86d10b3616c416f93a902f20ffc03181310622035c0c783d308160fb49ff879b0f3a1e7c3e38e6521e2208c29d81ff1496096406286d70c7602bc3ca8bb6815f13cc21192210956047433a844480c70b7c0ca81792752166c9b1823114821ec41e9865d00c6437c94f85d50c8a0bfc8388fa31ede3f040c78343170d027600d80510016027405786f90dee103c71980d305be4ea40bc83ff065a08cc106865c81a738cc2cc81e505be44e40bc82030332327c1d1827519ed02be028801b05be05e400586f90dee0274057889301a605342438d0c829b16643af8b8514e1034e16f817903ca422420a87510ea6045c732914f0f36466c069843922720534a5f92490abe) (ReplayFast.packedGroup 6 0x17f635a800b0466508c9c78efa89970dcc259c00b08e2002ca778aea83731bdc0f6800b0372132c23d84b315f5167e87885fd0c9112ce00584b30c32286c1bc8b0b29de0c341c08ad88967002c2ec882922164d6c575800b09660de450844b38b2a002c55d8ae910f621fc25944cb88f615cc2cf800b0bb220a4885935b09962bac00583711421132e2ec84cb0752179e41a87a500162aec45a8ae28997002c55d844f15d911ee0058afb056b167c377800b08822bca0dcc6f70ae60ad437b81ed0da2002c35a837308f60ea4217865901e206e44c48997131e132c97a41b980160c44a778b0b15ca033c0dc85c91d6d11ee00583c708f626444cb898f25a2132e87884c488f7002c188943b29de1e742658b0a856b1bdc0f686d1076a11ec2f38631056a43c430e8648856b07dc005879d107618dc51282b507020ef48cd8ae08c6f002c9ad8aeb23822842318c00b168a286c4cb91c1062253bc58545e783da1bdc005859f0c62192441988350fb21e949ff85e7131918c60f686f70b3e18743ce800b27fe262a262c83b0f3a002c9ad93ff133d11ee00583890c6e11ec3248833106a1f643d2863115a22af456584410d462b2426284fd1589192600585d90da62c143518b5288f7002c5a28a1b15fe31dc23d8379161518de005859f157618743ce86318016188c23883ea8c47002ca3b461d801643c42fe85d909da267a2fec64527f217a229ac00b144a25cc2ec83c9279d0e2600581c7046618642ca86450c6e06ac30e86230bfa0e2485e8b528713191430e85950c464ffc3cd87c70bfa0c440d5800b0b3619742678631278e2d341c4845d0a6a4f6231bc00b15a2261c2ec919127fd18c63228595001606ac30e8623062217f41c4855b1675188e005899f10962124259461d80162c142fe898c871345fc1f781790f3a17e41c4461980162d14446888b158e063457f460f8d6a01da305c1f10cca53f22fec6b506220f240d58c2128761584a18431b89e601e418d8e6e8bf30ffc2f4c7c121e250622f3d2551395178618d8f96831b0f240c645d98c8a111a265c64509951716322883b099743c4223418d896615840c64403801611fa0f7c4e3297501460058051133907b637c854680a70f240d5800b1136225c9e48d9107d214dc35686af0ac215a42b581ed03de1e6c3ce879f0a86045ca6a90990f82453ca5c8b4b0cbe19840e780f700a600ac26584c923f62ce42018b428b571924775459f80162bc20dcc4ed0c9206e22cbc1ab27810fd60c1859903ca080c3a3874d0faa20d497d83f48b271d1c3a687d507e916460bc91288b03002c55d457380162bea096c127025a38aa2b6c12b1d1d15965d4918b1a31158e1aa89308a8f002c57c453f80162baa29ec00b142114ee0138e508a57002c56943fd87fa3a540958f0e8a4b53dc4e54509852a01721fec125023a3bb213ec27d0e250fce2e283f3030a28421fdc3fb07fa231a27cc017258913860058d4c899b004419b44c782a6088215fc2c5057d0b8e29e80551ba502de05b82e301d513064e2800b1315016e02d90be82ef05dc044405f80be03721a8c3510e2900a602a8028897f15dc93f44b9836a08a223acc670877002c57b430b89e612fa034c46300d106de1858aee81bb16dcab140d9a3f208a2001c0d900060372014c0290101028605081b7014909ce86c827281ab077c11e40ab8156048421d84750be60352259c6230ede464460f44ad8d624f2224ed3ed18cd125ea4c8b2e878f125c9e28b21078e2c1a24bcb17165e0f34584448795de2bb41df8aea89032bbc23fcaed07862bea238caef0622262a237ca210f1a2c02230c64d0b05117ea3e8aee884b10946ac444fa5a24b1c89244478b2a3c2a222cba10c8a2ea2218c4371ab90f062188d490782349a21bc3cf07923462218c3c9079e3442217c42f181619245a1442f8c8e2b9a213cb550c8a2d02212c6451a89107600585970b32351a20dc00b0dde03a492b43f18016355463b83f117490b1e46f88c9058e233220cd3a908160ffc69f84f30181081e2aa81830a2607ac2d690cd0a8e20ec21184271cca42a4386820704ea117c01a89b881a7344c069841789aa5492209c00b18ee22e467640c180f2156c411914f01810fd62898275093a15b21e8c1830a2607ac2cc92d1105220cc3da874b0fb2081c23782748397144c2cc87430e8e1d343da87d5106a116c13a92970dad01be35881af0b5a1f443ed910b0fba1c4448a86e70c1e072c75a86610fbe01bc1fa435fa19a0f34456433980162e5c4f48d191a26079404340218042031a196cec306863b9a194cea71d721d741a183991d5d0a9e0b8927684b34e944f4402184b20082151c6470c92351a12cc6f9058a0eea086c00b019603444f740218042043412c80c7001630c415182a70df2018a153c00b082a3192151c00b0df231a40e3859b0b620a9c1de92ad263e06f443642598042043400583ed054632cc677818104b10a8e00582a3065205e40c08183196a125465843298016096437c8cf085470794005914d192a4e2415342998b4250fa12cc1e504b248d43a18a4a821b031c37c810c84b30f44a5f41fd9a2a07f46a541e98016318a086c021065204320f3d3a51a2907369d294f6821b0fb4005810d18d1021e043866524ba21142a287cd107e48fa086c1e50016))) (q (q (ReplayFast.packedGroup 6 0x346424893a51a9e1d0ca11817c8543073447089ca83fb187c34785a68247048c3a688350ace0d746a494231aa101de368856704fe4734a1180770672346a03bc1e500ee06ac1b081fd05be07340bc8d41054235420fec1fd1aad0d862aa818306ab1ebc743432f83ca2e5a18fcf711f4a0d1c7b2431b81d231aa12cce491f2a0a547b142159356272c4be89d7283627d20f3c1e726f633ca108cd5d086e2ea2106cba5079e34520f3c7d3042901be12c806f037316e40c3c6f7004105f68c68d4680f32a3c89c8a8c80df01bc03c41018df231a2078cebf1aa901e637c81b918d101be12c80f103721bdc037936300f2296207ed363023616642ce846d0da20edc53f80e7274a07344148a931e1603f431d8795152103f643588690da20edc53f82c50e360f3c9d2893b030e05f43a1884125ba39d407e821080f31b3c28385990b3a08941b9807903ce07943dc820d19ce33b42ad8591227901e6283859d227213f403c83a918220d74414883322160ee408087b9041a33b2112c599175607941068d57227a44e40bc8d410406156c925420d835616bc1fa818322da449c52541e78d9e2dca0c7c3f518c904065d18ba50cca45b42a2923e80f31ad42d685070b3a1b441db84fd00f20fd468a8d4b031e309a03cc6b50b5a2e5c0e58ba480df1bdc12c81b900de079c03c810106fe083210ad2f11715083653987b91459079e1bc8a5882171ad42d6859903d6433441d8e6521e21c3496e8c251e1501e62b18a5880ef01e46a080871a7101be37b825901e216740dc806f239a172ca1184cf00ee30441b9810b13ee277c4f6860f13e1042e1b9830901960c046798d41041a354203bc6f70b3a172c2679423239a06e41d493f306e6042c4fb89df13da01dc4f8410ba846473437b810b1a3635046a881e700f2108c1128d5682171bdc9f98599042a07ac0f3820100f2470c0bc837d05be042c5fa421599b2343c03b8d1283cf060c2cc81eb03ce470c0d7807919cd01be37b825901e206e42e4806f138a0dcc608830901960c6c1808cf31a8206bc89c82151aad0c0635a88bf02f2060c16f8c6480df172437b825901e216740dc83a927e60dcc03789f713d2277c2d690cd0396442c292406f8752172437b81b900de346c67981af03ce355c18091391a81079e0c1932122d901be0dc86f707524fcc2e4859d0b5a01bc0f383010402343a180c1b90b6213cc03c8d8f00120df41aa831d00ce0b7c3f28bf48403339c1008d3a83cf0ea40c181cb1a1e13cc03c83551c7d01be1d482c50b32167419f913900de345467681eb0d6206bc866835f079a20ec41e883f064e39948ba90f10f121f34102838d0fd23c2c1b080c50bee1a9c31d863d0f2a128c40d8d4b08b6436433284e3065e12ba037c5ad0a2615540c1861303961a6c34f89171236336403786b1035e09d48b683ff0e7248bc22941cb83d616640c18e8703ce0bec0e5425983722bba10ac183268a45b20f3c593232d03c618081b90dee079c078837f151d03c60f38aef01e204061bf8a9881e3079435a85d91052045c3c7910b01e20404a2e8c108203046c8af833f058a0ea40038a7f06e23362003d15f0d6a07941e7893b212a4844375838d0a8a1ab410a81010742001c3be40f18bb220a42cc80f10752035c12c41e783ce318213fcd490782344413f81cd18ed079e2ca864515de07940f383a918220344a2e814d0c5e1ad46ab41e783ca06ac9f986d7105220cc3a583b9040645b40bc82df03ce355a180c30103721bdc18f841706fe28b220bc5630dde2a64547844115210c7e0dc8aef0b320c7c5d080d713550c7e2cc8563151e035c4be430183721bdc18f841706022dca1e8cba10bb220cc3a586b50b5a0f447968ba486031b4418083a91822191c63583a90cb208bc20d430186e608bc377859927e6111c6a489371a2233a46a1835f064e4334332883b21e23c2c3208207017a1974a1084cf060234da223c0d306aa0b7a069d3f30dde166432286d71052111c0698d1a888f1bbc2cc81eb088e35446ab85130f79111e2d683d10179105e5618b25165e1bbc32284470d6a2c9c24b841710510c7e0dc864915dd03c63688c110cb203c4323810d06fa26dc18f8ee08827166432680d71a92344467481af219a20f4885914f29ee45b4209464d93ee27bc4f488b913bd1926630859901ae13022f0c00b060e2b8a217c3c50362192a1eac3a9085e196432485e0837307b40dc83d50c9a002c37b8afa8c97191c18394890c963082326c64d26c6002c50886cf031b002c55d8ae910f621fc0c6464d86e61ad4326460b8d6a002c8a28abf160e182c586464d8016451457545e780162b8c50885e715760c1c32383c903563c2c2b08c2087ab1bdc1ea85728bfb07dc00588a1113e16742d891c10382461c51280f707de1e743d090a90e5649545a985170cd244e43fd8b3b1b262d321eac1ed03720f542fe861d80161864188914b131d186635c86b5001653bc30c8efb07d62afc32f879b0992045c88580f7280e48422fec3d503da06e41bc800b08e22aec1e485fc87ab07b430e81b909660e7636883b52382002c50886b50b3a16c4182c6d1076a0f540e0800b15d24e0c57a851710da0e74182461d8dee18742b9464b8ac24fa2324c00b060e0c444c4461d899607b230cc6b5001653bc77d86651619) (ReplayFast.packedGroup 6 0xed4029800b000e0164037806d010e025404b8899113a2b3c4ce8b03230e0c4407b93ff0f3e1e848a7872b039204cc0c284ed16a2017c5a1409780de01640038053076a021c04a800b0b02027c4cf8b05062217f49ff80971689027e88085c700a616c435a8304812b151c00580950966228444f899f160a2c5496484c516a6105c02f8b44812f105c3ce409580162b4430e8388810f0ed4029800b000e01645118a0b12e6289418894ef14260e740f78a1a80ef1be437b80530a8e014c265857280a7014c080405f8b36436c28b913909f2017c04f405395de16e40c3800700ee0ea402986f71822191c3688b73045e1bbc3678659040d014e1b9807700a61bdc1d48c110b32021c086809503fe1d3441a835d077227da04ac59902f2060c16f8c7701ae272a043c3a9182201bc036808713ee33cc18480cb035e025445f87270ad613cc04b8d412272355a04ac17903060b7c6ab40878752304418084c080ef01dc36883b700a6001c1b986f70b321b440378087071a034c11786ef0b36508432e91df02b617442e9945f1185021e9f9806f00da16743678507172e079c5c58bab010e066493a407786e6014c37b841300de01641be80a50da201dc9f983b700da16742819139189e021e2d681cb19da06bc866810b107a14cc3f9407780de01b44fb8d1b19e607ac0d780971aae0b7c0bc80c080a7016452c405180162bb2003c6f7000e01dc0298077000e0144005808715f5014e37c800b00a62d62043c20b03190146003800b00b2014403b80af010e02540d5800b08be03c458c86450b2a4faa078c00b089e2bc2057c1ed000d021e003800b00b2021c04ac3a915f6082c2f34087800e002c57d800700de141c2ce85cb027e0dcc35a91450016082c3058b07099207c432f94fc80ef001c005805914210146003800b04160164037806d04661be403b8087015e2d64028899d16860f2458f8095125102be02c80070016082c11983d50016117c057943b06221e742cb90f11642176458c40af80160f042278996810f01bc02c820b046647341be80a480ef002c5118a2512e614d47b48a1b28462872003c6f903722bbc00386f70752304402c806f00da01dc4e2808718d207940578a991a9206ac0a680971aad02be15181e504161ad4108945d151d021e0438c68812f155475881830f5d021e283859d0752082c04382251531021e2cc85070b3a079460885af0d6a0d74419874b040605e416f818f14b101de608820b0236032c11980770cb20a8ca7040778416046c1198c1101964734a1184f91012074474680f90246353a003caef00b201dc37b820b00b201bc03680071aba2a6468d859903560834968836104fe355c89c82df1a8205e42ad8354800f016404383b7058a0ed419f8097015e2a5c5478a7f0bb220a408b878f2216001a057c41d041603c4105827f041a176204bc3b7076a082c02c806f00da039c04b8a971a3206ac2b288e1274a14dc6aa873923120b7a04bc5070b3a21642d7820b00b201bc2d8859901fa4fcc3dc820d07ea1b5c31d84a30af2119c04b81cd05be246466c90cb0325025e1b98cec810f0f044fa89f7054225f203bc20b023608cc03b83d10dee0ce203bc20b023608cc37b80870236082c6ae80771531021e0f2811b04161b940be808700ee2a44a118200812b0c1c27680cf07d6189c09a40598df20dfc1f8806f00b2025404b86f70a8e4d8c005847b046202bc55c8ac502262b1a118c00b168a2b8459d81138c8a0c34273861f0b3e1a42057c23126c6002c1e481130a0202bc2e5858507ca1764414910b26b60de457543e580162bfc56c8c77061a1a8c1f391910edd044e35a800b022611042ec8adb106a0c34360411380162cf456c8665061a3bea02cc37f076a0fc402c86f70016071c089854707ca267c1d089970b8a18da1f2c311001610645688b450e0e105c1de879d07c910660e385810c6207be31b84171075044e260800b15f207bc3ce800b082e044c5a2441789da167a0f7c3110c460faa089c31100160f241f5879d21e2176457840598dee01bc0ef859d06fe0ed41f8800b00de01b4a1185cb099e0de402c8113159e26740f78b4a8227105c20c83a080b34734a11806f101e016408983812a291066188800b0c322b4220bc59d0b96133c8e69423001601b420b8327131a267c4cc84230d6a0f2433286eb107620fc87887cd095615743b786a31396077416f44178b3a172c267942300162bcc0f7c31101f204cc392862303dd0fc61bf81b983722bba1e8c6f916590f3e5d2800b15950f064f4800b13210e864d5800b130d0d7e5cf800b15890c9e4f6800b1329080653f8a99152e08045164211883a3c2c419874b040605e40c182df07e108360f288291066045c3a592f9040605e40c182df041a355a103c67106363efa069d3f30dde034c6a48d11126e33a46a18c7706be19942aa8183064e149c34f820681e3346410888e101e21d7a1c6cbab17520f445cb40fd94fe03f4100d3a5151e20a42ec40c183d60e349d483ff227208046ae8d411d0e13cc06042018a3e0e8427982011a7d0e3620e82030e86442c1c68d5d0773035c6a443a1a7520ffc28f83a119e2106497643a19d0e0804060c0c10e8d0e368668cf10d5233a219ccb2f162e117c9d2849110522c9c2ec9423164905f60f28d5d0862)) (q (ReplayFast.packedGroup 6 0x42486a4211a75a137c22e92b1195a44e4658420d80161d5c4834207870a06520f7c675206907b6192804b2679073e00581ef07a643fc0e7855903d9073e2dc8133047a44040e742018a2e1cda0ffc277228507460c48852826704cc0f7807103a20d342c6800b07a615640c090ff083e1fac3f687ef0f8e3994878914f104a33640fb86f5228233c432f84150ff2292c67685690dae145c3228ce90b4244e48c08ce7276e33aa099c1ff230e04240429101027e04e4082814701ee16e40fb807103a20d34927865f07b60704a3781ef0b6e1bd4418821306620ccc0998201040e104485b4207a1fe1fb48548181010a197c005819f040e05fc0d4841504ea351c1ff84df0942370423b864e840f002c6a784151a9508060058a91152e137ca6487eb0fda1f1c44084b11526108485b41ff83a21bd40ca41f189d2137c55141ed8fde453c0f641ef80e208b20e8c1d107a643fc3f7914f0ab201c40058c3103db209461f41e78b4a18fc2a4918083a30f4c2de90ff0fd61f1c00581cf230e440407b8147021219c418d81e909be4c041ac84af1c46352422d93b4839f01c41e9800b1862107c62741cd8a3e0fca0e5c3fb263506e608d830a835f01c401041ad8a5e23d20ccc0710775065e03883b0832b01c41da419380e254620c7d39308d50016144800480f70c3c03d418d87861bb20c3c6cd17b9060e2db819482ff1624269417d84d20e420bdc28f087d034606884e90b5501c6003807108e904362a88559143d01c608686f500e1043603883af021a178400583ab08fe0fac0bd91b9092905ee3d1913128e10436577837f00e20eac627858d03d6296487f87ed1cca080c522810c82b731ac0a6cc65220a318a060c3c9018104d690c90cc824733bc0058b1082272b440058baa81df2e9c0058acc81a7001c23a40c18f3621cc08b910b0ac2157c9d1407180e2001c37d40718182042c03840c18182034c038800b01de0dc40898acf182e2c4c18383c50362512c1f585610f46205c89885510b822d4427481971685044e1b8800b0b0250cc2c5800b0bc2547c29c864b15c503be038800b01a62be41d4800b0b022bb42c58428818301c40058af900e203041db80d306e603ba080c559142103be1c280ef0016282c080842f1425034e1bf807101820edc0d681130016288c60b8b130ab206bc18383ef22fe1e8c0bc913120f64cd40694113870a002c0778a1081fb1dec50d40ef8ab2507c3fb87a500160fbc18380fc81830ea4038800b15da01c400580c115f1034e5a8913d168503061b98071001614f49ba8aea81733d048178521208101f62a8938080e30dfc038407984961c3c3ff407186e6001c633837d00e201f454b8a73142e28b451c81e50362162c05c8a7f07523044323830327722a340608a8f00f206a42a8907b23d2487c3f883bd01ee2054945909d0cbe52cc54840c18c8e034427491e2817307940d8926b07961d4439f91e921e205e454992d1227a2a3a03ec07100fa33c4596806f21fe46843f683cb1cca346408980ee80fb2bbc0388559283e1fb48788e6506fa01f405c814d0752304452894a1149602c60bc80a9a27a318203ec559283e1fb48788e650b161adc74381230dae05e489e8559088a195428c8ce880e30df403880a914fe2a5c50b8a3907524504608865f0606034c4be80b115260304274807d151d03069588e59273901f627784df00fa2a32058c3a91822191c2c590a5227a2a3c06884e9016102a6038837d01522fe46788d19165a467c1d4914121fe05e40c18c110cbe1fc46aa8303102a44f42a98d4681531564038837d01720ea48a08c110cbe03045848ad7283e0c0c3f787f1229e205418a939d132613bc27484df164602a459240c1a282197c1d48c110ab20df487f814d0fda1fbc3f8877914a2453c40a90a5069644f414f82a317e633a41578303035e0b6c3458295039d02e62c58b1719b243fc09a919f01721fb40bc91390a6234441ff84e90c8a17a2038c07114b101f68b18a9080e30e141db837d00e215641c283b71292251c5fc8cf1165a467c0d7858d03d643fc0bc81830fda1fbc6aa8e65229e145c89d8205062a073c06289f500da01f41a9834b1a7e47fc2f187e7004a040c48185db05ba1f92038c2c500e20432054d163164d01c62ac90a5069644f48ff80710caa2c92038c58b0ab216a487f94570fd61fb43f780c11cca453c743817f02f6195429883f90a2e156449c8bf319d224dc18a81af039e01c403e8d370fce178c01280a922b1053687f87ed1cca43c409a83a9182229440d481831496528209accd9257e345205cccd917d602e468741238ab243fc3f68e650caa048a099c7ff004a040c11e87048247048c0d4410d821a2bba091c1eb2571044e0f292852572510c0bc8d55227a351a086c1eb21fe1fb47328eb118c9042e003843a8203283c1d48a1481fb2b8c1d48aec81830fdc28a80c081f313c42758d3681e3137c57940c7800e031a06bc00718cd034e2cc89fb0fda399487889588197002c61f40c18d6e07ac3da40afa30e1c2a052c179092a518a04fc179092a15d204bc00b18c1025600589c4810f07c458b407787a62842037cba900162b3a02fc89303cd01666a490cd19d1014e6de8e0f068a385a003c6f90dee016402980070a8e16042b986cf0569016603b86f70df2) (q (ReplayFast.packedGroup 6 0x97c1124199858a06620cbc2c5032d0c4e189822481c7038c11242b98572089214ac6530449039e073822484e718b41394293852a0a4a098c00d1f41005600a8130841b0054106437d802a4cca012c015004901e600a807881b3005406c408f802a023a04ec01501390dee00a844886e700543274371802a551a1b0c01512cd022e00a808a86bb00548fc40df802a037a0fdc01503f50d6600a90ac86ab00549504353802a17aa1a7d411168505de00a81dd02ed0d2e0cd819f009a4d72198c3dd06610ce600386df0df50cc64388044865b1bcc25a93ba862b0cfc010430b9742002c5634309884e002c2124305a93a34f426d8d4c81bb00542a780dd0436429a042c00700160c045fb8bf5010a2fc2180c00700160b7c5fb42e3a95a53c44f942df801606a49d88b6085b74c4c880833b053d0b4e70991d11b790b061248460850f0bac869402d805a0a1c171401f803e239c13d852111d9007e16582d1003d0ad603882c08547409c77382c920310a866f18df30596379a14bcde509fe367214ac2d305b241041a1902685270a4c196834305aa3b62149cef505aa3b8a148c8910522137c2718a00852322444ff84f51add09fe7fd82d71d8909ee0d98ece84f3400c8178863207109de2ac8fbc84eb2224a58426986ee0c7212cc8d9001621f2125c3ad044908b61168ae8848711e463b4233858e3f341a28fd484633f5c7f083451e51085e1df832307d21e6c3d1878f2262085c2df40c18182307a112cae30016304210bc5610abe0e2a108d23d2121083e3cd87a30f8e44c49b541c385fe070c0e740cb8196081c26a84e11691081e6a2800b1681032e26f80cb09d2002c59e420389be13a463a41f9a2020cf20f7c0e108ce1dd20f6cb6100162ae20afc2e5256d047e0af811f098107662958bcc83a3074481890390cee40ea0e8c1d10d0219ec81f41d183de40ca0e7cfc90cfe1a1483541c38cfa1a1c83441b99422061457440058bea00120d2c5590aae286207dc1b901f5033627b80cc832305e40fc418f96222d5c2378b1c82b713348a8414d87962dea09ac0590041025612c80951c860a5c7b640fb8e3e273207cc0f51b7903a600a834e8193175419d409784f609e42ee801906750096049808d03860094198836c812b096414982911c9d01f626f84f5133101ee7d98f79051a3e4a032c1790bf214c202cc1a500b2046c0e781b50b6e16e403280230dea1ccc8a090b701ee197c21087fd098644e400584f513f61fac3e384b11a9e159c6a140658046073c1bf86f503a1008e01183ec80b3008c02c81cf0016019406481f700f64d7424a82170dea01340c8894b041a27da03dc5b9039e016403280c9036a16dc2c6800b0b7a54a43999141216e03dc32f84c3084218044f840658046002c03286f518d501960e78059001603242de9529139627d411a837f13ad008e011807b046221e40328023001644e4630407b8046073c03281a50dca002c2de85a32632085c03d8191092901ee46c81f7041d008e0058c650016084401181ed186206247c54023812e084403281a508da06a4118807b213a154427a802280f7002c631846d0352084408d81a50dca163403d8c3f0d62081a03dc00b230e03dc0ad40658dca069404a806500f601f400580f90b1a17043f6800b18c221d42de407d8a2e1b9423193b50b7901ee03e8095001601ec62f4085831249e203dc1cf00163194630807b24f22f340c4837b186101f6005809500ca06940e782310b4a1b0c0fb80850b1a01f40da80231022461c919865f077a44343588c3e804716342df87f70e5e03dc1d6800b00463042042c5b929e101960d280950236002c09a82310d8616342e087eb0f8e07dc37285b70b72143c07d88fb08b6019449f893306364eda032c1a503ee08c436185b711f616342e087ed010a1b940e781b5001619c40748fb726ba12541ff8179009a06440ec847d1d0a3184233848b004a0ff403290b681f7073c1bc800b00fa06940e781b50b1a03ec07b8c3f24661ac41de822481f7002c0a64095834a073c0058203034a1b940e7858d0016527404a893f1266215c9ac953f063603ec3f54095842208c42d181a5039e145c9ae8495046601340c8818f012908ce10881cf076608c404281a503ee12540c8820d012908c637285bc84231b940e7800b034a080c00589c5034a073ca9f80f704210896a4e80e922190846005815a841f2714106c1b50456173a103c5510b72441433284df01ee44341de820e8407090c4e241d180163194618823518d106960058059189d04d6a5394ae819713a426f893f2446350a02cc05901131bd41034059811207ac2c6800b03da16f406581d1026a125489c817900b2080a09ac1eb0b1a002c0d2818b0aa2062409a41d18b1a002ca5685c10fda39940e89481092907460f5858d001601f409a81d1031504d665b81351929032e1bc81ce80b31d0c732910b0fda032c8d28058834b163410181a5031507b61bf81ce819727dc86689de8113081c37a81cf001602244a5890523660dfc47b4089839e06d41159117070a16dc2c6800b07020dfc1bc820d0422084c2bb857d0afe07cc34b8089013a07b406591b306462fec2a784a71cc63f9c7e2828f1cb5032e0e783790195084e1158f5e8423325465b90cd0d620f3435d88411f3244c46558211195e) (ReplayFast.packedGroup 6 0xd0c7dc420da0b23fac1a19042831f001c091801700d6063c0058a950f0e356a0c7c071000e063a0fec343068e3d220e5c57b288a0e9a0d8c4f509de26b20d5c00716ca007c5fb41a580d64ec40d44169860a002c0f7415f834a057c26a8168834b13a426f8d4283372e9c26f8ba2830f0bc417d816282d3001c5da801f1a99057e0038bb1003e351209ecdc71b660d046e741179b8e032e6d983471bb9030603880898762174c0af401f8182022400f40c180162bec060810a803f007c1bc80ca820b41ec88894ca803f007c29f40fd800e08da065c0cb000e10ec29e80fd296e1fdc3d2801f00162baca07837703b103f62a386f5049614f406081ab0ab2002c03880a5074503c607e94c88197065406586f527f5032e00580cb142a15640d592d48197002c0038b1c803f032c00f80c10ae5032e00f81b10016001c2568b56803f042c1e281b107d21e8c8988d910ac2078c005800729864b5c2e080f10196007c07e40cb80e24b5c2ab834d0016001c96c84e909be032c0f782011661032e038834d0016001c08289992272032a082c20115e103c61e281b107d21e6c96b85570f4644c46c885610b82445408b947501ee002c59a84e909be31dc84e8b4681331bd40cc406589d21914032406b80e208b2011c8c51d22047476e40179a2e002c58e40038006008c0cc400385d20064378809904ba034c02c824700062bcc27d81090395000e04c825b048e09745ef822b000642340cd84a900e6039c14d82a902c6141489e90dd01e2005c0df806b01b210d42bb857f06e61292078c09904b604f4123825d003212a41bb8003211a01cc19d80e90329000e0698099048e09745ef84a900e6000c2db81050206051c10d861b0a3a153c30a837309be415c0c3902a8007091c0698059013209745ef822b003e006412d80e70cbe046c12785b708da0a6c1548377090e07dc1e582f706ba036407b81050212051c30d807302d21474170854f053e108430a907123fa16142df87eb0f8e000c078868509622bca078caef15e60fbc26f820e800703c47aa8eeb1cba402c80e802b0006015412080ad0e3221fc13141878d0a1a0c82a4099813204f637a80188133039c00c8195027a0bdc25082e109f601cc1ec83a9053e0b6c0a38098827b0ea4192401f803e0692083d041206e1a0481e4099a30e48cc846854d067618fc03940238dbe0064378802300e61694038834d0b6e065c1da81f7013242348c392330676152c14f80e1830e0f0204cc3ab05b604e448e402388c613ec08380190b4a1af40f381f506c1007e89c810c8033007c37c813d003e0064027935d008e100402580110b4a091c04e80710dbe04d425084a5099e116c011820d01c22d2459b8099144207f4211825d0956521c3e740e1826a0382011c02316562c9c5918497269e4ac2070c0e107dd0836183830d04ba07620fec1ef16922cdc56f809903f907be0e78b4909b62cda0e7c4ef09be2cca09ec019009e0104282845881332d5c3328b488033007c00c813d0a0a01c41da809904c904f628285a5048e16dc14a83bf044a07bc2bc846506ba10b433582e90385007e36786fa803300642d2935d039e007c14a80e7077e01c425284a10af2116c2bf8467049604d4117824706ba133c2db813d04d6174410681052531083609a835d01b208841de822b048a1e6c3d1910b2262083458e8b57114e2d22122c3eb061a0762117c023162e2cac5978b270b0e4eb2106c1a50b8504f6123813d028e2f7c1bb83de827b0e0409a84cf01b20ef41bb83e5031e0fa4070c1a52969007e00c81cf26ba169412386e30e9e01c413682650ba2174c33586db003e119c07084a4803f0e0403885a50e9e0d7409e84a5094215e42bf801f0292051c15f880083e7239c82082d11dc504ce80782a305a23b6200fc4cf06ba04d42db80d904420ef41dc819f032e05748c38133060e007c5a78a9b143d007e00f80b882670c6c0118b2b0aa204ca09ec19703ee54ac0e1813d098d04ce099858716124ba459740239652008c6a941d187be2f7a0e7c5a5045e141c2e54019848e43744b786fb227a006400e81f5041a0d5c1a54019a1ba073c89e85a10c0e1b74122801904b60e0495641cf848e0d7486e896f0df6168430385b706e2186c1da826b03e60a5418983bf216e0bcc1f68483038707440e18683039d0fb64b786fb0b6e1b6c47d43e596122cbc50b8afd0f1a2c5a1edc05918cd0d862db8cb9048e186c1b0804f093d0f560b2938702c50b160058470856b0b1415a43d3858a4d1a112c65704490f461628442879b0b14a3c41ad858a06b2074c0e904490f2e40e822486e70dcc11243a987520892079c2c501e50f2616288d481d70b1407542bb858a0aea1e0c2c509310efea3d822487770b1447a43b9858a204a195c2c506550ede1628cba80930b1402443b5858a47c21d8c2c525510ebea138224875b0b149e940df81be08921d5c2c5104d0e76162928c871b0b1499c438b858a12321c4c2c520e50bde17b822485f30be411242ed85da089212ec25d044909b6162826c85e30bc411242e985d2089217dc2fb04490bd617a822485cb0b9411242eb85d60892177c2ef04490b9e173822485c30b8411242dd85ba089212dc25b0449099e162826684cb0b141324317858a0c5a18cc2c506310bf617e822484bf))))) (q (q (q (ReplayFast.packedGroup 6 0x145c1c885790a9215c40be82870135014e038808d064a0e04029808d00e20ed417a803f0af2145c1c88571080e001c11e8dd70d063762029c51d0a2e01c4046804f076a030c0d1851b04960cf4174805300d5030e0468517072201c41da82f50af215c401f840705d20c94035804f0a3a0ddc1c094450342014ca268c68816f152428292fc8137101c18e408d80e209fc09e8247013609fc020854908a20b84046803b007e001c03f828103be001c01f80b6811b15f42bc851d011a050c061861a850308f405b427f8a92115213dc30d15dd053ea1e8b2881b736646d583451b45032e6e28e29068a387205bcd9b1bb2375423c80da8137152422a854908a2053c04d957305e9026e2a4827b0a0a140c13f80b705020f4c22a809b047a032a140c0b704fe15e42a48571094a0eb4020845481b7145c6cd8dd51bba36cc05680da816f09ec2818505087215241bf80b708a909fe2bc857105ea0a020cecb2b0622266a05bc23d1baa11b412385170a3a01040ce8dd71b6617cc01c84050f52436413f82b505f202dc17585d71bb200ec6e683631b590ad62bc8571050300fc252427f8af215c406586e3094909ee2a4845084f32a4c0058a1e84db04a42c7426387b20062065c0cb04c601c497240cb9b8e01ac2ef80ca84c702dc0138dd8846313a427a8996845b3ae475383431d5d0326989837d06b101f6064807d09c62d22064c07d1335004613282670022032209bc559026e52da10acb4f092a2d52108c3d905b507e6038838283bb0ad417041d7859a0bf2096c32900d5025e1e186bb030a150a009c00f002600441084085968e137459a4023864a0f4c1c684a08013008c004812d012e38e2011c0230109075602c8ad6825b04b44628008837b1f8c3b5871700aa10f443193e1010106ae801903904f2033c2c741878d56367a0c0cd871b12160a096c8c502590596165827f04f63b4c3558e2e82af41ec59792b51611052e0fb8196827b0aa41e4412f99de016458441278dea04d2070c39f01c104960f2858d2a4201aa090c15702960bf208bc18114b1044603580070016007c5668a0b220e0f3a07cc00b050103d61c181dd063502ae7ec8fdd1d7a02ac7844097824e04847184023824a008a042ce91025e15b2034c23100d23cec1a18f4480d30d044894061845e08b201fc071000e01842db8069007e1b7c19c8195238a54a41bc914107261ccca2281ff09860752034c06105ce1b7c0ca829f067100fe03085b7007e0b9c17b82fb05e201c403586df067206541a6914107b20e140fb8097010a177428d93d527760ccc236826d091201a4131408580e2001c04280af047a04fc084885d0c2e0ab418d40978dbe0654030833907b245040388007099e025c042823d015e04fc084885d0c2a115c0b44097899e018436f819503ee0ce41ec8071069a16dc17382f705f60bc412c80070bba146c9ea93bb06660cd42448469224201a41c182ad0506022c11e82e3058a0442042c07101fe4c4c0fc833a80f70d9404b4061810a01ec0308381007e0bdc178806b1222076408b80f901ea0d04707411780d6077c09e4085867216d4030838126ca01ec01f82f705e201ac0ec87e503be025203dc0610702045c0388339069a16d436f8195007e0bdc17d82f107260e6ca2280970de618a40d5854f0c2a19bc8ea82a3098612f42c1807b0a46077c0c3407b83c2059405080430a6206c403d80848363001c171801f036203ba042c06b010a01da0d5c38100d601c40b981d706761f949ea81ab00ee11b489e82de80c3045c0388339069a16d436f8195007e0bdc0358007046e02541c9839b288a06f42a68173067607149ea93bb00c209b48a94095863e02520dec071022e0e0c1418007046e0ce41a685b50dbe065401f82f705f60bc40358393288a1bcc2a786290c2a19bc8ea82a3098612f421983d524e60ab49288531022211c40058575042a53c478e411780e20ce41a685b50dbe065401f82e705ee01ac003837906ee0f5c11b81bd060a0e6c08b86df032a0ce4a04862904de01c41a685b5007e0964003854f08ee0dcc3378353097a180c2688582860b01ac1b6813d26c906f6003823700d601c41b381bd06d60e9c2bb92ad012a15d47b8800b003e3ddc55c40958fae3c9201fc179012a0c1401f8071012a067c28b80070b6e070436f8339032a450488091870c5211dc99d823c86371f940ec4305800e11d40fd8aef0503007c55d41fb801629649868b72812b0de401fc2f705e200fc0ee81db070202540ec40779572007c56b403f8dbe01c40cf8517070600340bc82e705ee0bc412c8007032a0a0419c85b5069a0a7c979931d055a01b401f81fb08ea0c142c2891f00ed0c1628b862b091244ca140c19f27ba4c7c2d093d480d301a414040db806a196c29087b30e421e1406d43018352354a151c5b3096d0a560358071026a0c02136c4930909098e74c828504da098c2fa906f0eb6436414a83471dde40dc3d3901e852b3cdc7508f3d015a1cc2136cec11fa23f6c7978ff31fee3fbc05687a70be243644164263a0ce0d1c7a9417580e20e6c0ba833684b7001c1204245868e3c72120c1db046d08be1178fed068a3f8a117c34706824122116cf471e560d0c7a74225850a050c3f241fd83fa3fdc7f283451e5d07f60fe904d06823d62110cf6b1f3e) (ReplayFast.packedGroup 6 0x9c01c82c7068e065c1c9803504b2001c11b823d0b6e054c09c80b50092036414588f101ca14842ba8c77060e42d201cc1db1c7500be15080488053003c01481db00e20ed49ae819e805301c437086df001e004401180270db600a41e98047065600bc023819704b216dc0a580b501e603ac13180d8805f003c0038052805301c41da8133007207cc09e817d005e00a476f8edb1c621aac76340298bee0b440d98ffb202639a41478028805f3b8481781ab1ce5009e038803b005e093c03f80810072009c70a408180e201fc28d819700d6001c1e9804706560224165808101950226023832b00e20f4c03f851b032e01ac0038dbd1c2e0d14707808181fe51140578375046d00be01d806b03ae3f542ef82c7068e37c41658de48047004436f806b00e2008c0cb8399005e177c03f8293052d00be00780230db61b840cb80e10b6e096a011c07100460aec011808d049e004436f86e100d600bc040802701950206038802300d61b7c008808d005e04f41da88f10db61b84003808102ca033c18383030302055406d8bf515ae4ec40f6408180d602040448e1901c102260358089068a384407040899b7e0382040c2d70d063b9475183451de500be03880890047004436f86db0dc201ac0cb839900d200bc16a8911121a0382008c00f000e00440118053870208da011c00f004608acaba4023832e16dc105801105560a9417f800f0dbe1b6c3708071000e08f408d815d02a21bd409a80230a2e4d74070809b01a613a427781e723ba102c101402395de0fbc3d1913108ea043440685c320f62cd426f91dd168d0046007831902ba05440a28197002208ac8c381f88023003c0038241092a1b7c370806b00e2004437a805300160c5406881a5052a06a45d08251031250fc011819b1e5d014e003807700a6007c59481571655014e00380ef079e04145614011800e202a007c1970182020400786df0dc2004401380531b8d009e2bc851700e20a5c1da84a500fe04f405b82d705a6090c70940118182003c36f8071025a009c0d6864307120042099c06b007207cc0998345030d04b609680810db61b8403881ad062e0e04070819f077637220d6c12d07321b6c370806b035a03820c9c473032642d2060c1970dc21b6c0078081004e03046e38dc901c1030600780c1004d06b66e88db5068a377a008c011057d04b6013800e811b0e640ee4081801e0b3c36f8197011a003c16786df11f202040cb86db0dc2093c03580950bbe03846ef83431ba102361cc88f88103065c00782d9049e1b7c09640358736065a017c02f006a41441a08f5c806b0d1c1a18f4a805f3fe479883451fd1003e00786df0db61b8403580711f82376c6ec8f6f068e0d0c7908fa3005e1d7405a82a70716207c0cb402f8732065a007c6df0db61b8403883b5001e0a0c7dd8ddb1bb23ebc04682a9053639447be8035008e00bc08d923708da218a017c055087a00bc13e8080806b39440148eb6802317940d688dc801f1b7c007807107a60f2408d83191f2e3adc0948e50801f065c03883d307921b7c007839900220d9415e400f8dbe01ac03883b707a6033c13385d304ca003c15f8035062e0592164d0611ea20d1482542c59d1639041a28e78857b009c3ae853b1f763adc7be83b52ae21dc215acb071642102450a41e786be0c9c59881ef03ee079a0f5ca1700b22a52043c08703d60cba043c08715850a2e7ec8ff105963f3a143c791070d0a06024935c84ff0424859807305fa04e4108400982c60024136c3a1003e27120e9c00b000e2dcc62f81d308e9091e005800707b507560de8ac3165e4aac59441bd80d607ac0de8ba520f6428c8d541bd80d64ec44fc41afa9222caa0d1c1af165506860038adf01b6445456e419385963f420c3c2bd1e6906060b282830536061c01881811d1641b480681bd20c1061e7ad8f511c8209b4799418180620d14825904f200e06f473c4165a0823d041a29026807301c41da806b006a059415e82cb12123ba401c813d1c6a05f4764828b037a3bc20bec365053600420b2c03500e20ed40358ed511ce3a6c1a28ecd027a05f4008836502c905f614d8164806b01ac16482d7006902ee1c9928a81371bfc05d82d9013500a621e8028806b0cfc811817d1e720edc1da901b027a00d4736417d867e0ed480d8345203204f47368035002240841ad83651c5a3ff43d4860d051e18b49b94035806a0a0c14d82a5204206f47fe40bb9d823bac1678ed0816702ec05981d682ab2fdc0058ade81c30e541cc80e08287002c04f85ec827707fc14f40db83aa2fda067c9091d49030e00395730332065c11c83d12769026e7e882d11d8100a63068621087a200c40287ab0e2e18440678028811b17cc2f885ef20c1014e02982a50275014e1528517009e4374038805300d60ba40c983cd0136023405bc06b0afa15ec2bc851b0a3a15c46d280db0302369c19d8365030d026e28b804f21ba146c28e8e21019636540aa8e2506760d9421e8dfb051e2ff2046c2a500e20ba4132800f2a2e174c16882bf0075014e1c682ec809f013c152809a809f01c4027808d00a6145c1c8846d0a920c9415480b708ae123c28180c3028601ac3518e290d06389a0a1c9cb06220c0459440c38a3614746de8e1700d60d1459f8e0e809f023402785170a3a0d5c0d1409b811a)) (q (ReplayFast.packedGroup 6 0xc42bf81f505860b04030803910da067a018c5b700d601c411480b3090218e416185830582386c70f83431bd900ae0148007056e00ac01486f5004208ac0e0800f04961b84038837706da2b5c5708ad5263e0f0c0d0402b805207042db8021001e000417282e10dbe01ac03880070fca03540ac813f050a423411488db0afa12fc02d80790086024c015830d035d00ae0558107068e3cfc3408f408053070437a85b70042003c00082e104961b6c3708541044615fc035807109020b0c160804480430144005800f049601ac03880150dea008401580490051005637a800b001e092c0358015001e092c005803480030004023804b06f2003c125806b0dea00c400ac1790312125400a405180e2049a027cb2f11062c22025c00115dd011e37a8001000e068c000800f049601ac0038029008e07ac50b804994fe46dc5164047801e00041258aef005701ac0388135083e00aa014ca991a36107c5974001801e092c368800b00521bd400084c1002e011c0248a24808f003c12586f5000e130411e84030da2003c12580170016011c50a80498ab209d2023c6df0d760c4426b8efa802f002c0358007002e2d5c51086bb0786025c2a181790429000600080290dea003c12586df01c6039c025801f04b2135c08580490226011c1de8bde8093007c005825900920ef41e18bdf1581012600590fb0091012e00581530386100c32f810b21f6011c024c6eb2abe157c13b8a14808f002c5128b4509d22a6a017c00b001e092c1e3804080531bd4000802f06f2003c125800b003e044c00883c7005201042604029801e092c12c8028805f002c007824b15da00041bc802e8073076c1b4836500c100be00f800b005e452455f402f87860044007824b04b2010426080298456038c0e84011803e002c007824b00d6001c00b8b57159a0f0c1bc8123110643340f1884304261e940ce83e68003001c23a86f50072000436f800f05fa0044007824b00e2093c014802f001601440238b5308064452023d06327fa09e2014c00b078e009c0148b150d76150c5094029801601ac191802906921e0451240118016003c1258379078e010400884c08083002c0358311129e0fac2b0855f0f361e8c8859131296214dc3748b2106de2c5201dc00b003e2b045688abf031a0e0403b401186f2003c038824b04b20f7c07c838104562f7c0ad804b002100e600080190dea2bbc007824b006b0de4018c071004204d4035805f02d6103c5cb401980322bba017d35d06ee0c9200cc00f0496001c00c801714fe0164015c125172d006600c800700d6107c6334019800e07ac5168a95236e1bd454c40018dbe003c17e806b0002027c038800b0372002c508800f049605e4028800b0da201c400386f5092a008c0528215021a0f0c13a827709820064a8540298ab2085a013c00b000e0ad458e401580e2001c5948d151aa604d40de400182f21254007824b0dea0de40008381002a2ca458d8b53161e063456e401580d6002c6238d5723663452000c38100d6062437a800f04960f1c03880010dbe0bf40ad83df02f23d34341902d068a4092008c071064a1bd436f86e104b2001c2db81b523fe00540f0804104d60dec2e885d30cd6070c1d2844d009e153a000c1790dbe003c17e824b00e201ac0008011092a1bd41bc8381064a056c01393170591009e0bc806b00e2056c0b2814f001604d401081d51a29008e0078179049601ac03886f5092a027c0a1801f15a20f3c5608097141500460bc8071092a050c014400182f21b7c00782fd049601ac0388007000205940088237047a1bd424a809f028600640118377078e063c88a950b04ee09e2008c1790dbe01ac484816503be0b1409484c10dbe01ac007824b045600441bc86f500be411c1a2905c802308ac007824b0dea0de41f040018dbe003c17e800100220de4007824b00e20e040ad401182f21b840038237047a0044013852c80231b7c0358179000e15d400583ef0f4644c436886f500320e4405c827918ee08542ac933480031b7c00782fd049601c4000838106f2056a000c1790dbe003c17e801100620004478806b00e215d40058029839a2bd2011c06b0aea002c0a7830d030a2832000c00f0dbe1b6c370802700e20c941548283049609240e3849506ea43741c881750872000470490210b06120c343901c800311b405680011b2e160c24182530d0e3a22000c12906a20002008c071001e092c12481790dbe3bd476a8ef10046056c14182a9053638d4764802b00aa1f8c3b4876b0f561c5c0088ee9004e071c24a80750105009e0038237047a1bd424a80190721008e36f8ef51de201c4007824b0492001c1ad83651d920a3430682710ed21eac0088ee9064a0aa41ba8e35046e08f4105811b02f6015c77581471d2500466d48e2d0c6a38d421c81df00820aa4051400f8046004400786df0db61b840358071004e00a40eb802f0466096c0ed85b702960a040cf402f8dc21b6c36f80110046003c01380291faa075c0cb806b00e200d41c98039058e0d1c01d8495005e077c035834703ae001c1458521008e08e41e78153003e11645948d531a76069427281931fe9011e0388007097208ac07b839d0132030cab984c1002604d48c08b29169e02145a3820f279500ee035802300221b7c0148fd500e2003c0eb86e10db6) (ReplayFast.packedGroup 6 0x4c37d800b062607e417482dd0006005c0114029800e133c0af8161003e0fbc036879f229e07240f88a30804f16d41b6886d26ca476c2bd93770de5008e1ad806b00e2025489d807b032a00860358385004215d400f8111079e1a8c03740219e223c4c78f80051e29005e0ca85b500e20f5c1c7819e8027002c03880170042008c00b800b00060064003823b05d20bbc0358071063a0aac136819f002654dc11040238046005c00080070df6002c001823b00320ba4177803f00d6118c01384a5009a00a403886c902de54148c04023802e001c005800304760064174806b004e008c28880fb0441008e0058019000e005c17480030476008c038819f0d1205b42154029863a0ddc198402780e20082011c06b00e2001c148850d044200860b88688802f0c740058007000608ec000806b00320ba404a86fb0b6a0bbc01f807105560ddca228175032a0d341c980bb0b06005c19d93bb065a476487980fb003b3ee41228f6a802f16d400e8173002e4604a5540198002066200bc6c90b6a14740b985830c6612f42a740158002001c37886fa802708b40958e4b1c860d0c72a400f80020652001c013001e000c00380010df6002c0388259032a06641a683d9230e48cc84692af037e037c00a801702b207e41ec92330a9a152c957803f230e16dc038825900320a7c17e80af04ba0cb406e401987b207dc170932b0559005e0008199007e0654005806b00e2058c46b8383055207f41cc81208027133c0078003000e000437d800b00e209640ca819907b2461c01f9233211a4abc0df80df002a058c009838305520d7415c8120802b0c4c0fc4013812207e2007c003000e000437d80070e660652001c001001601c412c806b0006086c0e081bb032a066401f8383001e235c15482ab012a02cc1cc835d007a0bf2007c00700021bec1238003043607040dd800f032a06648a08013043e06fc141803f00e211c400a82ef05ba0ba414f81ff09763ed47598f8500ba3daa00ac20904b23e4c15684bb04ba07fc0744013841201c412c8103021201cc10882dd05c2089401581d8801f000c123800700021bec005821f043a086c2a581a700e20964003819503320d348a0803f002a004c0848073001e07ba009c4cf133601f427684f30192081c0098b36802b066401f85b704b201ac00384f5002a098400b8973139642f44ce4017899e04245ef8013039d005600380150212005a00ac07d040208c2001c247000e000437d85b7001601ac0388195033207dc8a09165007e08f40a3813f0212000c00a84750a8e0434a0f87ed21522844035925515e9005632f80f7000e00040058517216e52aca0984210b0a168422c83ff00322d5400a8b4880330064010834f0b810086a5b80f080331fac3e38af309be12c2001d14122ca08f408481450cbe03dc2db81eb165a2cac59385590b1605fc2df8b250fda000c854827f24aa185485b8b28802b20e4103400f820606540388259000e152c2a6821b06ba084404982dd08aa0ebc20681828017002c123800e802315f40e5400b86f2000400386fb001e002c06b800f000206641c0800b002209b4003803f00d627ec3f68e65002a07949d89285031631cc05840158472002c03781ed0ace08d4187830b03520ecc00a938b022a0c7477e40158a2e16d40668067063a02842ff401180020044031800e8023003c0088001018e00540f484df003201ac9d880bc8033003c2cc85c10fda39949428179001601940544017800e05a489c8202802b01ac9d8859903ca066401f800b128a319462f81d30b761fb47328065040a3184062829880230f8c007caef003e2aec003847500020654007801103ee06d412c822b2a1e445caa0808f072605da008c00f06f200040da80070df616dc000819500e2001c1a683d90e661bcc85b80ed098604ea007c381000206545778007001e54a437d400f836e126c57a400180422bbc37a8001002e13040088379005d000600a8017036a002c007800105de0ba412586df00d608ac06986f509020de41ef8213044e05d40a48109041a12fc1014017800e11d4000801705fe126a00bc00b001e000417786df0dc2001c080800b05fe0fbc3cf87a3229e44c42df85c30b12133c00b8c7723b2137c5a34017899e13bc00c8735002e286a00cc203227207ba00bc735166243cc0c8913a802b03e4007824b00d6021c37a801906f200540278b16802b005400c40018dea0004010800f04961b440138029003e005c5608a0b15a2008c831402980422bba013c0010042003c125806b004e2c5c597808711060de458440278002003c125837900750006013800f0496000415780210dea00a401a8381006100d61e3806b000e2c5c0978b2f06460a1c86640318dea00c4010800f049600a41e3800105ca0b84038825900220104260822b12164c4c07a809c804f00c401086f5001e092c01483c700020b84157807107ca009c0c78035115e0e1a01ac06b06420c8c1178b1520c6284a018c6f5001e092c01483de8057022c156402980020704007824b005202fc36f84d88053003c1258001005218e41de85b700421b6c37082190b0623ec1b4802b06ee0682015c00f04960004170807104921474010806b0fca236c13d8068805300a400786e10db6092c000802b00e201ac37a802109020b842db86df0382))) (q (q (ReplayFast.packedGroup 4 0x3e2475b8f6f1efa02b42fa803305121834900875b0eca18b486c85cd04e61e647818fbf047e00547da8fab0c4209c415884ef02990036006800f0006001c005823700020654009856f00320ba416e82ef00e20c4c0a086fb1206007409881f906b60934010401d84b207e41eb8024801f0aac005826903f10036009800f0016000c07e80710bca00340cf85a10a52007400c82e9007e18240008195070a001c0bc85850aee0b7417782ff04b201ac37d830903f20d6c13783d728120d54437831d02320c8408d81610052142c2e084390fda1e0c1a4802b005a008c754402b9c8e39140028e4e804700b47bd85091ee50076003800300320bbc189810f004649947808eb31c9a0474136400f801600641748003001e001c11d806b0026161416e82ef05fe0004038801d070609b4141802b0b4200bc2ba801f29d203ba017cf111d2e017478a402b84da001c18480230b821fdc3d283ef18c231a42b38aee8047001c26781b121e60a4200ec269001f004c2b8856f00320ba4177800300160004035800706261bec00785a10a62065411b830903f20254a0483670a9e005c0b0801d0986080a00bc5710ade153c2d083970546112c179400f80320c4c17482dd0006002c0008007001e08dc0fc835b0041004e001800b000e08dc00380010032) (ReplayFast.packedGroup 3 0x3c7c7c3862500290076006806b1e2e0d1c7cd4015800a0a0c01b82b320dd004e00c803f001a3d8c7b686831edd0016000819900e2002c0fc800d000600040358007007e1bec2da8005032a08dc1eb801306d601ec9b28027012a15f4170886e8027001c11b8f751ef61a0c7be400f96f2007c63240058002002c0fc800d000600fc1ad8071000e065411b8385001e3e547cb80131efe001434981d91ec61dcc30f82f5064a1eb4756829d1f21004e03582e107320952007c00700d612740ec830d04f6045c0fd400d801a095c0098019001a15c42b7831326c90036006800b000603f400c82e905ba0bbc01f80071f76)) (q (ReplayFast.packedGroup 2 0x29c08f400980260014154800d0006006417a816704da0024302811521e606c200fc87107ba3ea47c786831f55004e009801d80160004002837702f2000c003801588ea07ec5758af9026e2842009c00100d6065400983990129004e0098019007e01ac00a8f21068e3f0200ac001032a0e1400e85fb0d06) (q (ReplayFast.packedGroup 1 0xbd4002825d04be0024154801d001a000c0058001000e1bec1bb801f09b21bc403880110b6a001c00a81cd001e14c489d801b0aee005c4378173038a) (ReplayFast.packedGroup 0 0xe002c0018237000200140cc803e800b00040cc801305c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29692 : (runProg 6 (evenMask 217) (s29692,get4 s29692 0) p29692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h56 h64 h78 h87 h92 h94 h96 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u92 Z3085 92) 124) 128)
  have u122 := (R u128 (R u124 (R u92 Z3091 92) 124) 128)
  have u116 := (R u128 (R u124 (R u92 Z3096 92) 124) 128)
  have u108 := (R u128 (R u124 (R u92 Z3097 92) 124) 128)
  have good : Claims4 f s29692 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3774,(R Z7507 u116 116),(R u1 Z3 1)⟩,⟨(R Z693 u16 16),Z4878,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1742,Z5391,Z1742,Z1742⟩,⟨(R u49 Z2532 49),Z6422,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z164,(R (R (R Z4136 u23 23) u78 78) u87 87),Z164,Z164⟩,⟨(R Z988 u87 87),Z5003,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1968,(R (R Z5567 u23 23) u87 87),Z1968,Z1968⟩,⟨(R u56 Z2852 56),(R Z6869 u116 116),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z323 u23 23),Z4470,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1212,(R Z5122 u78 78),Z1212,Z1212⟩,⟨Z2084,Z5692,Z2084,Z2084⟩,⟨Z3320,(R Z7062 u16 16),Z3320,Z3320⟩⟩,⟨⟨Z471,Z4745,Z471,Z471⟩,⟨(R u124 (R u92 Z1459 92) 124),(R Z5237 u96 96),(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨(R u109 Z2327 109),Z5856,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3563,(R Z7321 u16 16),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R Z7623 u116 116),(R u65 Z31 65)⟩,⟨Z772,(R Z4916 u78 78),Z772,Z772⟩,⟨Z1784,Z5453,Z1784,Z1784⟩,⟨(R Z2652 u60 60),Z6638,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z190,(R Z4188 u78 78),Z190,Z190⟩,⟨Z1021,Z5028,Z1021,Z1021⟩,⟨Z1992,Z5600,Z1992,Z1992⟩,⟨Z2964,Z6911,Z2964,Z2964⟩⟩,⟨⟨Z357,Z4530,Z357,Z357⟩,⟨Z1254,(R Z5147 u78 78),Z1254,Z1254⟩,⟨Z2175,Z5724,Z2175,Z2175⟩,⟨Z3380,(R Z7184 u16 16),Z3380,Z3380⟩⟩,⟨⟨Z509,Z4769,Z509,Z509⟩,⟨(R u94 Z1501 94),(R Z5269 u96 96),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u109 Z2360 109),Z6050,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3617,(R (R Z7348 u16 16) u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R Z7683 u122 122),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4952 u23 23) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1858,(R (R Z5523 u23 23) u87 87),Z1858,Z1858⟩,⟨(R u56 Z2745 56),Z6760,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u65 Z239 65),Z4252,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1093,(R Z5062 u78 78),Z1093,Z1093⟩,⟨Z2038,Z5624,Z2038,Z2038⟩,⟨(R u109 Z3139 109),Z6940,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z385,(R Z4563 u96 96),Z385,Z385⟩,⟨Z1315,(R Z5167 u78 78),Z1315,Z1315⟩,⟨(R u43 Z2222 43),(R Z5760 u96 96),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3439,Z7234,Z3439,Z3439⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4814 u23 23) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1575,Z5306,Z1575,Z1575⟩,⟨(R (R Z2459 u16 16) u64 64),Z6210,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3672,(R (R Z7393 u16 16) u122 122),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4052 u78 78),(R Z7828 u122 122),(R u65 Z125 65)⟩,⟨Z928,(R (R Z4973 u23 23) u87 87),Z928,Z928⟩,⟨Z1913,(R (R (R Z5543 u23 23) u87 87) u96 96),Z1913,Z1913⟩,⟨(R u56 Z2789 56),Z6794,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z277,(R (R Z4396 u23 23) u87 87),Z277,Z277⟩,⟨(R u94 Z1126 94),(R Z5087 u78 78),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2058,Z5658,Z2058,Z2058⟩,⟨(R u128 (R u94 Z3200 94) 128),Z6978,(R u128 (R u94 Z3200 94) 128),(R u128 (R u94 Z3200 94) 128)⟩⟩,⟨⟨Z401,Z4676,Z401,Z401⟩,⟨(R Z1385 u28 28),(R Z5198 u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2301 45),Z5791,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3493,(R Z7294 u16 16),Z3493,Z3493⟩⟩,⟨⟨(R Z613 u108 108),Z4841,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1621 u96 96),Z5347,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u113 Z2514 113),Z6298,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3733,(R Z7432 u122 122),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3813,(R Z7552 u116 116),(R u1 Z11 1)⟩,⟨(R (R Z697 u16 16) u30 30),Z4903,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1756,Z5417,Z1756,Z1756⟩,⟨(R (R Z2574 u116 116) u122 122),Z6436,(R (R Z2574 u116 116) u122 122),(R (R Z2574 u116 116) u122 122)⟩⟩,⟨⟨Z172,(R Z4156 u78 78),Z172,Z172⟩,⟨Z993,Z5010,Z993,Z993⟩,⟨Z1975,(R (R Z5575 u23 23) u87 87),Z1975,Z1975⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z6874 u116 116),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z335,Z4480,Z335,Z335⟩,⟨(R u56 Z1217 56),(R (R Z5128 u78 78) u96 96),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2093,Z5700,Z2093,Z2093⟩,⟨Z3325,Z7070,Z3325,Z3325⟩⟩,⟨⟨Z478,(R Z4753 u78 78),Z478,Z478⟩,⟨(R Z1488 u30 30),Z5247,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u45 Z2331 45),Z5956,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3575,(R Z7328 u16 16),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R Z7641 u122 122),(R u1 Z36 1)⟩,⟨Z776,Z4925,Z776,Z776⟩,⟨Z1807,Z5498,Z1807,Z1807⟩,⟨(R u113 Z2708 113),(R Z6694 u122 122),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z194,Z4206,Z194,Z194⟩,⟨(R u92 Z1029 92),Z5035,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1996,Z5607,Z1996,Z1996⟩,⟨Z2971,(R Z6918 u16 16),Z2971,Z2971⟩⟩,⟨⟨Z365,Z4536,Z365,Z365⟩,⟨Z1278,(R (R Z5151 u78 78) u96 96),Z1278,Z1278⟩,⟨Z2199,Z5736,Z2199,Z2199⟩,⟨Z3394,Z7190,Z3394,Z3394⟩⟩,⟨⟨(R u43 Z516 43),Z4773,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u94 Z1550 94),(R Z5275 u96 96),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6088,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3632,(R (R Z7372 u16 16) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3977 u78 78),(R Z7710 u122 122),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4958,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1863,(R (R Z5527 u23 23) u87 87),Z1863,Z1863⟩,⟨(R u56 Z2750 56),(R Z6767 u16 16),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z258,Z4351,Z258,Z258⟩,⟨Z1098,(R Z5066 u78 78),Z1098,Z1098⟩,⟨Z2046,Z5631,Z2046,Z2046⟩,⟨(R u109 Z3147 109),Z6955,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z389,(R Z4584 u96 96),Z389,Z389⟩,⟨(R (R Z1328 u28 28) u30 30),(R Z5173 u78 78),(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R u107 Z2232 107),(R Z5767 u96 96),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3455,Z7242,Z3455,Z3455⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4818 u23 23) u87 87),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1582,(R (R Z5328 u23 23) u87 87),Z1582,Z1582⟩,⟨(R u128 Z2481 128),(R Z6236 u16 16),(R u128 Z2481 128),(R u128 Z2481 128)⟩,⟨Z3682,(R Z7406 u116 116),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4081 u96 96),Z7837,(R u65 Z130 65)⟩,⟨Z932,(R Z4981 u96 96),Z932,Z932⟩,⟨(R u109 Z1931 109),(R (R (R Z5549 u23 23) u87 87) u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2830,Z6806,Z2830,Z2830⟩⟩,⟨⟨Z292,(R (R Z4401 u23 23) u87 87),Z292,Z292⟩,⟨(R u94 Z1132 94),(R (R (R Z5102 u23 23) u78 78) u87 87),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u56 Z2063 56),(R Z5664 u96 96),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R Z3234 u64 64),Z7018,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z406,Z4703,Z406,Z406⟩,⟨(R u92 Z1391 92),Z5209,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2310 45),Z5809,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3500,(R Z7300 u16 16),Z3500,Z3500⟩⟩,⟨⟨(R u45 Z627 45),(R Z4849 u96 96),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5362,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2518 113),Z6306,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3756,Z7440,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,Z7571,(R u65 Z21 65)⟩,⟨(R Z748 u16 16),(R (R (R Z4907 u23 23) u78 78) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1772,(R (R (R Z5421 u23 23) u87 87) u96 96),Z1772,Z1772⟩,⟨(R u49 Z2588 49),Z6452,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z179,(R Z4166 u78 78),Z179,Z179⟩,⟨Z1001,(R Z5014 u96 96),Z1001,Z1001⟩,⟨Z1982,(R (R Z5586 u23 23) u87 87),Z1982,Z1982⟩,⟨(R (R u56 Z2866 56) u64 64),Z6895,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z348,Z4496,Z348,Z348⟩,⟨(R u56 Z1221 56),(R Z5133 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R Z2101 u120 120),(R Z5709 u96 96),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z3339,(R Z7173 u16 16),Z3339,Z3339⟩⟩,⟨⟨Z489,(R Z4757 u78 78),Z489,Z489⟩,⟨Z1492,Z5252,Z1492,Z1492⟩,⟨(R u45 Z2335 45),Z6008,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3591,(R Z7336 u16 16),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3877,(R Z7673 u116 116),(R u1 Z40 1)⟩,⟨Z821,Z4932,Z821,Z821⟩,⟨(R u107 Z1827 107),(R (R (R Z5511 u23 23) u87 87) u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2718 113),Z6719,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4220,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1063 u23 23),Z5046,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2021,(R Z5611 u96 96),Z2021,Z2021⟩,⟨(R u43 Z3018 43),(R Z6925 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z377 u16 16),Z4552,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1292,(R Z5157 u78 78),Z1292,Z1292⟩,⟨(R (R Z2205 u108 108) u122 122),Z5745,(R (R Z2205 u108 108) u122 122),(R (R Z2205 u108 108) u122 122)⟩,⟨Z3412,Z7198,Z3412,Z3412⟩⟩,⟨⟨(R u43 Z531 43),Z4777,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R u94 (R Z1566 u78 78) 94) u96 96),Z5287,(R (R u94 (R Z1566 u78 78) 94) u96 96),(R (R u94 (R Z1566 u78 78) 94) u96 96)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6118,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3639,(R Z7380 u16 16),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z87,Z3984,(R Z7728 u122 122),Z87⟩,⟨Z894,Z4965,Z894,Z894⟩,⟨(R (R Z1884 u108 108) u116 116),(R (R Z5533 u23 23) u87 87),(R (R Z1884 u108 108) u116 116),(R (R Z1884 u108 108) u116 116)⟩,⟨Z2779,(R Z6775 u16 16),Z2779,Z2779⟩⟩,⟨⟨Z267,(R (R Z4374 u23 23) u87 87),Z267,Z267⟩,⟨Z1105,(R Z5072 u78 78),Z1105,Z1105⟩,⟨Z2050,Z5642,Z2050,Z2050⟩,⟨Z3158,Z6965,Z3158,Z3158⟩⟩,⟨⟨Z393,Z4616,Z393,Z393⟩,⟨(R u94 Z1338 94),(R Z5181 u78 78),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R u43 Z2243 43),(R Z5773 u96 96),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3462,Z7274,Z3462,Z3462⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z4825 u23 23) u87 87),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1591,(R (R Z5332 u23 23) u87 87),Z1591,Z1591⟩,⟨(R u113 Z2506 113),(R Z6252 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3707,Z7417,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z149,Z4092,Z149,Z149⟩,⟨(R Z958 u23 23),Z4991,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1953,(R (R Z5557 u23 23) u87 87),Z1953,Z1953⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z6824 u116 116),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4416 u23 23) u87 87),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u94 Z1136 94),(R (R (R Z5107 u23 23) u78 78) u87 87),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2067,(R Z5670 u96 96),Z2067,Z2067⟩,⟨(R u128 Z3246 128),(R Z7027 u116 116),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u65 Z440 65),Z4732,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1442 92),(R (R Z5224 u23 23) u87 87),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u109 Z2314 109),Z5822,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3519,(R (R Z7305 u16 16) u122 122),Z3519,Z3519⟩⟩,⟨⟨(R u45 Z634 45),(R Z4861 u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1678,(R Z5373 u96 96),Z1678,Z1678⟩,⟨(R u49 Z2524 49),Z6334,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3761,Z7470,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3832,Z7584,(R u65 Z25 65)⟩,⟨Z753,(R Z4912 u78 78),Z753,Z753⟩,⟨Z1779,(R (R Z5430 u23 23) u87 87),Z1779,Z1779⟩,⟨(R u113 Z2617 113),(R Z6488 u122 122),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z186,(R Z4182 u78 78),Z186,Z186⟩,⟨Z1016,(R Z5020 u96 96),Z1016,Z1016⟩,⟨Z1988,Z5592,Z1988,Z1988⟩,⟨(R (R Z2942 u122 122) u123 123),Z6902,(R (R Z2942 u122 122) u123 123),(R (R Z2942 u122 122) u123 123)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4514 u96 96),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R Z1250 u87 87) u120 120),(R Z5140 u78 78),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5715 u96 96),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3372,(R Z7177 u16 16),Z3372,Z3372⟩⟩,⟨⟨Z505,(R Z4761 u78 78),Z505,Z505⟩,⟨(R u94 Z1497 94),Z5262,(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u45 Z2339 45),Z6034,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3613,(R Z7340 u16 16),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R Z7678 u116 116),(R u1 Z44 1)⟩,⟨(R (R Z827 u78 78) u96 96),(R Z4942 u96 96),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1837,(R (R Z5519 u23 23) u87 87),Z1837,Z1837⟩,⟨(R u113 Z2726 113),Z6736,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4232,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1076,(R Z5057 u78 78),Z1076,Z1076⟩,⟨Z2029,Z5617,Z2029,Z2029⟩,⟨(R u45 Z3119 45),(R (R Z6930 u16 16) u122 122),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z381,(R Z4558 u96 96),Z381,Z381⟩,⟨Z1302,(R Z5163 u78 78),Z1302,Z1302⟩,⟨(R u43 Z2214 43),(R Z5754 u96 96),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3432,Z7223,Z3432,Z3432⟩⟩,⟨⟨(R u107 Z548 107),Z4793,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u94 (R Z1570 u78 78) 94),Z5298,(R u94 (R Z1570 u78 78) 94),(R u94 (R Z1570 u78 78) 94)⟩,⟨Z2435,Z6176,Z2435,Z2435⟩,⟨Z3654,(R (R Z7386 u16 16) u122 122),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4012 u96 96),(R Z7806 u122 122),(R u65 Z115 65)⟩,⟨Z908,(R (R (R Z4969 u23 23) u87 87) u96 96),Z908,Z908⟩,⟨(R (R Z1889 u108 108) u116 116),(R (R Z5537 u23 23) u87 87),(R (R Z1889 u108 108) u116 116),(R (R Z1889 u108 108) u116 116)⟩,⟨(R Z2784 u120 120),Z6781,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z271,(R (R (R Z4382 u23 23) u87 87) u96 96),Z271,Z271⟩,⟨Z1114,(R Z5080 u78 78),Z1114,Z1114⟩,⟨Z2054,(R Z5653 u96 96),Z2054,Z2054⟩,⟨(R (R Z3184 u30 30) u64 64),Z6971,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z397,Z4632,Z397,Z397⟩,⟨(R u94 Z1350 94),(R Z5192 u78 78),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u43 Z2249 43),(R Z5781 u96 96),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3467,(R Z7281 u122 122),Z3467,Z3467⟩⟩,⟨⟨Z602,Z4836,Z602,Z602⟩,⟨Z1614,(R (R Z5338 u23 23) u87 87),Z1614,Z1614⟩,⟨(R u113 Z2510 113),(R Z6278 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3713,Z7427,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z159,(R Z4124 u78 78),Z159,Z159⟩,⟨(R Z983 u87 87),Z4997,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1962,(R (R Z5561 u23 23) u87 87),Z1962,Z1962⟩,⟨(R u56 Z2844 56),Z6835,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z309,(R Z4432 u96 96),Z309,Z309⟩,⟨Z1140,(R (R (R Z5113 u23 23) u78 78) u87 87),Z1140,Z1140⟩,⟨Z2077,Z5682,Z2077,Z2077⟩,⟨(R u128 (R u124 Z3302 124) 128),(R Z7053 u16 16),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨Z459,Z4739,Z459,Z459⟩,⟨(R u124 (R u92 Z1449 92) 124),(R (R Z5229 u23 23) u87 87),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u109 Z2322 109),Z5842,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3528,(R Z7314 u16 16),Z3528,Z3528⟩⟩,⟨⟨(R u109 Z663 109),Z4868,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5380 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2528 49),Z6350,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3765,(R Z7484 u122 122),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3794,Z7508,(R u1 Z4 1)⟩,⟨(R (R Z694 u16 16) u30 30),Z4884,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1743,Z5396,Z1743,Z1743⟩,⟨(R u113 Z2554 113),Z6426,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z165,(R Z4142 u78 78),Z165,Z165⟩,⟨Z989,Z5004,Z989,Z989⟩,⟨Z1970,(R (R Z5570 u23 23) u87 87),Z1970,Z1970⟩,⟨(R u56 Z2853 56),Z6870,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z328,Z4472,Z328,Z328⟩,⟨(R u56 Z1214 56),(R Z5125 u78 78),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2086,Z5693,Z2086,Z2086⟩,⟨Z3321,(R Z7064 u16 16),Z3321,Z3321⟩⟩,⟨⟨Z472,Z4749,Z472,Z472⟩,⟨(R (R u92 Z1460 92) u96 96),Z5241,(R (R u92 Z1460 92) u96 96),(R (R u92 Z1460 92) u96 96)⟩,⟨(R u109 Z2328 109),Z5862,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3564,(R Z7325 u16 16),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R Z7628 u122 122),(R u65 Z32 65)⟩,⟨Z773,(R Z4919 u78 78),Z773,Z773⟩,⟨(R u43 Z1789 43),Z5473,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2682 49),Z6662,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z191,Z4190,Z191,Z191⟩,⟨(R u92 Z1023 92),Z5029,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1993,Z5602,Z1993,Z1993⟩,⟨Z2965,(R Z6912 u116 116),Z2965,Z2965⟩⟩,⟨⟨Z359,Z4532,Z359,Z359⟩,⟨Z1255,(R (R Z5148 u78 78) u96 96),Z1255,Z1255⟩,⟨Z2176,Z5727,Z2176,Z2176⟩,⟨Z3388,(R Z7185 u16 16),Z3388,Z3388⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4770 u23 23) u87 87),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1506,(R Z5270 u96 96),Z1506,Z1506⟩,⟨(R u109 Z2361 109),Z6058,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3618,(R Z7349 u16 16),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,Z7706,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4953,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1859,(R (R Z5524 u23 23) u87 87),Z1859,Z1859⟩,⟨(R u56 Z2746 56),(R Z6764 u16 16),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z244,(R (R Z4260 u23 23) u87 87),Z244,Z244⟩,⟨(R Z1094 u87 87),(R (R Z5063 u78 78) u96 96),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2041,Z5626,Z2041,Z2041⟩,⟨(R u109 Z3141 109),Z6942,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z386,(R Z4568 u96 96),Z386,Z386⟩,⟨Z1316,(R Z5170 u78 78),Z1316,Z1316⟩,⟨(R u43 Z2223 43),(R Z5761 u96 96),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3451,Z7235,Z3451,Z3451⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4815 u23 23) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1576,Z5312,Z1576,Z1576⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6214 u116 116),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3675,Z7399,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4056,(R Z7833 u116 116),(R u65 Z126 65)⟩,⟨Z929,(R (R Z4974 u23 23) u87 87),Z929,Z929⟩,⟨(R u109 Z1918 109),(R (R (R Z5544 u23 23) u87 87) u96 96),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u56 Z2792 56),Z6795,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z285,(R (R Z4397 u23 23) u87 87),Z285,Z285⟩,⟨Z1127,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1127,Z1127⟩,⟨(R u56 Z2059 56),Z5661,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u94 Z3204 94),(R Z6980 u122 122),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z402,Z4689,Z402,Z402⟩,⟨(R u92 Z1387 92),Z5200,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u45 Z2306 45),Z5795,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3495,(R Z7295 u16 16),Z3495,Z3495⟩⟩,⟨⟨Z618,Z4844,Z618,Z618⟩,⟨(R (R Z1622 u87 87) u96 96),Z5350,(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u113 Z2515 113),Z6300,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3735,Z7436,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3817,Z7553,(R u1 Z18 1)⟩,⟨Z724,(R Z4904 u78 78),Z724,Z724⟩,⟨Z1768,(R (R Z5418 u23 23) u87 87),Z1768,Z1768⟩,⟨Z2575,Z6438,Z2575,Z2575⟩⟩,⟨⟨Z173,(R Z4157 u78 78),Z173,Z173⟩,⟨Z995,Z5011,Z995,Z995⟩,⟨Z1976,(R (R Z5576 u23 23) u87 87),Z1976,Z1976⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z6879 u122 122),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z341,Z4484,Z341,Z341⟩,⟨Z1218,(R Z5130 u78 78),Z1218,Z1218⟩,⟨(R Z2096 u120 120),Z5701,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z3326,Z7112,Z3326,Z3326⟩⟩,⟨⟨Z483,(R (R (R Z4754 u23 23) u78 78) u87 87),Z483,Z483⟩,⟨(R Z1489 u30 30),(R Z5248 u96 96),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2332 45),Z5970,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3578,(R (R Z7330 u16 16) u122 122),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,Z7661,(R u1 Z37 1)⟩,⟨Z808,Z4926,Z808,Z808⟩,⟨(R u107 Z1815 107),Z5502,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2712 113),Z6713,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4208,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u92 Z1032 92),Z5040,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z2017,(R Z5608 u96 96),Z2017,Z2017⟩,⟨(R Z2972 u60 60),(R Z6919 u16 16),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z366,Z4548,Z366,Z366⟩,⟨Z1279,(R (R Z5152 u78 78) u96 96),Z1279,Z1279⟩,⟨(R (R Z2202 u108 108) u122 122),Z5738,(R (R Z2202 u108 108) u122 122),(R (R Z2202 u108 108) u122 122)⟩,⟨Z3395,Z7194,Z3395,Z3395⟩⟩,⟨⟨(R u43 Z519 43),(R Z4774 u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u94 Z1552 94),(R Z5276 u96 96),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6094 u122 122),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3633,(R Z7373 u16 16),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3979 u78 78),Z7714,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4959,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1864,(R (R Z5530 u23 23) u87 87),Z1864,Z1864⟩,⟨Z2754,(R Z6768 u16 16),Z2754,Z2754⟩⟩,⟨⟨Z261,Z4366,Z261,Z261⟩,⟨Z1099,(R Z5067 u78 78),Z1099,Z1099⟩,⟨Z2047,Z5636,Z2047,Z2047⟩,⟨(R u109 Z3150 109),Z6959,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z390,(R Z4586 u96 96),Z390,Z390⟩,⟨(R u94 (R u92 Z1334 92) 94),(R Z5176 u78 78),(R u94 (R u92 Z1334 92) 94),(R u94 (R u92 Z1334 92) 94)⟩,⟨(R u107 Z2234 107),(R Z5768 u96 96),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3456,Z7244,Z3456,Z3456⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4820 u23 23) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1584,(R (R Z5329 u23 23) u87 87),Z1584,Z1584⟩,⟨(R Z2483 u108 108),(R Z6242 u16 16),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3683,Z7411,Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z139,(R Z4083 u96 96),(R Z7843 u116 116),Z139⟩,⟨Z933,Z4983,Z933,Z933⟩,⟨Z1939,(R (R (R Z5550 u23 23) u87 87) u96 96),Z1939,Z1939⟩,⟨(R Z2834 u120 120),Z6812,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4403 u23 23) u87 87),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1133,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1133,Z1133⟩,⟨Z2064,(R Z5665 u96 96),Z2064,Z2064⟩,⟨(R Z3235 u64 64),Z7023,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4704,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1394 92),Z5221,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 Z2311 45),Z5810,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3505,(R Z7301 u16 16),Z3505,Z3505⟩⟩,⟨⟨(R u45 Z628 45),Z4858,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5363 u96 96),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2521 113),Z6308,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3758,Z7462,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3828,(R Z7573 u116 116),(R u65 Z22 65)⟩,⟨(R Z749 u16 16),(R Z4909 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1774,(R (R Z5425 u23 23) u87 87),Z1774,Z1774⟩,⟨(R u49 Z2591 49),Z6466,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z180,(R Z4168 u78 78),Z180,Z180⟩,⟨Z1002,(R Z5015 u96 96),Z1002,Z1002⟩,⟨Z1983,Z5587,Z1983,Z1983⟩,⟨Z2893,Z6897,Z2893,Z2893⟩⟩,⟨⟨(R Z349 u87 87),Z4508,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1239,(R Z5136 u78 78),Z1239,Z1239⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5710 u96 96),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3351,(R Z7174 u16 16),Z3351,Z3351⟩⟩,⟨⟨Z495,(R (R Z4758 u78 78) u96 96),Z495,Z495⟩,⟨(R u94 Z1493 94),Z5253,(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u45 Z2336 45),(R Z6010 u116 116),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3596,(R Z7337 u16 16),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,Z7674,(R u1 Z41 1)⟩,⟨(R (R Z824 u78 78) u96 96),Z4935,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u107 Z1828 107),(R (R Z5513 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2719 113),Z6725,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4224,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1064 u23 23),Z5049,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2022,(R Z5612 u96 96),Z2022,Z2022⟩,⟨Z3105,(R Z6926 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R Z378 u16 16),(R Z4554 u96 96),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1293,(R Z5158 u78 78),Z1293,Z1293⟩,⟨(R u43 Z2210 43),Z5746,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3415,Z7211,Z3415,Z3415⟩⟩,⟨⟨(R u107 Z542 107),Z4782,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R u94 Z1567 94) u96 96),Z5291,(R (R u94 Z1567 94) u96 96),(R (R u94 Z1567 94) u96 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6170 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3641,(R (R Z7383 u16 16) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3996 u23 23) u87 87),Z7799,(R u1 Z89 1)⟩,⟨Z905,(R (R Z4966 u23 23) u87 87),Z905,Z905⟩,⟨(R Z1885 u108 108),(R (R Z5534 u23 23) u87 87),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2780,(R Z6776 u16 16),Z2780,Z2780⟩⟩,⟨⟨Z268,(R (R Z4375 u23 23) u87 87),Z268,Z268⟩,⟨Z1107,(R (R (R Z5074 u23 23) u78 78) u87 87),Z1107,Z1107⟩,⟨Z2051,Z5645,Z2051,Z2051⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6966 u116 116),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z394,Z4617,Z394,Z394⟩,⟨(R u94 (R u92 Z1344 92) 94),(R Z5182 u78 78),(R u94 (R u92 Z1344 92) 94),(R u94 (R u92 Z1344 92) 94)⟩,⟨(R u43 Z2244 43),(R Z5774 u96 96),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3463,(R Z7278 u116 116),Z3463,Z3463⟩⟩,⟨⟨(R u92 Z594 92),Z4826,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R Z1598 u23 23),(R (R Z5333 u23 23) u87 87),(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u113 Z2507 113),(R Z6264 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3708,Z7419,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z150,Z4104,Z150,Z150⟩,⟨(R Z959 u23 23),(R Z4992 u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1955,(R (R Z5558 u23 23) u87 87),Z1955,Z1955⟩,⟨(R (R Z2838 u87 87) u120 120),Z6825,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4418 u23 23) u87 87),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1137,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1137,Z1137⟩,⟨(R u56 Z2068 56),(R Z5671 u96 96),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R Z3263 u123 123),(R (R Z7029 u116 116) u122 122),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4733 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u124 (R u92 Z1443 92) 124),(R (R (R Z5225 u23 23) u87 87) u96 96),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u109 Z2315 109),Z5830,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3521,(R Z7307 u16 16),Z3521,Z3521⟩⟩,⟨⟨(R u109 Z657 109),(R Z4863 u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5374 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2525 49),Z6336,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3762,(R Z7474 u116 116),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3842,Z7614,(R u65 Z27 65)⟩,⟨Z755,(R Z4913 u78 78),Z755,Z755⟩,⟨Z1780,Z5438,Z1780,Z1780⟩,⟨(R u56 Z2635 56),Z6502,(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨Z187,(R Z4183 u78 78),Z187,Z187⟩,⟨(R u92 Z1017 92),Z5023,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1989,Z5593,Z1989,Z1989⟩,⟨Z2952,Z6904,Z2952,Z2952⟩⟩,⟨⟨Z353,(R Z4515 u96 96),Z353,Z353⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),(R Z5142 u78 78),(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5716 u96 96),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3373,(R Z7180 u16 16),Z3373,Z3373⟩⟩,⟨⟨(R Z506 u78 78),(R Z4763 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u94 Z1498 94),Z5266,(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u109 Z2356 109),(R Z6038 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3614,(R (R Z7341 u16 16) u122 122),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R Z7679 u116 116),(R u1 Z45 1)⟩,⟨(R Z828 u96 96),Z4946,(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1849,(R (R Z5520 u23 23) u87 87),Z1849,Z1849⟩,⟨Z2734,Z6742,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z232 65),Z4236,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1089 u87 87),(R (R (R Z5059 u23 23) u78 78) u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2032,Z5619,Z2032,Z2032⟩,⟨(R u45 Z3121 45),Z6933,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z382,(R Z4560 u96 96),Z382,Z382⟩,⟨Z1304,(R Z5164 u78 78),Z1304,Z1304⟩,⟨(R u43 Z2217 43),(R Z5755 u96 96),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3433,Z7227,Z3433,Z3433⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4799 u23 23) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R u94 (R Z1571 u78 78) 94) u96 96),Z5301,(R (R u94 (R Z1571 u78 78) 94) u96 96),(R (R u94 (R Z1571 u78 78) 94) u96 96)⟩,⟨(R Z2456 u64 64),Z6182,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3660,(R (R Z7388 u16 16) u116 116),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4032,(R (R Z7810 u116 116) u122 122),(R u65 Z116 65)⟩,⟨Z920,(R (R Z4970 u23 23) u87 87),Z920,Z920⟩,⟨Z1890,(R (R Z5540 u23 23) u87 87),Z1890,Z1890⟩,⟨Z2785,Z6782,Z2785,Z2785⟩⟩,⟨⟨Z272,(R (R (R Z4384 u23 23) u87 87) u96 96),Z272,Z272⟩,⟨(R Z1117 u30 30),(R Z5081 u78 78),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨(R u56 Z2055 56),Z5654,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u128 (R u94 Z3188 94) 128),Z6975,(R u128 (R u94 Z3188 94) 128),(R u128 (R u94 Z3188 94) 128)⟩⟩,⟨⟨Z398,Z4644,Z398,Z398⟩,⟨Z1360,(R (R Z5194 u23 23) u87 87),Z1360,Z1360⟩,⟨(R u43 Z2251 43),(R Z5782 u96 96),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3488,(R Z7283 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u92 Z603 92),Z4837,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1617,(R (R Z5339 u23 23) u87 87),Z1617,Z1617⟩,⟨(R u113 Z2511 113),(R Z6280 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3715,Z7428,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z160,(R (R (R Z4133 u23 23) u78 78) u87 87),Z160,Z160⟩,⟨(R Z984 u87 87),Z5000,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1964,(R (R Z5564 u23 23) u87 87),Z1964,Z1964⟩,⟨(R u56 Z2846 56),Z6857,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z315,Z4452,Z315,Z315⟩,⟨(R u94 Z1141 94),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2079,Z5685,Z2079,Z2079⟩,⟨(R u128 (R (R Z3314 u96 96) u120 120) 128),(R Z7054 u16 16),(R u128 (R (R Z3314 u96 96) u120 120) 128),(R u128 (R (R Z3314 u96 96) u120 120) 128)⟩⟩,⟨⟨Z460,Z4740,Z460,Z460⟩,⟨(R u92 Z1453 92),(R (R Z5230 u23 23) u87 87),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u109 Z2323 109),Z5845,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3553,(R (R Z7315 u16 16) u116 116),Z3553,Z3553⟩⟩,⟨⟨(R u109 Z664 109),Z4870,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5381 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2529 49),Z6386,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3767,Z7489,Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3799,(R Z7517 u116 116),(R u1 Z8 1)⟩,⟨(R (R Z695 u16 16) u30 30),Z4887,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1754,Z5403,Z1754,Z1754⟩,⟨(R u113 Z2555 113),(R Z6430 u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z166,(R Z4144 u78 78),Z166,Z166⟩,⟨Z990,Z5006,Z990,Z990⟩,⟨Z1972,(R (R Z5571 u23 23) u87 87),Z1972,Z1972⟩,⟨(R u56 Z2856 56),Z6871,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z331,(R Z4474 u96 96),Z331,Z331⟩,⟨Z1215,(R Z5126 u78 78),Z1215,Z1215⟩,⟨Z2088,Z5696,Z2088,Z2088⟩,⟨Z3322,(R Z7065 u16 16),Z3322,Z3322⟩⟩,⟨⟨Z475,Z4750,Z475,Z475⟩,⟨Z1466,Z5242,Z1466,Z1466⟩,⟨Z2329,Z5868,Z2329,Z2329⟩,⟨Z3572,(R Z7326 u16 16),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,Z7635,(R u65 Z34 65)⟩,⟨Z774,(R Z4920 u78 78),Z774,Z774⟩,⟨(R u43 Z1793 43),Z5475,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2688 49),(R Z6674 u116 116),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z192,(R (R Z4200 u23 23) u87 87),Z192,Z192⟩,⟨(R u92 Z1026 92),Z5031,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1994,Z5603,Z1994,Z1994⟩,⟨(R Z2968 u60 60),Z6913,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z360,Z4533,Z360,Z360⟩,⟨Z1258,(R (R Z5149 u78 78) u96 96),Z1258,Z1258⟩,⟨Z2177,Z5730,Z2177,Z2177⟩,⟨Z3392,(R (R Z7186 u16 16) u122 122),Z3392,Z3392⟩⟩,⟨⟨(R Z511 u78 78),Z4771,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1507,(R Z5271 u96 96),Z1507,Z1507⟩,⟨(R u109 Z2363 109),Z6074,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3619,(R (R Z7351 u16 16) u122 122),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3918 u23 23) u87 87),(R Z7707 u116 116),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4954,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1860,(R (R Z5525 u23 23) u87 87),Z1860,Z1860⟩,⟨(R u56 Z2748 56),(R Z6765 u16 16),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z247,Z4296,Z247,Z247⟩,⟨Z1095,(R Z5064 u78 78),Z1095,Z1095⟩,⟨Z2043,Z5627,Z2043,Z2043⟩,⟨(R u109 Z3143 109),Z6946,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z387,(R Z4572 u96 96),Z387,Z387⟩,⟨Z1317,(R Z5171 u78 78),Z1317,Z1317⟩,⟨(R u43 Z2224 43),(R Z5763 u96 96),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3452,(R Z7236 u122 122),Z3452,Z3452⟩⟩,⟨⟨Z559,(R (R (R Z4816 u23 23) u87 87) u96 96),Z559,Z559⟩,⟨Z1578,(R (R Z5313 u23 23) u87 87),Z1578,Z1578⟩,⟨(R u128 Z2475 128),Z6218,(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3677,Z7400,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4068 u23 23) u87 87),(R Z7834 u116 116),(R u65 Z127 65)⟩,⟨Z930,(R (R Z4977 u23 23) u87 87),Z930,Z930⟩,⟨(R u109 Z1924 109),(R (R (R Z5545 u23 23) u87 87) u96 96),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u56 Z2795 56),Z6800,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z286,(R (R Z4399 u23 23) u87 87),Z286,Z286⟩,⟨(R u94 Z1129 94),(R Z5090 u78 78),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2060,Z5662,Z2060,Z2060⟩,⟨Z3211,(R Z6987 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z403,Z4691,Z403,Z403⟩,⟨(R u92 Z1388 92),Z5203,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2308 45),Z5800,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3496,(R Z7296 u16 16),Z3496,Z3496⟩⟩,⟨⟨(R u45 Z622 45),Z4847,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z5351,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u113 Z2516 113),Z6302,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3739,Z7438,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R Z7562 u122 122),(R u65 Z19 65)⟩,⟨(R Z746 u16 16),(R Z4905 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1770,(R (R Z5419 u23 23) u87 87),Z1770,Z1770⟩,⟨(R u49 Z2579 49),(R Z6442 u122 122),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z174,(R Z4159 u78 78),Z174,Z174⟩,⟨Z996,(R Z5012 u96 96),Z996,Z996⟩,⟨Z1979,(R (R Z5579 u23 23) u87 87),Z1979,Z1979⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z6885 u16 16),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z344,Z4492,Z344,Z344⟩,⟨(R u56 Z1219 56),(R Z5131 u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2099 u120 120),Z5707,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z3327,Z7159,Z3327,Z3327⟩⟩,⟨⟨Z484,(R Z4755 u78 78),Z484,Z484⟩,⟨(R Z1490 u30 30),Z5249,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2333 45),Z5978,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3579,(R Z7332 u16 16),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R Z7665 u122 122),(R u1 Z38 1)⟩,⟨Z810,(R Z4927 u96 96),Z810,Z810⟩,⟨(R u107 Z1818 107),(R (R Z5509 u23 23) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2713 113),(R Z6715 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4212,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1038 u116 116),Z5042,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z2018,(R Z5609 u96 96),Z2018,Z2018⟩,⟨(R u43 Z3011 43),(R Z6920 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z369,Z4549,Z369,Z369⟩,⟨Z1281,(R (R Z5155 u78 78) u96 96),Z1281,Z1281⟩,⟨(R Z2203 u108 108),Z5741,(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨Z3397,Z7195,Z3397,Z3397⟩⟩,⟨⟨(R u43 Z521 43),Z4775,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u94 Z1554 94),Z5284,(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6106 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3635,(R (R Z7375 u16 16) u122 122),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3980 u78 78),(R Z7721 u122 122),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4960,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1870,(R (R Z5531 u23 23) u87 87),Z1870,Z1870⟩,⟨Z2759,(R Z6773 u16 16),Z2759,Z2759⟩⟩,⟨⟨Z262,(R (R Z4372 u23 23) u87 87),Z262,Z262⟩,⟨Z1101,(R Z5068 u78 78),Z1101,Z1101⟩,⟨Z2048,Z5638,Z2048,Z2048⟩,⟨(R u109 Z3151 109),Z6960,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z391,(R Z4588 u96 96),Z391,Z391⟩,⟨(R u92 Z1335 92),(R Z5177 u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u107 Z2239 107),(R Z5769 u96 96),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3458,(R Z7267 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4821 u23 23) u87 87),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1585,(R (R (R Z5330 u23 23) u87 87) u96 96),Z1585,Z1585⟩,⟨(R u49 Z2495 49),(R Z6246 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3684,Z7412,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z141,(R Z4084 u96 96),(R (R Z7844 u116 116) u122 122),Z141⟩,⟨Z934,Z4985,Z934,Z934⟩,⟨Z1943,(R (R Z5551 u23 23) u87 87),Z1943,Z1943⟩,⟨(R (R Z2835 u87 87) u120 120),Z6814,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4404 u23 23) u87 87),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1134,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1134,Z1134⟩,⟨(R u56 Z2065 56),(R Z5666 u96 96),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R Z3236 u64 64),Z7024,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4706,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1412 u123 123),(R (R Z5222 u23 23) u87 87),(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u45 Z2312 45),Z5816,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3506,(R (R Z7302 u16 16) u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u45 Z631 45),(R Z4859 u96 96),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5368,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨Z2522,Z6318,Z2522,Z2522⟩,⟨Z3759,(R Z7466 u122 122),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,Z7574,(R u65 Z23 65)⟩,⟨Z750,(R Z4910 u78 78),Z750,Z750⟩,⟨Z1775,(R (R Z5426 u23 23) u87 87),Z1775,Z1775⟩,⟨(R u113 Z2613 113),Z6478,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z184,(R Z4172 u78 78),Z184,Z184⟩,⟨Z1005,(R Z5016 u96 96),Z1005,Z1005⟩,⟨Z1986,(R Z5588 u96 96),Z1986,Z1986⟩,⟨(R u49 Z2902 49),Z6898,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z350 u87 87),Z4512,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R (R Z1248 u87 87) u96 96),(R Z5137 u78 78),(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5711 u96 96),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z3352,(R Z7175 u16 16),Z3352,Z3352⟩⟩,⟨⟨Z500,(R Z4759 u78 78),Z500,Z500⟩,⟨(R u94 Z1494 94),Z5257,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u45 Z2337 45),Z6014,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3606,(R (R Z7338 u16 16) u116 116),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,Z7675,(R u1 Z42 1)⟩,⟨(R Z825 u78 78),Z4936,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u107 Z1830 107),(R (R Z5515 u23 23) u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2720 113),Z6727,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4229,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1065 u23 23),Z5050,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2025,(R Z5615 u96 96),Z2025,Z2025⟩,⟨(R u45 Z3108 45),(R (R Z6927 u16 16) u116 116),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4556 u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1299,(R Z5159 u78 78),Z1299,Z1299⟩,⟨(R u43 Z2212 43),Z5752,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3417,Z7215,Z3417,Z3417⟩⟩,⟨⟨(R u107 Z545 107),Z4783,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R u94 (R Z1568 u78 78) 94) u96 96),Z5293,(R (R u94 (R Z1568 u78 78) 94) u96 96),(R (R u94 (R Z1568 u78 78) 94) u96 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6172 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3644,(R Z7384 u16 16),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4004,(R Z7803 u116 116),(R u1 Z91 1)⟩,⟨Z906,(R (R Z4967 u23 23) u87 87),Z906,Z906⟩,⟨(R (R Z1887 u108 108) u116 116),(R (R Z5535 u23 23) u87 87),(R (R Z1887 u108 108) u116 116),(R (R Z1887 u108 108) u116 116)⟩,⟨(R Z2781 u120 120),(R (R Z6777 u16 16) u122 122),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z269,(R (R Z4376 u23 23) u87 87),Z269,Z269⟩,⟨Z1108,(R Z5077 u78 78),Z1108,Z1108⟩,⟨(R u56 Z2052 56),Z5646,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R (R Z3181 u30 30) u64 64),Z6967,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z395,Z4619,Z395,Z395⟩,⟨(R u94 (R u92 Z1345 92) 94),(R Z5185 u78 78),(R u94 (R u92 Z1345 92) 94),(R u94 (R u92 Z1345 92) 94)⟩,⟨(R u43 Z2246 43),(R Z5777 u96 96),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3464,Z7279,Z3464,Z3464⟩⟩,⟨⟨(R u92 Z597 92),Z4827,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1610,(R (R Z5334 u23 23) u87 87),Z1610,Z1610⟩,⟨(R u113 Z2508 113),(R Z6266 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3710,(R Z7421 u122 122),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z152,Z4116,Z152,Z152⟩,⟨Z960,Z4994,Z960,Z960⟩,⟨Z1956,(R (R Z5559 u23 23) u87 87),Z1956,Z1956⟩,⟨(R u56 Z2841 56),Z6833,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4420 u23 23) u87 87),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u94 Z1138 94),(R (R (R Z5109 u23 23) u78 78) u87 87),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u56 Z2069 56),Z5678,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z7032 u122 122),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨(R u65 Z449 65),Z4734,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 Z1447 92),(R (R Z5226 u23 23) u87 87),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u109 Z2316 109),Z5831,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3524,(R Z7308 u16 16),Z3524,Z3524⟩⟩,⟨⟨(R u109 Z659 109),(R Z4866 u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5376 u96 96),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2526 49),(R Z6342 u122 122),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3763,Z7475,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3847,Z7619,(R u65 Z28 65)⟩,⟨Z761,(R Z4914 u78 78),Z761,Z761⟩,⟨Z1781,Z5442,Z1781,Z1781⟩,⟨(R u56 Z2640 56),Z6518,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z188,(R Z4184 u78 78),Z188,Z188⟩,⟨Z1018,Z5024,Z1018,Z1018⟩,⟨Z1990,Z5596,Z1990,Z1990⟩,⟨Z2953,Z6905,Z2953,Z2953⟩⟩,⟨⟨Z354,(R Z4516 u96 96),Z354,Z354⟩,⟨(R (R (R Z1252 u87 87) u96 96) u120 120),(R Z5143 u78 78),(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R (R Z1252 u87 87) u96 96) u120 120)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5720,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3375,(R Z7182 u16 16),Z3375,Z3375⟩⟩,⟨⟨(R Z507 u78 78),(R Z4766 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u94 Z1499 94),Z5267,(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u109 Z2357 109),Z6042,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3615,(R Z7345 u16 16),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R (R Z7680 u116 116) u122 122),(R u65 Z62 65)⟩,⟨(R (R Z829 u78 78) u96 96),Z4950,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1853,(R (R Z5521 u23 23) u87 87),Z1853,Z1853⟩,⟨(R u56 Z2736 56),(R Z6748 u16 16),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u65 Z233 65),Z4246,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1090 u87 87),(R Z5060 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2034,Z5620,Z2034,Z2034⟩,⟨(R u109 Z3134 109),Z6934,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z383,(R Z4561 u96 96),Z383,Z383⟩,⟨Z1305,(R Z5165 u78 78),Z1305,Z1305⟩,⟨(R u43 Z2218 43),(R Z5756 u96 96),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3434,Z7232,Z3434,Z3434⟩⟩,⟨⟨(R u107 Z554 107),Z4801,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1572,Z5302,Z1572,Z1572⟩,⟨(R Z2457 u16 16),Z6186,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3665,(R (R Z7389 u16 16) u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4044,(R Z7813 u122 122),(R u65 Z117 65)⟩,⟨Z921,(R (R Z4971 u23 23) u87 87),Z921,Z921⟩,⟨(R u45 Z1892 45),(R (R Z5541 u23 23) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2786 u120 120),Z6787,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z273,(R (R Z4388 u23 23) u87 87),Z273,Z273⟩,⟨(R u94 Z1123 94),(R Z5082 u78 78),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z2056,Z5655,Z2056,Z2056⟩,⟨(R u94 Z3193 94),Z6976,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z399,Z4648,Z399,Z399⟩,⟨Z1371,Z5196,Z1371,Z1371⟩,⟨(R u45 Z2299 45),(R Z5788 u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3489,(R Z7288 u122 122),Z3489,Z3489⟩⟩,⟨⟨(R u92 Z605 92),Z4838,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R (R Z1619 u87 87) u96 96),Z5344,(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u113 Z2512 113),(R (R Z6286 u16 16) u122 122),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3716,(R Z7429 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z161,(R (R (R Z4134 u23 23) u78 78) u87 87),Z161,Z161⟩,⟨(R Z985 u87 87),Z5001,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1965,(R (R Z5565 u23 23) u87 87),Z1965,Z1965⟩,⟨(R u56 Z2847 56),Z6859,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z318,Z4465,Z318,Z318⟩,⟨Z1144,(R (R Z5117 u78 78) u96 96),Z1144,Z1144⟩,⟨Z2080,Z5686,Z2080,Z2080⟩,⟨Z3317,(R Z7056 u16 16),Z3317,Z3317⟩⟩,⟨⟨Z466,(R Z4741 u96 96),Z466,Z466⟩,⟨(R u124 (R u92 Z1454 92) 124),(R (R Z5233 u23 23) u87 87),(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R u109 Z2324 109),Z5852,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3557,(R Z7316 u16 16),Z3557,Z3557⟩⟩,⟨⟨(R Z665 u78 78),Z4871,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5384,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2530 49),Z6402,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3769,Z7497,Z3769,Z3769⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3800,Z7518,(R u1 Z9 1)⟩,⟨(R Z696 u30 30),Z4897,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1755,Z5410,Z1755,Z1755⟩,⟨(R u113 Z2558 113),Z6434,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z167,(R (R Z4152 u78 78) u96 96),Z167,Z167⟩,⟨Z992,Z5007,Z992,Z992⟩,⟨Z1973,(R (R Z5572 u23 23) u87 87),Z1973,Z1973⟩,⟨(R u56 Z2859 56),(R Z6872 u122 122),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z333,(R Z4476 u96 96),Z333,Z333⟩,⟨(R u56 Z1216 56),(R Z5127 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2090,Z5697,Z2090,Z2090⟩,⟨Z3324,(R (R Z7066 u16 16) u122 122),Z3324,Z3324⟩⟩,⟨⟨Z477,(R Z4751 u78 78),Z477,Z477⟩,⟨(R Z1487 u30 30),Z5246,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 Z2330 45),Z5954,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3574,(R (R Z7327 u16 16) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z35,Z3868,Z7639,Z35⟩,⟨Z775,(R (R Z4923 u23 23) u87 87),Z775,Z775⟩,⟨(R u43 Z1801 43),Z5494,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2694 49),(R (R Z6682 u116 116) u122 122),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z193,Z4204,Z193,Z193⟩,⟨Z1027,Z5034,Z1027,Z1027⟩,⟨Z1995,Z5606,Z1995,Z1995⟩,⟨(R Z2970 u60 60),(R Z6917 u16 16),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z363,Z4535,Z363,Z363⟩,⟨Z1267,(R (R Z5150 u78 78) u96 96),Z1267,Z1267⟩,⟨Z2178,Z5731,Z2178,Z2178⟩,⟨Z3393,Z7189,Z3393,Z3393⟩⟩,⟨⟨Z512,Z4772,Z512,Z512⟩,⟨Z1518,(R Z5272 u96 96),Z1518,Z1518⟩,⟨(R Z2381 u78 78),(R Z6082 u116 116),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3620,(R Z7371 u16 16),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3976,Z7708,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4957,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1862,(R (R Z5526 u23 23) u87 87),Z1862,Z1862⟩,⟨(R u56 Z2749 56),(R Z6766 u16 16),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z249,Z4310,Z249,Z249⟩,⟨Z1096,(R Z5065 u78 78),Z1096,Z1096⟩,⟨Z2044,Z5630,Z2044,Z2044⟩,⟨(R u109 Z3145 109),Z6947,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z388,(R Z4582 u96 96),Z388,Z388⟩,⟨Z1327,(R Z5172 u78 78),Z1327,Z1327⟩,⟨(R u43 Z2225 43),(R Z5766 u96 96),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3454,Z7240,Z3454,Z3454⟩⟩,⟨⟨Z565,(R (R Z4817 u23 23) u87 87),Z565,Z565⟩,⟨Z1579,(R (R Z5327 u23 23) u87 87),Z1579,Z1579⟩,⟨(R u128 Z2477 128),(R Z6234 u16 16),(R u128 Z2477 128),(R u128 Z2477 128)⟩,⟨Z3680,Z7405,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4076,(R (R Z7835 u116 116) u122 122),(R u65 Z128 65)⟩,⟨Z931,(R (R Z4978 u23 23) u87 87),Z931,Z931⟩,⟨(R u109 Z1925 109),(R (R (R Z5546 u23 23) u87 87) u96 96),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2827,(R Z6801 u116 116),Z2827,Z2827⟩⟩,⟨⟨Z289,(R (R Z4400 u23 23) u87 87),Z289,Z289⟩,⟨(R u94 Z1130 94),(R Z5094 u78 78),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨(R u56 Z2061 56),(R Z5663 u96 96),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R Z3232 u64 64),Z6988,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z405,Z4692,Z405,Z405⟩,⟨(R u92 Z1389 92),(R (R Z5208 u23 23) u87 87),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 Z2309 45),Z5806,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3498,(R Z7299 u16 16),Z3498,Z3498⟩⟩,⟨⟨(R u45 Z625 45),Z4848,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5357,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2517 113),Z6304,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3741,(R Z7439 u116 116),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,Z7567,(R u65 Z20 65)⟩,⟨(R Z747 u16 16),(R Z4906 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1771,(R (R Z5420 u23 23) u87 87),Z1771,Z1771⟩,⟨(R u49 Z2587 49),Z6450,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z178,(R Z4160 u78 78),Z178,Z178⟩,⟨Z999,(R Z5013 u96 96),Z999,Z999⟩,⟨Z1981,(R (R Z5580 u23 23) u87 87),Z1981,Z1981⟩,⟨(R (R u56 Z2865 56) u64 64),Z6889,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R Z347 u87 87),Z4494,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u56 Z1220 56),(R Z5132 u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R Z2100 u120 120),(R Z5708 u96 96),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z3328,Z7160,Z3328,Z3328⟩⟩,⟨⟨Z485,(R Z4756 u78 78),Z485,Z485⟩,⟨(R Z1491 u30 30),Z5250,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2334 45),Z6006,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3589,(R Z7335 u16 16),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,Z7669,(R u1 Z39 1)⟩,⟨Z812,Z4931,Z812,Z812⟩,⟨(R u107 Z1819 107),(R (R Z5510 u23 23) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2714 113),Z6718,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4216 u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1042,Z5045,Z1042,Z1042⟩,⟨Z2020,(R Z5610 u96 96),Z2020,Z2020⟩,⟨(R u43 Z3016 43),(R Z6921 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z372,Z4551,Z372,Z372⟩,⟨Z1286,(R (R Z5156 u78 78) u96 96),Z1286,Z1286⟩,⟨(R (R Z2204 u108 108) u122 122),Z5742,(R (R Z2204 u108 108) u122 122),(R (R Z2204 u108 108) u122 122)⟩,⟨Z3399,Z7196,Z3399,Z3399⟩⟩,⟨⟨(R u43 Z522 43),Z4776,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u94 Z1563 94),Z5285,(R u94 Z1563 94),(R u94 Z1563 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6108 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3637,(R Z7379 u16 16),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3982,(R Z7723 u116 116),(R u65 Z71 65)⟩,⟨Z883,Z4961,Z883,Z883⟩,⟨Z1876,(R (R (R Z5532 u23 23) u87 87) u96 96),Z1876,Z1876⟩,⟨Z2770,(R (R Z6774 u16 16) u116 116),Z2770,Z2770⟩⟩,⟨⟨Z263,(R (R Z4373 u23 23) u87 87),Z263,Z263⟩,⟨Z1102,(R Z5071 u78 78),Z1102,Z1102⟩,⟨Z2049,Z5641,Z2049,Z2049⟩,⟨Z3153,Z6964,Z3153,Z3153⟩⟩,⟨⟨Z392,Z4600,Z392,Z392⟩,⟨(R u92 Z1336 92),(R Z5178 u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R (R (R u107 Z2241 107) u108 108) u123 123),(R Z5772 u96 96),(R (R (R u107 Z2241 107) u108 108) u123 123),(R (R (R u107 Z2241 107) u108 108) u123 123)⟩,⟨Z3460,(R Z7270 u122 122),Z3460,Z3460⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4824 u23 23) u87 87),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1588,(R (R Z5331 u23 23) u87 87),Z1588,Z1588⟩,⟨(R u49 Z2505 49),(R Z6250 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3688,Z7416,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z146,Z4088,Z146,Z146⟩,⟨(R Z957 u23 23),Z4990,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1950,(R (R Z5553 u23 23) u87 87),Z1950,Z1950⟩,⟨(R (R Z2836 u87 87) u120 120),Z6823,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z296,(R (R Z4414 u23 23) u87 87),Z296,Z296⟩,⟨(R u94 Z1135 94),(R (R (R (R Z5105 u23 23) u78 78) u87 87) u96 96),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u56 Z2066 56),(R Z5667 u96 96),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z3237,(R Z7025 u122 122),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z437 65),Z4708,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1441 92),(R (R Z5223 u23 23) u87 87),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u109 Z2313 109),Z5818,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3517,(R Z7303 u16 16),Z3517,Z3517⟩⟩,⟨⟨(R u45 Z633 45),(R Z4860 u96 96),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z5371,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2523 49),(R Z6330 u116 116),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3760,Z7468,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R Z7576 u122 122),(R u65 Z24 65)⟩,⟨Z751,(R (R Z4911 u78 78) u96 96),Z751,Z751⟩,⟨Z1778,(R (R Z5429 u23 23) u87 87),Z1778,Z1778⟩,⟨(R u113 Z2614 113),(R Z6486 u122 122),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z185,(R Z4181 u78 78),Z185,Z185⟩,⟨Z1008,(R Z5019 u96 96),Z1008,Z1008⟩,⟨Z1987,Z5590,Z1987,Z1987⟩,⟨(R u113 Z2937 113),(R Z6901 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4513 u96 96),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R Z5138 u78 78) u96 96),(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R (R Z1249 u87 87) u96 96) u120 120)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5712 u96 96),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3357,(R Z7176 u16 16),Z3357,Z3357⟩⟩,⟨⟨Z501,(R Z4760 u78 78),Z501,Z501⟩,⟨(R u94 Z1496 94),(R Z5258 u96 96),(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u45 Z2338 45),Z6016,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3609,(R Z7339 u16 16),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R Z7676 u122 122),(R u1 Z43 1)⟩,⟨(R (R Z826 u78 78) u96 96),(R (R Z4938 u23 23) u87 87),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1833,(R (R Z5516 u23 23) u87 87),Z1833,Z1833⟩,⟨(R u113 Z2725 113),(R Z6732 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4231,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1067,Z5056,Z1067,Z1067⟩,⟨Z2028,(R Z5616 u96 96),Z2028,Z2028⟩,⟨(R u45 Z3115 45),(R Z6928 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z380,(R Z4557 u96 96),Z380,Z380⟩,⟨Z1301,(R Z5160 u78 78),Z1301,Z1301⟩,⟨(R u43 Z2213 43),(R Z5753 u96 96),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3418,Z7221,Z3418,Z3418⟩⟩,⟨⟨(R u107 Z547 107),(R Z4789 u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R u94 (R Z1569 u78 78) 94) u96 96),Z5297,(R (R u94 (R Z1569 u78 78) 94) u96 96),(R (R u94 (R Z1569 u78 78) 94) u96 96)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6174,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3653,(R Z7385 u16 16),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4010 u96 96),Z7804,(R u1 Z100 1)⟩,⟨Z907,(R (R Z4968 u23 23) u87 87),Z907,Z907⟩,⟨(R (R Z1888 u108 108) u116 116),(R (R Z5536 u23 23) u87 87),(R (R Z1888 u108 108) u116 116),(R (R Z1888 u108 108) u116 116)⟩,⟨(R Z2782 u120 120),Z6779,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z270,(R (R Z4380 u23 23) u87 87),Z270,Z270⟩,⟨Z1111,(R (R Z5078 u78 78) u96 96),Z1111,Z1111⟩,⟨Z2053,Z5652,Z2053,Z2053⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z6969 u122 122),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z396,Z4620,Z396,Z396⟩,⟨(R u92 Z1347 92),(R Z5186 u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u43 Z2247 43),(R Z5778 u96 96),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3465,Z7280,Z3465,Z3465⟩⟩,⟨⟨(R u92 Z599 92),(R Z4828 u96 96),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1611,(R (R Z5335 u23 23) u87 87),Z1611,Z1611⟩,⟨(R u113 Z2509 113),(R (R Z6274 u16 16) u116 116),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3712,Z7423,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z158,Z4120,Z158,Z158⟩,⟨Z970,Z4996,Z970,Z970⟩,⟨Z1959,(R (R Z5560 u23 23) u87 87),Z1959,Z1959⟩,⟨(R u56 Z2843 56),(R Z6834 u116 116),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z300,(R Z4430 u96 96),Z300,Z300⟩,⟨(R u94 Z1139 94),(R (R (R Z5110 u23 23) u78 78) u87 87),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2076,Z5679,Z2076,Z2076⟩,⟨(R u128 (R u124 Z3296 124) 128),(R Z7037 u16 16),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨Z455,(R (R Z4737 u23 23) u87 87),Z455,Z455⟩,⟨(R u124 (R u92 Z1448 92) 124),(R (R Z5227 u23 23) u87 87),(R u124 (R u92 Z1448 92) 124),(R u124 (R u92 Z1448 92) 124)⟩,⟨(R u109 Z2317 109),Z5837,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3525,(R Z7309 u16 16),Z3525,Z3525⟩⟩,⟨⟨(R u109 Z660 109),(R Z4867 u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5377 u96 96),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2527 49),(R Z6344 u122 122),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3764,(R Z7477 u122 122),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3848,(R Z7621 u122 122),(R u65 Z30 65)⟩,⟨Z767,(R Z4915 u78 78),Z767,Z767⟩,⟨Z1782,Z5446,Z1782,Z1782⟩,⟨(R u56 Z2647 56),(R Z6622 u122 122),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z189,(R Z4186 u78 78),Z189,Z189⟩,⟨(R u92 Z1020 92),Z5027,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1991,Z5597,Z1991,Z1991⟩,⟨Z2963,Z6910,Z2963,Z2963⟩⟩,⟨⟨Z356,Z4524,Z356,Z356⟩,⟨(R (R Z1253 u96 96) u120 120),(R Z5146 u78 78),(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨Z2155,Z5723,Z2155,Z2155⟩,⟨Z3378,(R (R Z7183 u16 16) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R Z508 u78 78),(R Z4767 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u94 Z1500 94),(R Z5268 u96 96),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u109 Z2358 109),Z6046,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3616,(R Z7347 u16 16),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,Z7682,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4951,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1856,(R (R (R Z5522 u23 23) u87 87) u96 96),Z1856,Z1856⟩,⟨(R u56 Z2738 56),Z6758,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R u65 Z237 65),Z4248,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1091 u87 87),(R Z5061 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2035,Z5623,Z2035,Z2035⟩,⟨(R u109 Z3137 109),Z6939,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z384,(R Z4562 u96 96),Z384,Z384⟩,⟨Z1307,(R Z5166 u78 78),Z1307,Z1307⟩,⟨(R u43 Z2221 43),(R Z5759 u96 96),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3437,(R Z7233 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4813 u23 23) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1573,Z5305,Z1573,Z1573⟩,⟨(R (R Z2458 u16 16) u64 64),Z6188,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3671,(R Z7392 u16 16),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4048,Z7819,(R u65 Z118 65)⟩,⟨Z922,(R (R Z4972 u23 23) u87 87),Z922,Z922⟩,⟨(R u45 Z1904 45),(R (R (R Z5542 u23 23) u87 87) u96 96),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2787,(R Z6788 u116 116),Z2787,Z2787⟩⟩,⟨⟨Z276,(R (R Z4392 u23 23) u87 87),Z276,Z276⟩,⟨Z1125,(R Z5083 u78 78),Z1125,Z1125⟩,⟨(R u56 Z2057 56),Z5656,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u128 (R u94 Z3199 94) 128),(R Z6977 u116 116),(R u128 (R u94 Z3199 94) 128),(R u128 (R u94 Z3199 94) 128)⟩⟩,⟨⟨Z400,Z4670,Z400,Z400⟩,⟨(R Z1383 u28 28),Z5197,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2300 45),Z5790,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3491,(R Z7293 u16 16),Z3491,Z3491⟩⟩,⟨⟨(R u92 Z608 92),(R Z4839 u96 96),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R (R Z1620 u87 87) u96 96),Z5346,(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u113 Z2513 113),(R (R Z6288 u16 16) u122 122),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3722,Z7430,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z162,(R (R (R Z4135 u23 23) u78 78) u87 87),Z162,Z162⟩,⟨Z986,(R Z5002 u96 96),Z986,Z986⟩,⟨Z1967,(R (R Z5566 u23 23) u87 87),Z1967,Z1967⟩,⟨(R u56 Z2850 56),Z6863,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z321 u23 23),Z4467,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1201,(R Z5119 u78 78),Z1201,Z1201⟩,⟨Z2082,Z5691,Z2082,Z2082⟩,⟨Z3318,(R Z7061 u16 16),Z3318,Z3318⟩⟩,⟨⟨Z470,Z4743,Z470,Z470⟩,⟨(R u124 (R u92 Z1455 92) 124),(R (R Z5234 u23 23) u87 87),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u109 Z2326 109),Z5855,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3560,(R Z7320 u16 16),Z3560,Z3560⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4876,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1731,Z5389,Z1731,Z1731⟩,⟨(R u49 Z2531 49),Z6406,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3773,Z7506,Z3773,Z3773⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29692 ok29692)
