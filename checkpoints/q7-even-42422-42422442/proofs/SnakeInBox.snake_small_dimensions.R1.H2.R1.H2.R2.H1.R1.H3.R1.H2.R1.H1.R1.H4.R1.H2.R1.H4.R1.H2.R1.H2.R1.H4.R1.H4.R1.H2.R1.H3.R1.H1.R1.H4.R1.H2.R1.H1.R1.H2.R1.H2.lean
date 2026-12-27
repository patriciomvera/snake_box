import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s37005 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277119) (lf 127554758180906) (lf 57349)) (node (lf 97318121824421) (lf 954855489643642896) (lf 97318121824421) (lf 97318121824421)) (node (lf 125907571875973) (lf 837764097012875308) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906709733) (lf 950373883738456132) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187370117) (lf 3482023) (lf 6936768495413189017636) (lf 110511187370117)) (node (lf 97318390243469) (lf 102265856917562) (lf 97318390243469) (lf 97318390243469)) (node (lf 61028197556295) (lf 1080980471016194132) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057823917) (lf 8707709954294892953608) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 26939175854093) (lf 954870333990141982) (lf 1153025969620500522) (lf 26939175854093)) (node (lf 132504104607913) (lf 1080980469002928212) (lf 132504104607913) (lf 132504104607913)) (node (lf 134704738771141) (lf 1144046259633373296) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445818464107209818288) (lf 7010609501709550452748) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1302683) (lf 116561118781524) (lf 9003056046445689634876) (lf 1302683)) (node (lf 138001528610987) (lf 1008900885806055468) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728715) (lf 950362885400789012) (lf 1728715) (lf 1728715)) (node (lf 140204310388927) (lf 6493992585651732906004) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1597587) (lf 3457357) (lf 104465550524466) (lf 1597587)) (node (lf 1400875) (lf 1008906381753581584) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 1080958476085723180) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 76974940848136) (lf 15638257863) (lf 15638257863))) (node (node (lf 10403029131) (lf 3539325) (lf 9002857874867945439268) (lf 10403029131)) (node (lf 12819243179) (lf 954857689203769388) (lf 12819243179) (lf 12819243179)) (node (lf 1712209) (lf 1144019870951653434) (lf 1712209) (lf 1712209)) (node (lf 132507192058063) (lf 6272559594774731063308) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 114908697059469) (lf 107214598930476) (lf 1153025970023153712) (lf 114908697059469)) (node (lf 417813) (lf 7379472335485979164702) (lf 417813) (lf 417813)) (node (lf 581655) (lf 1144024264971616328) (lf 581655) (lf 581655)) (node (lf 958549) (lf 8707908114877520871436) (lf 958549) (lf 958549))) (node (node (lf 103364428988556) (lf 116559171977292) (lf 8707800059272789360708) (lf 103364428988556)) (node (lf 105565801365676) (lf 1144016571208810554) (lf 105565801365676) (lf 105565801365676)) (node (lf 794719) (lf 14161674320) (lf 794719) (lf 794719)) (node (lf 3187075) (lf 6936777493816350752788) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 130854635290686) (lf 11074117765)) (node (lf 26941055131685) (lf 900799095412162576) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107668906181) (lf 1144008871808827436) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108474212521) (lf 93467615510536) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9887797121270128132100) (lf 900827137522073616) (lf 1153014974235623462) (lf 9887797121270128132100)) (node (lf 16040583335) (lf 900822190256619578) (lf 16040583335) (lf 16040583335)) (node (lf 62127843418129) (lf 8855446063959214129210) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856913489) (lf 114358605185036) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013707411) (lf 107213927448620) (lf 1153052358302613552) (lf 12013707411)) (node (lf 7852236821) (lf 8855274911780210950174) (lf 7852236821) (lf 7852236821)) (node (lf 2023575) (lf 8855446074954330406990) (lf 2023575) (lf 2023575)) (node (lf 958569) (lf 7674584203072756809742) (lf 958569) (lf 958569))) (node (node (lf 999903581552427150) (lf 1144030866671910996) (lf 8781713156148537688168) (lf 999903581552427150)) (node (lf 140200551866551) (lf 116559507521612) (lf 140200551866551) (lf 140200551866551)) (node (lf 141302345441489) (lf 1062965521542905892) (lf 141302345441489) (lf 141302345441489)) (node (lf 3457297) (lf 9003056024455457079316) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13356032135) (lf 3211625) (lf 130857722298476) (lf 13356032135)) (node (lf 33538124849165) (lf 1008885489690476560) (lf 33538124849165) (lf 33538124849165)) (node (lf 15772246155) (lf 109963377213512) (lf 15772246155) (lf 15772246155)) (node (lf 16040943819) (lf 8560027915313891016712) (lf 16040943819) (lf 16040943819))) (node (node (lf 87420906365063) (lf 113262785134670) (lf 6936768498711723900970) (lf 87420906365063)) (node (lf 12953460909) (lf 927851484602286152) (lf 12953460909) (lf 12953460909)) (node (lf 1008921229322158224) (lf 131954281152588) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 132507192074449) (lf 6494019602851450667020) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12282159251) (lf 900827140340645946) (lf 1153055656971763762) (lf 12282159251)) (node (lf 34638710399027) (lf 954849988058906654) (lf 34638710399027) (lf 34638710399027)) (node (lf 1007709) (lf 14161117196) (lf 1007709) (lf 1007709)) (node (lf 14020088513050138345532) (lf 1153051256509267982) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1026913085091496068) (lf 1008889889079164944) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1153027620231151792) (lf 837769597792239660) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892515) (lf 950367285460631602) (lf 1892515) (lf 1892515)) (node (lf 3309863) (lf 134151425392676) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 17181261866) (lf 1138821)) (node (lf 128104984289447) (lf 819749699845455888) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412670170696942895236) (lf 927847087897952300) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 140751649931332) (lf 16443613413) (lf 16443613413))) (node (node (lf 110512261243017) (lf 3375481) (lf 9002803831672416895012) (lf 110512261243017)) (node (lf 130304007577741) (lf 113260973195342) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644900102929465358) (lf 123157517140064) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131957302050988) (lf 1153029265873731592) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 44533509398543) (lf 107212987924510) (lf 1153051258388316202) (lf 44533509398543)) (node (lf 1466419) (lf 123155503874144) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 1008916274136842312) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 111830139851395719213236274) (lf 8707709956493916209164) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10671579283) (lf 131954281570416) (lf 9003083068043453907004) (lf 10671579283)) (node (lf 9224227824150620029082) (lf 12886393000) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1663131) (lf 1099000914557960212) (lf 1663131) (lf 1663131)) (node (lf 9445881518900173848766) (lf 8707601874500905631764) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1409359877) (lf 3408207) (lf 17181327410) (lf 1409359877)) (node (lf 90068884532266470469812234) (lf 864793392700669968) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99135754527527676485877828) (lf 8265069181109560524844) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 1152998479547695112) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476787339) (lf 3441023) (lf 7674728330355460833316) (lf 11476787339)) (node (lf 11879637135) (lf 1144008873553674284) (lf 11879637135) (lf 11879637135)) (node (lf 44535523155985) (lf 8855337977568157040698) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175194319) (lf 7674512144379207122956) (lf 16175194319) (lf 16175194319))) (node (node (lf 97316510998665) (lf 900814494413422636) (lf 1153029268558086192) (lf 97316510998665)) (node (lf 7852236851) (lf 8264916051025648255006) (lf 7852236851) (lf 7852236851)) (node (lf 1827033) (lf 1008922871206674508) (lf 1827033) (lf 1827033)) (node (lf 16443654356) (lf 1153055654421626892) (lf 16443654356) (lf 16443654356))) (node (node (lf 990895282450497676) (lf 131954482479180) (lf 1153049061109858372) (lf 990895282450497676)) (node (lf 106115691405495) (lf 116561118822484) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843423) (lf 15839420524) (lf 1843423) (lf 1843423)) (node (lf 3211529) (lf 7010609506107596963860) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221798021) (lf 3408225) (lf 129755526299716) (lf 13221798021)) (node (lf 33538124898341) (lf 900799098633388048) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443769540) (lf 1008908583326974010) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8855486620552901755048) (lf 104462731952136) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11610988683) (lf 1080971122617221136) (lf 6936777503711955402790) (lf 11610988683)) (node (lf 1071961176731369638) (lf 1080966175351767098) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 62128917192721) (lf 9372026955618059157562) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695729) (lf 134149814779916) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268876947) (lf 13087801526) (lf 8560136024794692288562) (lf 10268876947)) (node (lf 135802505322675) (lf 954868684722700318) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973385289) (lf 1080980467123880020) (lf 5973385289) (lf 5973385289)) (node (lf 8389615675) (lf 6936768483318561112078) (lf 8389615675) (lf 8389615675))) (node (node (lf 352291) (lf 131954482577520) (lf 1153052362329145452) (lf 352291)) (node (lf 12819292319) (lf 139649252048972) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214564942032) (lf 140751649669156) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440927) (lf 1153055654958497812) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9740205138888510980100) (lf 3178861) (lf 17181818990) (lf 9740205138888510980100)) (node (lf 90673421238059478307602444) (lf 837756402310529054) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 42336231399437) (lf 1080973873946427464) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 6494019600652427411464) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 113810124972175) (lf 123155503644739) (lf 9002803834970951778346) (lf 113810124972175)) (node (lf 11879653521) (lf 109961364340808) (lf 11879653521) (lf 11879653521)) (node (lf 1080987069898621072) (lf 1008919579114340430) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 141303419347177) (lf 1153014972490792972) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 6715326495144419672198) (lf 954870335869190202) (lf 9002866895261339729980) (lf 6715326495144419672198)) (node (lf 34638576115755) (lf 927828392979054622) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007691) (lf 950362884863918092) (lf 1007691) (lf 1007691)) (node (lf 14093884496544902398014) (lf 93468420816916) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1324114368157466630) (lf 6346391609265000529936) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1614019) (lf 927841590339813420) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 1099000916571226162) (lf 1990851) (lf 1990851)) (node (lf 3244331) (lf 103365233573926) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138823) (lf 3375433) (lf 107763951239216) (lf 1138823)) (node (lf 128104447385737) (lf 8264916043329066860560) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893181639) (lf 105564660006956) (lf 13893181639) (lf 13893181639)) (node (lf 16443547813) (lf 1099005866588143720) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379454317793297612932) (lf 3187075) (lf 8781451909986754379812) (lf 7379454317793297612932)) (node (lf 130304812884109) (lf 11275534460) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912858300559) (lf 139650191573116) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826572574799) (lf 1153055654153191432) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 44533509398537) (lf 12886278307) (lf 1153019372953288752) (lf 44533509398537)) (node (lf 133603213598867) (lf 139648178307196) (lf 133603213598867) (lf 133603213598867)) (node (lf 729171) (lf 927851482723237960) (lf 729171) (lf 729171)) (node (lf 16846348531) (lf 8560145011103226118156) (lf 16846348531) (lf 16846348531))) (node (node (lf 12550627467) (lf 139650862964862) (lf 8560226103384309628990) (lf 12550627467)) (node (lf 4094124077) (lf 131953610522736) (lf 4094124077) (lf 4094124077)) (node (lf 6510321741) (lf 14161362986) (lf 6510321741) (lf 6510321741)) (node (lf 141304358772929) (lf 8707628896098669903892) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 4630618117) (lf 3375445) (lf 127555966140476) (lf 4630618117)) (node (lf 15772000427) (lf 900825488254631952) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614661) (lf 8855392013067104190508) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258185) (lf 6567680476157833232392) (lf 7047258185) (lf 7047258185))) (node (node (lf 7453250302387237781643) (lf 89620399390736) (lf 9002947946860493013028) (lf 7453250302387237781643)) (node (lf 16040468623) (lf 12215058508) (lf 16040468623) (lf 16040468623)) (node (lf 62128917192783) (lf 1008908577555447866) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718439) (lf 90169349013516) (lf 17114718439) (lf 17114718439))) (node (node (lf 792713258540826760) (lf 927848737165393964) (lf 9002947953457562779696) (lf 792713258540826760)) (node (lf 499749) (lf 105565331374110) (lf 499749) (lf 499749)) (node (lf 1728711) (lf 1080987063388209228) (lf 1728711) (lf 1728711)) (node (lf 1040503) (lf 96766553096206) (lf 1040503) (lf 1040503))) (node (node (lf 10551960965571011592206) (lf 954876383787122766) (lf 8707908152260916215888) (lf 10551960965571011592206)) (node (lf 12953575607) (lf 139650863005822) (lf 12953575607) (lf 12953575607)) (node (lf 1843297) (lf 1004396186398179364) (lf 1843297) (lf 1843297)) (node (lf 3178765) (lf 9002857866071852417044) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617434119) (lf 3514795) (lf 129756331606096) (lf 2617434119)) (node (lf 59927477723179) (lf 1008885487811264528) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560262142083443769480) (lf 109964049170504) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449976939) (lf 129751499767816) (lf 7449976939) (lf 7449976939))) (node (node (lf 11610988677) (lf 94568939978796) (lf 8781496947082539794470) (lf 11610988677)) (node (lf 1071961176328683662) (lf 12886147148) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 132506252353743) (lf 954873085050912840) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510795824) (lf 6567779557548658819084) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14295408773) (lf 123158390030432) (lf 1153024870645727282) (lf 14295408773)) (node (lf 135802505322663) (lf 1144019869072605214) (lf 135802505322663) (lf 135802505322663)) (node (lf 729161) (lf 9372026976508780085344) (lf 729161) (lf 729161)) (node (lf 17114816699) (lf 7674692289463813898254) (lf 17114816699) (lf 17114816699))) (node (node (lf 1466531) (lf 774702708455473168) (lf 1466531) (lf 1466531)) (node (lf 9371810785588751548574) (lf 116559507849300) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1892581) (lf 140752455024682) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 97867541135396) (lf 3178789) (lf 3178789)))) (node (node (node (lf 92918464454791) (lf 3342701) (lf 6567806592340562624548) (lf 92918464454791)) (node (lf 130304007577771) (lf 927828394858102814) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551661581) (lf 116560447045708) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930605) (lf 7231916385199915925512) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13892706443) (lf 139651064201342) (lf 1153019372550635562) (lf 13892706443)) (node (lf 16174686353) (lf 123155503644748) (lf 16174686353) (lf 16174686353)) (node (lf 1728707) (lf 1008922877649223764) (lf 1728707) (lf 1728707)) (node (lf 141303419347121) (lf 7674638245168773726220) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 972861642219094152) (lf 107214866972730) (lf 8707746011679214305340) (lf 972861642219094152)) (node (lf 94905178124558541550600218) (lf 8855446048566051340318) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810643) (lf 1098994316951322636) (lf 1810643) (lf 1810643)) (node (lf 141304358985975) (lf 107762072190996) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 15503532199) (lf 8264852992934283558928) (lf 15503532199) (lf 15503532199)) (node (lf 46734412161093) (lf 100067101868076) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 1062965523153518652) (lf 1876069) (lf 1876069)) (node (lf 3391789) (lf 134151559610406) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204363) (lf 3490121) (lf 130853695766576) (lf 1204363)) (node (lf 8560081976655523119240) (lf 837769595913191440) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13893165191) (lf 9371846803936382615596) (lf 13893165191) (lf 13893165191)) (node (lf 7047274535) (lf 140753327874156) (lf 7047274535) (lf 7047274535))) (node (node (lf 1006739467) (lf 3416479) (lf 7674692301558441803812) (lf 1006739467)) (node (lf 8707709976289488486540) (lf 105564660236332) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8191291231262545068174) (lf 954868686601748538) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735787) (lf 7674485122781442850828) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10035389090457605750792) (lf 13087604812) (lf 8707709976285125509168) (lf 10035389090457605750792)) (node (lf 1089973376418857106) (lf 1080956280149770270) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 680007) (lf 9371900862525073948744) (lf 680007) (lf 680007)) (node (lf 2007157) (lf 8707745985290935238668) (lf 2007157) (lf 2007157))) (node (node (lf 12684796045) (lf 1080973874818842696) (lf 9003074061943710777406) (lf 12684796045)) (node (lf 106115557187757) (lf 102265856294970) (lf 106115557187757) (lf 106115557187757)) (node (lf 8389369933) (lf 14161510460) (lf 8389369933) (lf 8389369933)) (node (lf 141304291655872) (lf 6936768486617095995412) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 10000343173) (lf 3490133) (lf 17181409340) (lf 10000343173)) (node (lf 15772115115) (lf 1008911879311720464) (lf 15772115115) (lf 15772115115)) (node (lf 128106595147913) (lf 1008900882853265452) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404841) (lf 6272559592575707807752) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9887652990688889487364) (lf 107214598701072) (lf 9003074047650059616292) (lf 9887652990688889487364)) (node (lf 12819193999) (lf 131953610391664) (lf 12819193999) (lf 12819193999)) (node (lf 62127843418185) (lf 8265096210403906191418) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 97865930522636) (lf 1974385) (lf 1974385))) (node (node (lf 936845489248256136) (lf 1008913530458210348) (lf 1153049059767681072) (lf 936845489248256136)) (node (lf 958501) (lf 1080963976731164702) (lf 958501) (lf 958501)) (node (lf 2023647) (lf 139646433460300) (lf 2023647) (lf 2023647)) (node (lf 17114783927) (lf 114358739402766) (lf 17114783927) (lf 17114783927))) (node (node (lf 86441664369572064459407374) (lf 1144027568137027662) (lf 9003074071839315427408) (lf 86441664369572064459407374)) (node (lf 17114341567) (lf 1008916278968844360) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457348688) (lf 1004400584444756004) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326221) (lf 9002893894868871446548) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355786375) (lf 3228003) (lf 129757942218856) (lf 13355786375)) (node (lf 59926672416805) (lf 8855364976076177129488) (lf 59926672416805) (lf 59926672416805)) (node (lf 7181279307) (lf 123158188703840) (lf 7181279307) (lf 7181279307)) (node (lf 16846266603) (lf 6272631650169745866760) (lf 16846266603) (lf 16846266603))) (node (node (lf 9961593089371192508422) (lf 107214867202106) (lf 1153035864956862502) (lf 9961593089371192508422)) (node (lf 167133284016172) (lf 131954281480304) (lf 167133284016172) (lf 167133284016172)) (node (lf 123709085524113) (lf 1144024269400817736) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419363565) (lf 9002749775282748817420) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671562903) (lf 13087719548) (lf 9003056040948131495986) (lf 10671562903)) (node (lf 1107986125593821334) (lf 8855337962174994251806) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101272265) (lf 14161084424) (lf 15101272265) (lf 15101272265)) (node (lf 68727329366077) (lf 9002893891570336563214) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 125905692598437) (lf 900803498022076432) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197728433) (lf 1144037461929738336) (lf 141300197728433) (lf 141300197728433)) (node (lf 1876131) (lf 1098994319367241776) (lf 1876131) (lf 1876131)) (node (lf 3326245) (lf 114360215797796) (lf 3326245) (lf 3326245)))) (node (node (node (lf 110512261111943) (lf 3375473) (lf 8707628904894762926116) (lf 110512261111943)) (node (lf 103915460059277) (lf 86871620157470) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827939109294114947084) (lf 139650191573068) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110016824881924623630630956) (lf 1153019370268934152) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13892837519) (lf 878304192522305566) (lf 8707709972986590625834) (lf 13892837519)) (node (lf 106114751766673) (lf 1080977170468044878) (lf 106114751766673) (lf 106114751766673)) (node (lf 64327135043605) (lf 1080987068757049440) (lf 64327135043605) (lf 64327135043605)) (node (lf 132506789224625) (lf 1153018271025725452) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 118757524668552) (lf 12886237260) (lf 8560226102284798001212) (lf 118757524668552)) (node (lf 138001394393267) (lf 100067102228524) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827027) (lf 1004417075643023374) (lf 1827027) (lf 1827027)) (node (lf 141304358953151) (lf 130851816718356) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 15503646887) (lf 105564391735312) (lf 15503646887) (lf 15503646887)) (node (lf 97926681115941660810297348) (lf 837764093791649836) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 1044951124778221630) (lf 7315693637) (lf 7315693637)) (node (lf 3244337) (lf 103365502009386) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 129753781469226) (lf 90117)) (node (lf 92919941079177) (lf 1008898685172187152) (lf 92919941079177) (lf 92919941079177)) (node (lf 1026937276696404162) (lf 9371783753541599313964) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443580645) (lf 1044951125180874820) (lf 16443580645) (lf 16443580645))) (node (node (lf 92919001391241) (lf 3506545) (lf 7674638258362913259556) (lf 92919001391241)) (node (lf 130304007577765) (lf 12886278296) (lf 130304007577765) (lf 130304007577765)) (node (lf 61028197523471) (lf 116560447373396) (lf 61028197523471) (lf 61028197523471)) (node (lf 131957302051044) (lf 8781496930589865377800) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 44531361898509) (lf 1008913529518686238) (lf 1153035865225297962) (lf 44531361898509)) (node (lf 132503030800529) (lf 116558434107476) (lf 132503030800529) (lf 132503030800529)) (node (lf 119311307415701) (lf 139650862661756) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445818464106941382832) (lf 7231970430594467725324) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1269907) (lf 116561320345684) (lf 1153049060572987452) (lf 1269907)) (node (lf 138001260109995) (lf 1080958479844114476) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056403) (lf 950367283447365652) (lf 2056403) (lf 2056403)) (node (lf 9445881521099734106334) (lf 6567779561946705330196) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 114361155321906) (lf 7158066364012550996100)) (node (lf 10994520700901422022666) (lf 1080963975791640592) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 48933166948361) (lf 94566322110508) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257831) (lf 6493884492663606050824) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476770955) (lf 3359103) (lf 1153024869706203172) (lf 11476770955)) (node (lf 11879669903) (lf 1008900884732313644) (lf 11879669903) (lf 11879669903)) (node (lf 44535523156041) (lf 900822185156345914) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194343) (lf 6493920523659648335884) (lf 16175194343) (lf 16175194343))) (node (node (lf 97316511015049) (lf 878304193461829676) (lf 7674728336952530599984) (lf 97316511015049)) (node (lf 958515) (lf 774706002426953758) (lf 958515) (lf 958515)) (node (lf 974871) (lf 954876376337989708) (lf 974871) (lf 974871)) (node (lf 8389566549) (lf 1153049057351761932) (lf 8389566549) (lf 8389566549))) (node (node (lf 120956615032972) (lf 116561319460940) (lf 9002947964452679057476) (lf 120956615032972)) (node (lf 1564735) (lf 109964049055816) (lf 1564735) (lf 1564735)) (node (lf 778319) (lf 13959422032) (lf 778319) (lf 778319)) (node (lf 3252619) (lf 8707664924895688933396) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221601413) (lf 3490139) (lf 134153170223166) (lf 13221601413)) (node (lf 33538393350187) (lf 7600959357463881646096) (lf 33538393350187) (lf 33538393350187)) (node (lf 119310502109321) (lf 105565600006202) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789159081) (lf 96766150443016) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9887797121270329483268) (lf 107212048007184) (lf 6936768496512700645414) (lf 9887797121270329483268)) (node (lf 16040386703) (lf 102264782553146) (lf 16040386703) (lf 16040386703)) (node (lf 62128917192777) (lf 1008908579434659898) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913457) (lf 127552744914956) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013723795) (lf 1144008874291871788) (lf 1153055656837546032) (lf 12013723795)) (node (lf 7852040213) (lf 900825489194156062) (lf 7852040213) (lf 7852040213)) (node (lf 9076798002143725928598) (lf 8855446078252865290324) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1693418338862825560) (lf 1153011674090078222) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 8191210140077751713934) (lf 1080987068958376032) (lf 9003074085033454960744) (lf 8191210140077751713934)) (node (lf 12819325087) (lf 123156577386572) (lf 12819325087) (lf 12819325087)) (node (lf 9445746397716005191888) (lf 1062972118612672548) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3522833) (lf 1153049057888632852) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7305658333200028598407) (lf 3228009) (lf 134156257230956) (lf 7305658333200028598407)) (node (lf 59927477723173) (lf 92369581178910) (lf 59927477723173) (lf 59927477723173)) (node (lf 1053955576127045770) (lf 927851486615552072) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943787) (lf 8707601867903835865096) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956871) (lf 116558433779747) (lf 7674638261661448142890) (lf 9731956871)) (node (lf 11879686289) (lf 954873082366558280) (lf 11879686289) (lf 11879686289)) (node (lf 1080978823360086160) (lf 12885917772) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 141303419363537) (lf 6567806579146423091212) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10671546503) (lf 102265520750650) (lf 7231979464182001549372) (lf 10671546503)) (node (lf 34638710399019) (lf 86869740716062) (lf 34638710399019) (lf 34638710399019)) (node (lf 761883) (lf 950349690724188172) (lf 761883) (lf 761883)) (node (lf 14020088509751603462204) (lf 1153055654555844622) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1026915284114751620) (lf 1080947483117223952) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 140750441922736) (lf 105565331488812) (lf 140750441922736) (lf 140750441922736)) (node (lf 1990891) (lf 1062965522482430002) (lf 1990891) (lf 1990891)) (node (lf 3326247) (lf 17181212708) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 97868346441776) (lf 1204357)) (node (lf 128104447402121) (lf 6862963493724590800912) (lf 128104447402121) (lf 128104447402121)) (node (lf 1026937276495052932) (lf 954868685662224428) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676933) (lf 1062965524495695952) (lf 15906676933) (lf 15906676933))) (node (node (lf 6198790635083801870468) (lf 3408249) (lf 1153018272636338212) (lf 6198790635083801870468)) (node (lf 103915460010125) (lf 116559508078676) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929432590) (lf 1144037462869262432) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307833233580) (lf 8707800026287440527368) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 26939175837705) (lf 1144021518340046878) (lf 1153055656434892842) (lf 26939175837705)) (node (lf 102816619585683) (lf 1144037460855996512) (lf 102816619585683) (lf 102816619585683)) (node (lf 8117540287063797563540) (lf 1080973869248512072) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577896691) (lf 8781496932788888633356) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671579275) (lf 131954483134576) (lf 1153052359107919932) (lf 10671579275)) (node (lf 9224227824150619963546) (lf 109963377967176) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056347) (lf 140751649538068) (lf 2056347) (lf 2056347)) (node (lf 9408965512754617893054) (lf 9002749779680795328532) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2483101701) (lf 3440975) (lf 104466221613116) (lf 2483101701)) (node (lf 10994736881380117200906) (lf 7822257235954015617040) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 99135164195684672269221896) (lf 927836089560449068) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9076870068535266164902) (lf 5460875831733246869512) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624270987) (lf 3473791) (lf 8560172045895129923620) (lf 13624270987)) (node (lf 16040468647) (lf 102266796441658) (lf 16040468647) (lf 16040468647)) (node (lf 53331750412361) (lf 900822188377571386) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718443) (lf 8707529812508821061644) (lf 17114718443) (lf 17114718443))) (node (node (lf 114908697043081) (lf 900827139401121836) (lf 8560226095687728234544) (lf 114908697043081)) (node (lf 3422855189) (lf 8855211861385427648542) (lf 3422855189) (lf 3422855189)) (node (lf 1777863) (lf 1080980466318344268) (lf 1777863) (lf 1777863)) (node (lf 134706416615636) (lf 90169483231246) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 120958896734348) (lf 13087244364) (lf 1153051260133146692) (lf 120958896734348)) (node (lf 12953575611) (lf 123158188589152) (lf 12953575611) (lf 12953575611)) (node (lf 1827023) (lf 15839518828) (lf 1827023) (lf 1827023)) (node (lf 3227913) (lf 7231970434992514236436) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1006706695) (lf 3440993) (lf 134153572876356) (lf 1006706695)) (node (lf 24741897609229) (lf 9371846788543219826704) (lf 24741897609229) (lf 24741897609229)) (node (lf 7969930299079227113608) (lf 1080966177365033018) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1049465172316979368) (lf 107761266884616) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9731940485) (lf 107212048400400) (lf 7010609516003201613862) (lf 9731940485)) (node (lf 1071953479747289230) (lf 102264782946362) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 123709085573321) (lf 1144016568390221882) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722499121) (lf 17181016076) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14295408787) (lf 109964250497096) (lf 8707709977384637136946) (lf 14295408787)) (node (lf 100617327796375) (lf 1008911880251244574) (lf 100617327796375) (lf 100617327796375)) (node (lf 729173) (lf 9372026969911710318676) (lf 729173) (lf 729173)) (node (lf 8523833403) (lf 7674638246268285353998) (lf 8523833403) (lf 8523833403))) (node (node (lf 1351843) (lf 1144046259834699888) (lf 1153055660864077932) (lf 1351843)) (node (lf 17114325175) (lf 113260972965966) (lf 17114325175) (lf 17114325175)) (node (lf 1153045214564909264) (lf 140752454975524) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3473695) (lf 91270471270436) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9740205138888510980100) (lf 3195245) (lf 17181868148) (lf 9740205138888510980100)) (node (lf 97318390292645) (lf 105563720712222) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162629) (lf 109963377606728) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 6936741458422261956616) (lf 1941613) (lf 1941613))) (node (node (lf 13892722831) (lf 123158389784672) (lf 1153018273038991402) (lf 13892722831)) (node (lf 16174686377) (lf 1144024266716463176) (lf 16174686377) (lf 16174686377)) (node (lf 696403) (lf 1080977173152399438) (lf 696403) (lf 696403)) (node (lf 132507057856721) (lf 6567833600744187363340) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 84122774184073) (lf 1008913531397734458) (lf 1153025970828460092) (lf 84122774184073)) (node (lf 34638576115739) (lf 8855392005370522796062) (lf 34638576115739) (lf 34638576115739)) (node (lf 614427) (lf 950367282910494732) (lf 614427) (lf 614427)) (node (lf 14093884496544365527102) (lf 96766955749396) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1324114368157466630) (lf 819742003263946768) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1630403) (lf 954863188104085548) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 140751649783858) (lf 1990819) (lf 1990819)) (node (lf 3260715) (lf 104464745218086) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1204359) (lf 3408201) (lf 114361021104176) (lf 1204359)) (node (lf 128104984289417) (lf 8855211853688846254096) (lf 128104984289417) (lf 128104984289417)) (node (lf 15503794375) (lf 900814488574951468) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 1099008059235991635) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454317793767399558) (lf 3219847) (lf 9002812838871671652388) (lf 7379454317793767399558)) (node (lf 6936768500368374268044) (lf 139649252262014) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405666967751) (lf 900825491073204282) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826438324303) (lf 78074720927756) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10035389073414974177288) (lf 13087801512) (lf 7231970450385677025328) (lf 10035389073414974177288)) (node (lf 837769598262853778) (lf 774711505488019486) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 729159) (lf 8265096218100487585864) (lf 729159) (lf 729159)) (node (lf 16577880243) (lf 8707718963693170966540) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403094669) (lf 139651064529022) (lf 1153035866567475262) (lf 10403094669)) (node (lf 8389107771) (lf 12215189628) (lf 8389107771) (lf 8389107771)) (node (lf 8389402717) (lf 14966669354) (lf 8389402717) (lf 8389402717)) (node (lf 141303419248833) (lf 9002776801278559600660) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4630683653) (lf 3391829) (lf 129754989428796) (lf 4630683653)) (node (lf 102815948431499) (lf 105562780565520) (lf 102815948431499) (lf 102815948431499)) (node (lf 128106595147973) (lf 954857687324721196) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584161865) (lf 6936615357632695353352) (lf 7584161865) (lf 7584161865))) (node (node (lf 1155085) (lf 107212585435152) (lf 1153035864822644772) (lf 1155085)) (node (lf 12819194023) (lf 113261912719438) (lf 12819194023) (lf 12819194023)) (node (lf 53331750412305) (lf 1080966172667117626) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040911055) (lf 91268860657676) (lf 16040911055) (lf 16040911055))) (node (node (lf 936828446616682632) (lf 954857689941966892) (lf 1153035865627951152) (lf 936828446616682632)) (node (lf 499733) (lf 900819991636017182) (lf 499733) (lf 499733)) (node (lf 2023635) (lf 123153624596556) (lf 2023635) (lf 2023635)) (node (lf 17114783987) (lf 97866064740366) (lf 17114783987) (lf 17114783987))) (node (node (lf 10551960982613777399830) (lf 1008919579315667022) (lf 8781695128555888640080) (lf 10551960982613777399830)) (node (lf 106115691372703) (lf 109962437689416) (lf 106115691372703) (lf 106115691372703)) (node (lf 12986944728738600517712) (lf 950356289404665892) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195149) (lf 1153024868632461332) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9597689991) (lf 3539297) (lf 130855843250256) (lf 9597689991)) (node (lf 59926403964941) (lf 1080943082922934288) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262142083443753096) (lf 12886392908) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315742763) (lf 130851011411976) (lf 7315742763) (lf 7315742763))) (node (node (lf 774698310208405636) (lf 107213927677996) (lf 9002857875967457067046) (lf 774698310208405636)) (node (lf 1450033) (lf 113262583808078) (lf 1450033) (lf 1450033)) (node (lf 123709085573265) (lf 1008916280579457096) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488242360368) (lf 6936714439023520940044) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 954846693886673028) (lf 131953610481776) (lf 8707718984583891894322) (lf 954846693886673028)) (node (lf 855784546461073558) (lf 900806791993557022) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101272277) (lf 1144037459111149664) (lf 15101272277) (lf 15101272277)) (node (lf 16846315707) (lf 8560136005003482988558) (lf 16846315707) (lf 16846315707))) (node (node (lf 1351717) (lf 100065759854608) (lf 1351717) (lf 1351717)) (node (lf 106115691421873) (lf 1144030864859971668) (lf 106115691421873) (lf 106115691421873)) (node (lf 1925349) (lf 1004400585250062384) (lf 1925349) (lf 1925349)) (node (lf 3195173) (lf 103365099356196) (lf 3195173) (lf 3195173)))) (node (node (node (lf 110510650499207) (lf 3162479) (lf 6936741473815424745508) (lf 110510650499207)) (node (lf 103915460059301) (lf 954849992622374942) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827939109294114947140) (lf 123157516910668) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722466349) (lf 8560081958509419560968) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671480967) (lf 774708756708950046) (lf 7231970447087142141994) (lf 10671480967)) (node (lf 106114751766697) (lf 131951596798028) (lf 106114751766697) (lf 106114751766697)) (node (lf 1990867) (lf 1080980471687282772) (lf 1990867) (lf 1990867)) (node (lf 132507057660081) (lf 8560081960708442816524) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 118757524684948) (lf 1144021520219095098) (lf 8781532987974186729532) (lf 118757524684948)) (node (lf 105016045559987) (lf 1080950780309930014) (lf 105016045559987) (lf 105016045559987)) (node (lf 1810635) (lf 140751649472524) (lf 1810635) (lf 1810635)) (node (lf 141304358985967) (lf 114359142055956) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 100616656707719) (lf 8855148803294062952464) (lf 100616656707719) (lf 100616656707719)) (node (lf 46734143692805) (lf 1144014372453990444) (lf 46734143692805) (lf 46734143692805)) (node (lf 7315726437) (lf 1098994320172548156) (lf 7315726437) (lf 7315726437)) (node (lf 3457325) (lf 17181229094) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335435) (lf 3375437) (lf 134152230699056) (lf 1335435)) (node (lf 1044928033423917192) (lf 105565331259408) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8486430125394151096454) (lf 927836086473424940) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927719) (lf 140753864646772) (lf 7449927719) (lf 7449927719))) (node (node (lf 2885787659) (lf 3441021) (lf 8560136017098110894116) (lf 2885787659)) (node (lf 8707709974640019669132) (lf 900814493675225132) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092566125297806) (lf 1008911882130292794) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192090831) (lf 1152999579327774732) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10035389090457605734408) (lf 113260972589091) (lf 8781496952580097933360) (lf 10035389090457605734408)) (node (lf 8929061901273685835922) (lf 92369580949534) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 974931) (lf 8855446071655795523656) (lf 974931) (lf 974931)) (node (lf 958579) (lf 1153029266142167052) (lf 958579) (lf 958579))) (node (node (lf 14832279693) (lf 109964250021960) (lf 1153051259730493502) (lf 14832279693)) (node (lf 12953559227) (lf 954865386858905658) (lf 12953559227) (lf 12953559227)) (node (lf 15101305045) (lf 14966816828) (lf 15101305045) (lf 15101305045)) (node (lf 1157564758318907584) (lf 8707655917696434176020) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 11074084997) (lf 3424599) (lf 114361960628286) (lf 11074084997)) (node (lf 15771984011) (lf 1080969473349779472) (lf 15771984011) (lf 15771984011)) (node (lf 119311039013061) (lf 9371954890327439704108) (lf 119311039013061) (lf 119311039013061)) (node (lf 128108608430249) (lf 1153002877594271752) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9887797105876965343236) (lf 878304191582781456) (lf 1153051257985663012) (lf 9887797105876965343236)) (node (lf 16040583339) (lf 12215058556) (lf 16040583339) (lf 16040583339)) (node (lf 44535388905489) (lf 8855392020763685584954) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856946281) (lf 103363488743436) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 936845489248239752) (lf 1080958479508570156) (lf 8781713125362212110384) (lf 936845489248239752)) (node (lf 958485) (lf 100066162343966) (lf 958485) (lf 958485)) (node (lf 1826967) (lf 8265096221399022469198) (lf 1826967) (lf 1826967)) (node (lf 16577781943) (lf 129751902421006) (lf 16577781943) (lf 16577781943))) (node (node (lf 999886538786652302) (lf 1008922877850550356) (lf 1153051260938453072) (lf 999886538786652302)) (node (lf 140200686117023) (lf 109962438082632) (lf 140200686117023) (lf 140200686117023)) (node (lf 1585320401457315920) (lf 950362886474530852) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293455) (lf 1153029266679037972) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208351879) (lf 3309923) (lf 130857453863016) (lf 11208351879)) (node (lf 33538393350157) (lf 8855391997673941401616) (lf 33538393350157) (lf 33538393350157)) (node (lf 5167996939) (lf 131954281726064) (lf 5167996939) (lf 5167996939)) (node (lf 15906726091) (lf 6493992579054663139336) (lf 15906726091) (lf 15906726091))) (node (node (lf 87420906365067) (lf 12886237336) (lf 1153049059096592422) (lf 87420906365067)) (node (lf 1369155862660481040) (lf 12886147196) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 132505178546321) (lf 113262583201868) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192107217) (lf 1153011673955860492) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10268893319) (lf 105565599850554) (lf 1153049059901898802) (lf 10268893319)) (node (lf 1107989974220062870) (lf 900806795214782494) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101272217) (lf 1062965519663857672) (lf 15101272217) (lf 15101272217)) (node (lf 14020088513050675347548) (lf 8707800029585975410702) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 774711505958748292) (lf 83572548010000) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 106115624304816) (lf 131952670638192) (lf 106115624304816) (lf 106115624304816)) (node (lf 1925351) (lf 140751649767472) (lf 1925351) (lf 1925351)) (node (lf 3162407) (lf 127554355527716) (lf 3162407) (lf 3162407)))) (node (node (node (lf 84122371432581) (lf 3408241) (lf 9002776810074652622884) (lf 84122371432581)) (node (lf 130304812884139) (lf 1144001176972279838) (lf 130304812884139) (lf 130304812884139)) (node (lf 100344827939109294114897932) (lf 1008919578443251790) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110016382146554406048989228) (lf 7231970428395444469768) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7600770206283894702214) (lf 105564056305694) (lf 1153024870108856362) (lf 7600770206283894702214)) (node (lf 132504104607917) (lf 113259899224142) (lf 132504104607917) (lf 132504104607917)) (node (lf 102762974726248130400632900) (lf 123158188228704) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419117745) (lf 8707664920497642422284) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1269787) (lf 13087801420) (lf 9002947960054632546364) (lf 1269787)) (node (lf 103916399583387) (lf 837764099965665324) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827019) (lf 950349691261059092) (lf 1827019) (lf 1827019)) (node (lf 141304358887615) (lf 134150351650836) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15503515783) (lf 900812294115098640) (lf 15503515783) (lf 15503515783)) (node (lf 97926681115943859833552900) (lf 7822257251347178405932) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 1062965523287736382) (lf 7315693605) (lf 7315693605)) (node (lf 3359035) (lf 104465013653546) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 130853293113386) (lf 90119)) (node (lf 128104447402149) (lf 1080956279210246160) (lf 128104447402149) (lf 128104447402149)) (node (lf 954873085387358340) (lf 900825490133680172) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638241477) (lf 1062965523690389572) (lf 15638241477) (lf 15638241477))) (node (node (lf 110511187435657) (lf 3359091) (lf 8560081973902582349860) (lf 110511187435657)) (node (lf 103915728511117) (lf 109962438312008) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465414) (lf 1144030865799495764) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080994218402152620) (lf 1153024867827154952) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 26939175854089) (lf 1080953531370700830) (lf 1153049059365027882) (lf 26939175854089)) (node (lf 132504104607889) (lf 1144030863786229844) (lf 132504104607889) (lf 132504104607889)) (node (lf 134704738771093) (lf 927851479636213832) (lf 134704738771093) (lf 134704738771093)) (node (lf 9445818463007429755056) (lf 7674692288364302270476) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1269899) (lf 123158188548192) (lf 9003074060844199149628) (lf 1269899)) (node (lf 7010609527555859234970) (lf 94569275293740) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1728667) (lf 1044951121959649300) (lf 1728667) (lf 1728667)) (node (lf 9445881521099733975230) (lf 6936714443421567451156) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1089541) (lf 3539277) (lf 129754318340146) (lf 1089541)) (node (lf 10994736881380184383522) (lf 100065222819856) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 57729259970569) (lf 1144008871808434220) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 6936606350433440595976) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624254603) (lf 3383707) (lf 8707718976887310499876) (lf 13624254603)) (node (lf 16040468651) (lf 1080958478770372652) (lf 16040468651) (lf 16040468651)) (node (lf 53331750412365) (lf 7600959380553625829434) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735759) (lf 6567707499954620760076) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 114908697059465) (lf 105564660326444) (lf 8560172052492199690288) (lf 114908697059465)) (node (lf 4094058533) (lf 7600833264370896437278) (lf 4094058533) (lf 4094058533)) (node (lf 103367511432038938879508502) (lf 1008919572671742028) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 134706416615636) (lf 9003074034455920082956) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 120958896783508) (lf 123158389325900) (lf 1153035866970128452) (lf 120958896783508)) (node (lf 69823216705567) (lf 12886278220) (lf 69823216705567) (lf 69823216705567)) (node (lf 1040479) (lf 14966980688) (lf 1040479) (lf 1040479)) (node (lf 3350935) (lf 9002812830075578630164) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 17181425726) (lf 11074183301)) (node (lf 26941055131661) (lf 8265042144118633463824) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595131529) (lf 102266795819066) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461640) (lf 97865662087176) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9731940491) (lf 927848735286345744) (lf 9002803832771928522790) (lf 9731940491)) (node (lf 16040583311) (lf 954865385785163834) (lf 16040583311) (lf 16040583311)) (node (lf 53331750363153) (lf 9371954898024021098554) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856716849) (lf 129751768203276) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7748434236364146507923) (lf 1144021519279570988) (lf 7010609522600271380530) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 105563720089630) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777753) (lf 1008922873085821012) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 6936723447322287325198) (lf 2056315) (lf 2056315))) (node (node (lf 303139) (lf 123158389555296) (lf 1153051262549065832) (lf 303139)) (node (lf 17114325179) (lf 131952670539852) (lf 17114325179) (lf 17114325179)) (node (lf 1013431976714764496) (lf 1098994318561935396) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3359007) (lf 9003074038853966594068) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122313) (lf 3309929) (lf 17181802604) (lf 1122313)) (node (lf 59926403915789) (lf 774706007527227422) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388921925) (lf 954873084379824200) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846250155) (lf 1153011673687425032) (lf 16846250155) (lf 16846250155))) (node (node (lf 113809185431687) (lf 116558433779779) (lf 8560081977201117233194) (lf 113809185431687)) (node (lf 16174686381) (lf 1008916277895102536) (lf 16174686381) (lf 16174686381)) (node (lf 1080987069898670224) (lf 139650862661708) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 141303419363505) (lf 6936741460621285212172) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12282224791) (lf 107214866579514) (lf 8560145037491505184828) (lf 12282224791)) (node (lf 34638710399003) (lf 1144001175227039774) (lf 34638710399003) (lf 34638710399003)) (node (lf 680011) (lf 1004392886252634124) (lf 680011) (lf 680011)) (node (lf 2089087) (lf 90169885884436) (lf 2089087) (lf 2089087))) (node (node (lf 161630826807302) (lf 83572548403216) (lf 161630826807302) (lf 161630826807302)) (node (lf 140750441906352) (lf 900819992575541292) (lf 140750441906352) (lf 140750441906352)) (node (lf 1925315) (lf 1062972119552196658) (lf 1925315) (lf 1925315)) (node (lf 3162411) (lf 93469628776486) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 103365904662576) (lf 1335429)) (node (lf 97318121808009) (lf 864785696119160848) (lf 97318121808009) (lf 97318121808009)) (node (lf 1630279) (lf 1008911881190768684) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 140751650029648) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379382255801213173892) (lf 3424633) (lf 6936777502612443775012) (lf 7379382255801213173892)) (node (lf 130304812884133) (lf 123156577845344) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644899552838074382) (lf 131953610162288) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 131957302001836) (lf 1153049057083326472) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 44531361882121) (lf 13087719592) (lf 7674647272159237783600) (lf 44531361882121)) (node (lf 133603213631667) (lf 131951596896368) (lf 133603213631667) (lf 133603213631667)) (node (lf 9003002018649834406036) (lf 109959484899400) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16846332147) (lf 9002857861673805905932) (lf 16846332147) (lf 16846332147))) (node (node (lf 12550660251) (lf 12886237308) (lf 1153055657642852412) (lf 12550660251)) (node (lf 9224218816401005428890) (lf 12215189580) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956932425629850) (lf 14161313828) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304358904033) (lf 1153011674492731412) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4630585349) (lf 3457359) (lf 107764756545596) (lf 4630585349)) (node (lf 12550774955) (lf 8264979093723850162192) (lf 12550774955) (lf 12550774955)) (node (lf 99135754527527676485877768) (lf 9371873825534146887724) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 78074452492296) (lf 1908841) (lf 1908841))) (node (node (lf 11476885643) (lf 3506559) (lf 1153029267752779812) (lf 11476885643)) (node (lf 12819243151) (lf 12886392984) (lf 12819243151) (lf 12819243151)) (node (lf 62127843434569) (lf 927843783054819386) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040943823) (lf 9002677717688710758412) (lf 16040943823) (lf 16040943823))) (node (node (lf 114910844559501) (lf 107213927055404) (lf 8707800048277673082928) (lf 114910844559501)) (node (lf 7852154917) (lf 774706005648179230) (lf 7852154917) (lf 7852154917)) (node (lf 2023641) (lf 116556554731596) (lf 2023641) (lf 2023641)) (node (lf 134706416615636) (lf 91268994875406) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1302559) (lf 139651063988300) (lf 9003083072441500418116) (lf 1302559)) (node (lf 106115691405471) (lf 131954281611376) (lf 106115691405471) (lf 106115691405471)) (node (lf 2089183) (lf 2097235) (lf 2089183) (lf 2089183)) (node (lf 3293449) (lf 8560136008302017871892) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617319431) (lf 3473761) (lf 17181474884) (lf 2617319431)) (node (lf 59926403964965) (lf 927820693310636048) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560226109437932765320) (lf 102266796212282) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1080992019110232232) (lf 114358336749576) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 95117487743109) (lf 1144021517400522768) (lf 7231970444888118886438) (lf 95117487743109)) (node (lf 1071961176731369614) (lf 1144016570135068730) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 132505178595529) (lf 109964048302152) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129454063665) (lf 6272631652368769122316) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268876933) (lf 13087719500) (lf 8781496953679609561138) (lf 10268876933)) (node (lf 135801968418983) (lf 1080969474289303582) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288969) (lf 1144030862041382996) (lf 6510288969) (lf 6510288969)) (node (lf 17114816755) (lf 1153018271159943182) (lf 17114816755) (lf 17114816755))) (node (node (lf 1368227) (lf 139651063988348) (lf 1368227) (lf 1368227)) (node (lf 140200551833759) (lf 1008922876038611028) (lf 140200551833759) (lf 140200551833759)) (node (lf 876647) (lf 1004399485335765034) (lf 876647) (lf 876647)) (node (lf 3490079) (lf 93469494558756) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1188989884648439812) (lf 3244397) (lf 1153012775078117412) (lf 1188989884648439812)) (node (lf 103915728511147) (lf 900806797093830686) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388872717) (lf 1144024268729729096) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792478797) (lf 1153014972222357512) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10671480971) (lf 10939990140) (lf 6936777505910978658346) (lf 10671480971)) (node (lf 12953460881) (lf 113259898847308) (lf 12953460881) (lf 12953460881)) (node (lf 942163) (lf 113262583578702) (lf 942163) (lf 942163)) (node (lf 132507057856689) (lf 6936768482219049484300) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 119307280490633) (lf 1080971125435793466) (lf 7674728343549600366652) (lf 119307280490633)) (node (lf 67623924949035) (lf 954849990743326750) (lf 67623924949035) (lf 67623924949035)) (node (lf 1007643) (lf 950373879980359692) (lf 1007643) (lf 1007643)) (node (lf 14093884494345342271550) (lf 97866467393556) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 12282306727) (lf 864777999537651728) (lf 12282306727) (lf 12282306727)) (node (lf 1663171) (lf 1008906383632629804) (lf 1663171) (lf 1663171)) (node (lf 1597603) (lf 950367286131720252) (lf 1597603) (lf 1597603)) (node (lf 3309867) (lf 114360350015526) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335431) (lf 3424585) (lf 127555160834096) (lf 1335431)) (node (lf 792726454291169416) (lf 774698309066784784) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13490512007) (lf 8265042159511796252716) (lf 13490512007) (lf 13490512007)) (node (lf 9003074085041038983332) (lf 1099008065611399276) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7379454317793767399556) (lf 3375485) (lf 1153019372147982372) (lf 7379454317793767399556)) (node (lf 8707709976289488486564) (lf 100067102097452) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405666967695) (lf 105565599137850) (lf 131405666967695) (lf 131405666967695)) (node (lf 13503584177088541573222) (lf 6493893502061884063756) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 82209907429028706310520840) (lf 109962437656611) (lf 7674692308155511570480) (lf 82209907429028706310520840)) (node (lf 1089973376620322978) (lf 105564391850014) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 974937) (lf 8855392028460266979400) (lf 974937) (lf 974937)) (node (lf 16846315699) (lf 9002866868873060663308) (lf 16846315699) (lf 16846315699))) (node (node (lf 12684845205) (lf 109964249628744) (lf 8707908142365311565886) (lf 12684845205)) (node (lf 68723570860077) (lf 105565599891514) (lf 68723570860077) (lf 68723570860077)) (node (lf 6241820749) (lf 14161412144) (lf 6241820749) (lf 6241820749)) (node (lf 141304291786976) (lf 1153014973027663892) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 4630814725) (lf 3424597) (lf 130854501072956) (lf 4630814725)) (node (lf 129205167038635) (lf 927847086018904080) (lf 129205167038635) (lf 129205167038635)) (node (lf 110514274869385) (lf 9371900847131911159852) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960349040712) (lf 1152999579059339272) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 24740152582155) (lf 774708755769425936) (lf 9003056033251550101540) (lf 24740152582155)) (node (lf 11476983951) (lf 116560447602772) (lf 11476983951) (lf 11476983951)) (node (lf 62127843434513) (lf 102262903504954) (lf 62127843434513) (lf 62127843434513)) (node (lf 17114718415) (lf 93467883945996) (lf 17114718415) (lf 17114718415))) (node (node (lf 7674638247921714299016) (lf 954870334929666092) (lf 8707908134668730171440) (lf 7674638247921714299016)) (node (lf 958525) (lf 954863187164561438) (lf 958525) (lf 958525)) (node (lf 1728663) (lf 131949717749836) (lf 1728663) (lf 1728663)) (node (lf 16577880247) (lf 103363622961166) (lf 16577880247) (lf 16577880247))) (node (node (lf 10551960982613777399822) (lf 1080977173353726030) (lf 1153049061915164752) (lf 10551960982613777399822)) (node (lf 140200686117047) (lf 927851485676027976) (lf 140200686117047) (lf 140200686117047)) (node (lf 12986944728738600517712) (lf 1004399484933111844) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244301) (lf 8560145015501272629268) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 3162467) (lf 134154378182736) (lf 10134560903)) (node (lf 33538393350181) (lf 79173159321616) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663051) (lf 113262584053838) (lf 1663051) (lf 1663051)) (node (lf 7449960491) (lf 134149546344456) (lf 7449960491) (lf 7449960491))) (node (node (lf 1171471) (lf 102264782405667) (lf 1153024869840420902) (lf 1171471)) (node (lf 62125695672337) (lf 116561118691412) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178595473) (lf 1080973874617516104) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312604388730732592) (lf 7010501415318493364236) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1237015) (lf 131954483052656) (lf 1153025970157371442) (lf 1237015)) (node (lf 1107989974220161190) (lf 7600959365160463040542) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14564368585) (lf 950340894362599432) (lf 14564368585) (lf 14564368585)) (node (lf 16846250171) (lf 1153024868229808142) (lf 16846250171) (lf 16846250171))) (node (node (lf 10773348923200854310916) (lf 837753103238774800) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 141300197744829) (lf 1080987067146436704) (lf 141300197744829) (lf 141300197744829)) (node (lf 1990885) (lf 950362887279837232) (lf 1990885) (lf 1990885)) (node (lf 3227941) (lf 104464611000356) (lf 3227941) (lf 3227941)))) (node (node (node (lf 92919001325703) (lf 3285391) (lf 7674611236765148987428) (lf 92919001325703)) (node (lf 95119232770189) (lf 1008893188150919198) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344237589254090412032012) (lf 131953610063948) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792429645) (lf 8707655911099364409352) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 113810124955783) (lf 100066498166814) (lf 7674692304856976687146) (lf 113810124955783)) (node (lf 97318390276241) (lf 10201563212) (lf 97318390276241) (lf 97318390276241)) (node (lf 1728659) (lf 116561118462036) (lf 1728659) (lf 1728659)) (node (lf 141303419314385) (lf 8707655913298387664908) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 972861642219094152) (lf 109964049014856) (lf 9002893916859104002108) (lf 972861642219094152)) (node (lf 105016045559979) (lf 9372026940224896368670) (lf 105016045559979) (lf 105016045559979)) (node (lf 2056413) (lf 140752454778892) (lf 2056413) (lf 2056413)) (node (lf 141304358985919) (lf 127553281785876) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 127005875314855) (lf 711647914283483152) (lf 127005875314855) (lf 127005875314855)) (node (lf 55531042086981) (lf 864793394579718188) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258181) (lf 140751649865788) (lf 7047258181) (lf 7047258181)) (node (lf 3178801) (lf 96768432144426) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597579) (lf 3391821) (lf 17181311024) (lf 1597579)) (node (lf 1044931881915957384) (lf 927841588460765200) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1646665) (lf 954857684640301100) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 140753864745076) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885804043) (lf 3473789) (lf 8707709969688055742500) (lf 2885804043)) (node (lf 8707709976289488437388) (lf 94568201158700) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092566125265038) (lf 1080969476168351802) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194347) (lf 81373255860236) (lf 16175194347) (lf 16175194347))) (node (node (lf 79724190736521) (lf 131954482937968) (lf 9002857881465015205936) (lf 79724190736521)) (node (lf 499763) (lf 819749700784979998) (lf 499763) (lf 499763)) (node (lf 679959) (lf 1008916276016054344) (lf 679959) (lf 679959)) (node (lf 8389566549) (lf 8707800028486463782924) (lf 8389566549) (lf 8389566549))) (node (node (lf 14832607381) (lf 1144024269602144328) (lf 1153052359242137662) (lf 14832607381)) (node (lf 12685107373) (lf 1008908582387449914) (lf 12685107373) (lf 12685107373)) (node (lf 1843421) (lf 14161576004) (lf 1843421) (lf 1843421)) (node (lf 1157564758318907584) (lf 9002803822876323872788) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 13221568645) (lf 3473751) (lf 127556100358206) (lf 13221568645)) (node (lf 8633913990596238000266) (lf 105562780958736) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107132035269) (lf 1080958476891324460) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789388489) (lf 90169080578056) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 81000834017446539126980612) (lf 105564056190992) (lf 1153055656032239652) (lf 81000834017446539126980612)) (node (lf 16040419471) (lf 139650191786110) (lf 16040419471) (lf 16040419471)) (node (lf 62128917192781) (lf 954865383906115642) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946257) (lf 104463000387596) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10134659219) (lf 1080971124496269356) (lf 9003074054247129382960) (lf 10134659219)) (node (lf 4093943829) (lf 1144014371514466334) (lf 4093943829) (lf 4093943829)) (node (lf 2023623) (lf 8855392031758801862734) (lf 2023623) (lf 2023623)) (node (lf 1144050111280365750) (lf 134149948997646) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 999903581552459926) (lf 1080980471888609364) (lf 1153052360450097232) (lf 999903581552459926)) (node (lf 12819325111) (lf 1144024267790205000) (lf 12819325111) (lf 12819325111)) (node (lf 123709890961617) (lf 1004406082002976804) (lf 123709890961617) (lf 123709890961617)) (node (lf 3375377) (lf 9002947938064399990804) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355835527) (lf 3342691) (lf 134155988795496) (lf 13355835527)) (node (lf 59927477755949) (lf 954842294161932304) (lf 59927477755949) (lf 59927477755949)) (node (lf 15772278987) (lf 12886392956) (lf 15772278987) (lf 15772278987)) (node (lf 15906726059) (lf 6936714436824497684488) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731956875) (lf 13087801496) (lf 1153051258119880742) (lf 9731956875)) (node (lf 167133284016144) (lf 139650862874750) (lf 167133284016144) (lf 167133284016144)) (node (lf 132506252353681) (lf 116561118134348) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192107185) (lf 6936723446222775697420) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12282175639) (lf 107215270133818) (lf 9003074055346641010738) (lf 12282175639)) (node (lf 9076653868811560468630) (lf 9371846796239801221150) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564270233) (lf 140751649439752) (lf 14564270233) (lf 14564270233)) (node (lf 14020088513050675347516) (lf 1153049057485979662) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1026915284316102818) (lf 927825095786348560) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1153027620231151792) (lf 1144046258022760560) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990887) (lf 140752455073840) (lf 1990887) (lf 1990887)) (node (lf 3211559) (lf 129753378816036) (lf 3211559) (lf 3211559)))) (node (node (node (lf 92918464454789) (lf 3441009) (lf 1153014974101405732) (lf 92918464454789)) (node (lf 130303739125901) (lf 94569275523116) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695823) (lf 1080977172481310798) (lf 1695823) (lf 1695823)) (node (lf 110016824868412175078228012) (lf 7674692286165279014920) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1187857) (lf 107215269904414) (lf 8560145027595900534826) (lf 1187857)) (node (lf 132503030833297) (lf 1144027565251346510) (lf 132503030833297) (lf 132503030833297)) (node (lf 102762089264516544363790356) (lf 1144037463540351072) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445818464107210014896) (lf 9002812825677532119052) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3959676955) (lf 113262583898190) (lf 1153035866433257532) (lf 3959676955)) (node (lf 138001394393259) (lf 105564660367404) (lf 138001394393259) (lf 138001394393259)) (node (lf 2056415) (lf 1004392886789505044) (lf 2056415) (lf 2056415)) (node (lf 140204578889967) (lf 17181081620) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 127005875298439) (lf 92368641032208) (lf 127005875298439) (lf 127005875298439)) (node (lf 125908377215173) (lf 8264979109117012951084) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564549) (lf 1071972722542493758) (lf 7852564549) (lf 7852564549)) (node (lf 3391803) (lf 107763548586026) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 1106053) (lf 3178821) (lf 134151828045866) (lf 1106053)) (node (lf 97318121824393) (lf 92368641425424) (lf 97318121824393) (lf 97318121824393)) (node (lf 1026930679425286276) (lf 105564659613740) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241445) (lf 1098994320709419076) (lf 15638241445) (lf 15638241445))) (node (node (lf 110512261177481) (lf 3252619) (lf 8707655926492527198244) (lf 110512261177481)) (node (lf 130304812916909) (lf 11275534412) (lf 130304812916909) (lf 130304812916909)) (node (lf 100948774286038799349235726) (lf 1080987068085960800) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080994218402152620) (lf 1153025967338799112) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 44531361898505) (lf 1080971123556745246) (lf 9003074050948594499626) (lf 44531361898505)) (node (lf 8855301943827363070096) (lf 1080987066072694880) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 134704470204565) (lf 954873077803089992) (lf 134704470204565) (lf 134704470204565)) (node (lf 1990771) (lf 8560136003903971360780) (lf 1990771) (lf 1990771))) (node (node (lf 1532059) (lf 123158390112352) (lf 1153051259596275772) (lf 1532059)) (node (lf 9224227824150620029098) (lf 1144008874627416108) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056395) (lf 1062965520469164052) (lf 2056395) (lf 2056395)) (node (lf 9445881521099197104318) (lf 7674584206371291693076) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 872488965) (lf 3359055) (lf 134152364916786) (lf 872488965)) (node (lf 10994736873683535806474) (lf 1144014370574942224) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 57729796874249) (lf 7822347323339725979692) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 8707493781512778776584) (lf 16577781927) (lf 16577781927))) (node (node (lf 10403045515) (lf 3408255) (lf 1153025969217847332) (lf 10403045515)) (node (lf 12819243175) (lf 94568201551916) (lf 12819243175) (lf 12819243175)) (node (lf 62127843434573) (lf 7822320309438543102010) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114734831) (lf 6936642381429482881036) (lf 17114734831) (lf 17114734831))) (node (node (lf 114910844559503) (lf 107215270019116) (lf 8707746005082144538672) (lf 114910844559503)) (node (lf 4094058517) (lf 7822194193255813709854) (lf 4094058517) (lf 4094058517)) (node (lf 1777875) (lf 1080977167783411788) (lf 1777875) (lf 1777875)) (node (lf 16443654372) (lf 1153051256375050252) (lf 16443654372) (lf 16443654372))) (node (node (lf 120958896783500) (lf 131952334995532) (lf 8781695121958818873412) (lf 120958896783500)) (node (lf 174830805049402) (lf 113262583939150) (lf 174830805049402) (lf 174830805049402)) (node (lf 778271) (lf 15838576723) (lf 778271) (lf 778271)) (node (lf 3178761) (lf 1153019371074240532) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221666949) (lf 3375457) (lf 114362363281476) (lf 13221666949)) (node (lf 59926672416811) (lf 8855337954478412857360) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107132035209) (lf 954865387798429754) (lf 128107132035209) (lf 128107132035209)) (node (lf 1080992019110461608) (lf 103363220307976) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 95117487743115) (lf 1008913528579162128) (lf 1153018272770555942) (lf 95117487743115)) (node (lf 855780697633505422) (lf 1008908581313708090) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 62127843385361) (lf 1080966173472718906) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722695761) (lf 130851279847436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220629) (lf 107214867447866) (lf 7231970451485188653106) (lf 1220629)) (node (lf 105015642841239) (lf 927847086958428190) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288981) (lf 9371954912317672259668) (lf 6510288981) (lf 6510288981)) (node (lf 8523849851) (lf 1153014972625010702) (lf 8523849851) (lf 8523849851))) (node (node (lf 319523) (lf 1144037463741677664) (lf 1153052362060709992) (lf 319523)) (node (lf 140200551866527) (lf 11275305036) (lf 140200551866527) (lf 140200551866527)) (node (lf 1153045214564942040) (lf 1099000915631702052) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408159) (lf 1153051256911921172) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1188959098322862084) (lf 3342697) (lf 134156391448686) (lf 1188959098322862084)) (node (lf 59927477723149) (lf 100066162573342) (lf 59927477723149) (lf 59927477723149)) (node (lf 59928551710789) (lf 1008916279908368456) (lf 59928551710789) (lf 59928551710789)) (node (lf 15772246187) (lf 6936723444023752441864) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671497359) (lf 123155503644707) (lf 8707655929791062081578) (lf 10671497359)) (node (lf 12953460905) (lf 1080973871933161544) (lf 12953460905) (lf 12953460905)) (node (lf 8855446076609906933904) (lf 954876383585796174) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507191877809) (lf 8707628891700623392780) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12282159239) (lf 927848738104918074) (lf 8707718990081450033212) (lf 12282159239)) (node (lf 33539064487979) (lf 7822347315643144585246) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007699) (lf 950357387305697292) (lf 1007699) (lf 1007699)) (node (lf 14093884496544902529118) (lf 91269397528596) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 161635054706722) (lf 1143997877900525584) (lf 161635054706722) (lf 161635054706722)) (node (lf 565315) (lf 100067101474860) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 1098994319501459506) (lf 1925283) (lf 1925283)) (node (lf 3195179) (lf 96768163708966) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 104465416306736) (lf 1597573)) (node (lf 128104984289445) (lf 774698305845559312) (lf 128104984289445) (lf 128104984289445)) (node (lf 5302198343) (lf 1080969475228827692) (lf 5302198343) (lf 5302198343)) (node (lf 16443547845) (lf 1062977069569114216) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379454313395251101828) (lf 3449251) (lf 8707664933691781955620) (lf 7379454313395251101828)) (node (lf 130303739076749) (lf 131952670867568) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405666967755) (lf 1144046258962284656) (lf 131405666967755) (lf 131405666967755)) (node (lf 1957999) (lf 1153051256106614792) (lf 1957999) (lf 1957999))) (node (node (lf 44533509398541) (lf 102265857007674) (lf 8707664940288851722288) (lf 44533509398541)) (node (lf 133602945163411) (lf 1144046256949018736) (lf 133602945163411) (lf 133602945163411)) (node (lf 9003002017000365523092) (lf 8855365006862502707272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662515) (lf 1153024868095590412) (lf 16443662515) (lf 16443662515))) (node (node (lf 12550627475) (lf 13087801468) (lf 8560172060188781084734) (lf 12550627475)) (node (lf 1548349) (lf 113261912850510) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 14966620196) (lf 6510321749) (lf 6510321749)) (node (lf 141304358904001) (lf 6494019607249497178132) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 2483134469) (lf 3539279) (lf 114361826410556) (lf 2483134469)) (node (lf 11611234443) (lf 837748703850086416) (lf 11611234443) (lf 11611234443)) (node (lf 99135754527527676485861384) (lf 8265096202707324796972) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274569) (lf 6051171642093026263048) (lf 7047274569) (lf 7047274569))) (node (node (lf 13624500363) (lf 3539327) (lf 8560226089090658467876) (lf 13624500363)) (node (lf 16040583345) (lf 109963377836104) (lf 16040583345) (lf 16040583345)) (node (lf 44535523123217) (lf 954865381221695546) (lf 44535523123217) (lf 44535523123217)) (node (lf 140203773452495) (lf 1153002877862707212) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 114910844559497) (lf 927836092177694764) (lf 8781587024572645507120) (lf 114910844559497)) (node (lf 7852154901) (lf 9371720695450234617886) (lf 7852154901) (lf 7852154901)) (node (lf 1777815) (lf 1144030862041055308) (lf 1777815) (lf 1777815)) (node (lf 16443539668) (lf 93468018163726) (lf 16443539668) (lf 16443539668))) (node (node (lf 34636696838159) (lf 954876381639639118) (lf 1153055658179723332) (lf 34636696838159)) (node (lf 140200686117051) (lf 12886278268) (lf 140200686117051) (lf 140200686117051)) (node (lf 1826975) (lf 2097375) (lf 1826975) (lf 1826975)) (node (lf 3326217) (lf 8707709960891962720276) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617368583) (lf 3490145) (lf 127557308317776) (lf 2617368583)) (node (lf 33538124898317) (lf 954842291477512208) (lf 33538124898317) (lf 33538124898317)) (node (lf 8560262138234951729288) (lf 1144016572148334650) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1080992018976014504) (lf 127552476479496) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 11611021453) (lf 107212988153886) (lf 8560136018197622521894) (lf 11611021453)) (node (lf 1071961176731336846) (lf 109964048924744) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 114912858284177) (lf 927851487286640712) (lf 114912858284177) (lf 114912858284177)) (node (lf 13577312605488510992464) (lf 6493992581253686394892) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14295441557) (lf 116561320263764) (lf 9002857882564526833714) (lf 14295441557)) (node (lf 105015642742935) (lf 105563720482846) (lf 105015642742935) (lf 105015642742935)) (node (lf 794713) (lf 1080987064193646688) (lf 794713) (lf 794713)) (node (lf 17114816747) (lf 7231970431693979353102) (lf 17114816747) (lf 17114816747))) (node (node (lf 1400995) (lf 711652313672171536) (lf 1400995) (lf 1400995)) (node (lf 17114325151) (lf 1080980470076670036) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 1004406082405629994) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522847) (lf 96768029491236) (lf 3522847) (lf 3522847)))) (node (node (node (lf 84122371432583) (lf 3309933) (lf 6494019616045590200356) (lf 84122371432583)) (node (lf 97318390292621) (lf 86871619764254) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162573) (lf 113261912113228) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930637) (lf 6936768480020026228744) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113810124955787) (lf 13087473788) (lf 8707664936990316838954) (lf 113810124955787)) (node (lf 16174817457) (lf 116558433779788) (lf 16174817457) (lf 16174817457)) (node (lf 1745107) (lf 1144027567935701070) (lf 1745107) (lf 1745107)) (node (lf 141303419347153) (lf 7231916387398939181068) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 84122707067016) (lf 102265521143866) (lf 8560172059089269456956) (lf 84122707067016)) (node (lf 94905178124558541550665754) (lf 9371900839435329765406) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608356753915930) (lf 1062965519932293132) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457101795695841518534718) (lf 103364025614356) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11342766215) (lf 7822131135164449013776) (lf 11342766215) (lf 11342766215)) (node (lf 1613893) (lf 1080963977670688812) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 1044951124644003900) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326251) (lf 129753513033766) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1597575) (lf 3457353) (lf 129754184122416) (lf 1597575)) (node (lf 1044931881915957412) (lf 9371720687753653223440) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15503843527) (lf 900814491796176940) (lf 15503843527) (lf 15503843527)) (node (lf 7449944167) (lf 140753327775852) (lf 7449944167) (lf 7449944167))) (node (node (lf 1138699) (lf 3391869) (lf 7010609514903689986084) (lf 1138699)) (node (lf 8707655931444491223180) (lf 837764098891923500) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125297862) (lf 927847088837476410) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503521126143666995278) (lf 6936615359831718608908) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10035389090457605750796) (lf 109964250382408) (lf 8560136023695180660784) (lf 10035389090457605750796)) (node (lf 1089971177395601554) (lf 1008898686111711262) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 729111) (lf 954873080487510088) (lf 729111) (lf 729111)) (node (lf 9224480056519836713138) (lf 1153025967607234572) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12684845197) (lf 954873085252239432) (lf 1153049060707205182) (lf 12684845197)) (node (lf 8389107757) (lf 900822191330361402) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 14966718512) (lf 8389369941) (lf 8389369941)) (node (lf 141304291786944) (lf 6567833605142233874452) (lf 141304291786944) (lf 141304291786944)))) (node (node (node (lf 9463472261) (lf 3473749) (lf 134153036005436) (lf 9463472261)) (node (lf 12550758539) (lf 954868683783176208) (lf 12550758539) (lf 12550758539)) (node (lf 114912455614601) (lf 8855446056262632734764) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789404873) (lf 81372987424776) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 42334217707533) (lf 878296495001272336) (lf 1153049058962374692) (lf 42334217707533)) (node (lf 16040419495) (lf 123157517369440) (lf 16040419495) (lf 16040419495)) (node (lf 53331750395977) (lf 927843786141843514) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372026984762366017742) (lf 96766418878476) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 936845489248256140) (lf 1008900885470511148) (lf 8781695110963702595632) (lf 936845489248256140)) (node (lf 303125) (lf 1008906382693105694) (lf 303125) (lf 303125)) (node (lf 1827015) (lf 1144046255204073548) (lf 1827015) (lf 1827015)) (node (lf 17114783975) (lf 104463134605326) (lf 17114783975) (lf 17114783975))) (node (node (lf 10551960982613777367054) (lf 113262784905294) (lf 8781713142954398154832) (lf 10551960982613777367054)) (node (lf 12953575583) (lf 954873083440300104) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348696) (lf 950357388916310052) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293453) (lf 1153025968144105492) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208302727) (lf 3195235) (lf 17181573200) (lf 11208302727)) (node (lf 26941055082509) (lf 8265069165716397735952) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 116561118937172) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 17180983304) (lf 16040960235) (lf 16040960235))) (node (node (lf 43432789811215) (lf 102264782479418) (lf 1153025969352065062) (lf 43432789811215)) (node (lf 167129056116752) (lf 123158188458080) (lf 167129056116752) (lf 167129056116752)) (node (lf 132506252353737) (lf 109964048695368) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107241) (lf 8707601870102859120652) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10268893331) (lf 12215148668) (lf 8560226096787239862322) (lf 10268893331)) (node (lf 1107989974220161174) (lf 7822320294045380313118) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564368537) (lf 9127485448) (lf 14564368537) (lf 14564368537)) (node (lf 1144052310303654074) (lf 1153025967741452302) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 95119098552453) (lf 105563317993488) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197744817) (lf 123156577615968) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876163) (lf 1004406082808283184) (lf 1876163) (lf 1876163)) (node (lf 3309861) (lf 107763145932836) (lf 3309861) (lf 3309861)))) (node (node (node (lf 110511187370119) (lf 3342703) (lf 8560054952304818077732) (lf 110511187370119)) (node (lf 130303739125925) (lf 1080950782188978206) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827885064449117683724) (lf 12214829132) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792233005) (lf 1153018270757289992) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13892706439) (lf 107214598815774) (lf 8560136020396645777450) (lf 13892706439)) (node (lf 132503030833321) (lf 139648178307148) (lf 132503030833321) (lf 132503030833321)) (node (lf 1744981) (lf 1144030866470584404) (lf 1744981) (lf 1744981)) (node (lf 141303419314353) (lf 9002803818478277361676) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 118757524684936) (lf 109964250579016) (lf 1153029269363392572) (lf 118757524684936)) (node (lf 103916399648939) (lf 1144001175227432990) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810587) (lf 950373880114577422) (lf 1810587) (lf 1810587)) (node (lf 141304358953199) (lf 129752305074196) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12282290311) (lf 9371657637358869921808) (lf 12282290311) (lf 12282290311)) (node (lf 97926681079912863791333380) (lf 7379535393577343860780) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 140752455172156) (lf 7047258149) (lf 7047258149)) (node (lf 3211569) (lf 97867943788586) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335443) (lf 3440973) (lf 103366038880306) (lf 1335443)) (node (lf 1044931881915941000) (lf 954863186225037328) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 57729796874309) (lf 1008900880974053420) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 5460866824533992112136) (lf 16577798375) (lf 16577798375))) (node (node (lf 9597722763) (lf 3506557) (lf 8781496945983028166692) (lf 9597722763)) (node (lf 11879669927) (lf 927836091439497260) (lf 11879669927) (lf 11879669927)) (node (lf 8781650092016033906830) (lf 105565599531066) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735783) (lf 6051198665889813790732) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 97316511015053) (lf 13087604860) (lf 1153024870511509552) (lf 97316511015053)) (node (lf 417829) (lf 864785697058684958) (lf 417829) (lf 417829)) (node (lf 974919) (lf 1080973870054113352) (lf 974919) (lf 974919)) (node (lf 1024117) (lf 1153035863212032012) (lf 1024117) (lf 1024117))) (node (node (lf 14832607373) (lf 113262784528460) (lf 8560226106682844512324) (lf 14832607373)) (node (lf 12953559213) (lf 1080966176425508922) (lf 12953559213) (lf 12953559213)) (node (lf 1810645) (lf 13959323728) (lf 1810645) (lf 1810645)) (node (lf 141303352131776) (lf 1153018271562596372) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 129755123646526) (lf 10000375941)) (node (lf 1417261) (lf 1144019868133081104) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 9372026947921477763116) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789388457) (lf 91268592222216) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9887797121270329483274) (lf 107215269789712) (lf 6936741474914936373286) (lf 9887797121270329483274)) (node (lf 12819161231) (lf 105565599760442) (lf 12819161231) (lf 12819161231)) (node (lf 53331750395921) (lf 9371900854828492554298) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856946225) (lf 107761535320076) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10403094675) (lf 94568939749420) (lf 1153051258790969392) (lf 10403094675)) (node (lf 7852236837) (lf 864793393640194078) (lf 7852236837) (lf 7852236837)) (node (lf 1630359) (lf 954876379022393422) (lf 1630359) (lf 1630359)) (node (lf 974953) (lf 17181032462) (lf 974953) (lf 974953))) (node (node (lf 999903581552459918) (lf 116561319788628) (lf 1153055658985029712) (lf 999903581552459918)) (node (lf 105015911309471) (lf 113260972589132) (lf 105015911309471) (lf 105015911309471)) (node (lf 141302345474257) (lf 950363985986175012) (lf 141302345474257) (lf 141302345474257)) (node (lf 3408145) (lf 1153035863748902932) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208417415) (lf 3178857) (lf 17181769832) (lf 11208417415)) (node (lf 59926672416781) (lf 8855446040869469945872) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893197963) (lf 139650863120510) (lf 13893197963) (lf 13893197963)) (node (lf 16846282987) (lf 7231862342004387381256) (lf 16846282987) (lf 16846282987))) (node (node (lf 113809185431691) (lf 13087473740) (lf 6567833617236861780010) (lf 113809185431691)) (node (lf 11879686313) (lf 109961363947592) (lf 11879686313) (lf 11879686313)) (node (lf 1080987069898670280) (lf 123158187999308) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303419363561) (lf 1153012773467504652) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671546515) (lf 900822190994817082) (lf 1153051258925187122) (lf 10671546515)) (node (lf 1531963) (lf 927828389892030494) (lf 1531963) (lf 1531963)) (node (lf 761931) (lf 950340894631034892) (lf 761931) (lf 761931)) (node (lf 14020088513050675216444) (lf 9003074035555431710734) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8412490009117514285188) (lf 954846693550620688) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140750441922748) (lf 139649252049020) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892547) (lf 950362887414054962) (lf 1892547) (lf 1892547)) (node (lf 3227943) (lf 130852890460196) (lf 3227943) (lf 3227943)))) (node (node (node (lf 92919001325701) (lf 3457393) (lf 6567833613938326896676) (lf 92919001325701)) (node (lf 103915728511141) (lf 12215189656) (lf 103915728511141) (lf 103915728511141)) (node (lf 61028331806735) (lf 1008922876978135124) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057873069) (lf 8560136001704948105224) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9346855575561) (lf 107212987531294) (lf 8707718980185845383210) (lf 9346855575561)) (node (lf 106114751733905) (lf 1008922874964869204) (lf 106114751733905) (lf 106114751733905)) (node (lf 102762974726248130400632852) (lf 131954281250928) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8892402629997261095088) (lf 1153019370537369612) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3959644171) (lf 113262785462350) (lf 8781695117560772362300) (lf 3959644171)) (node (lf 105015911211163) (lf 954857690277511212) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826971) (lf 950356288330924052) (lf 1826971) (lf 1826971)) (node (lf 140204578824383) (lf 6272631656766815633428) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8486322021408760414342) (lf 927833891879370768) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111478853765) (lf 8855274919476792344620) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 1098994320306765886) (lf 6778560549) (lf 6778560549)) (node (lf 3244351) (lf 114360618450986) (lf 3244351) (lf 3244351)))))))
set_option maxRecDepth 524288 in
private def p37005 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bbe977816ea67b1ccc39b85eea48313bc920533b8b52135c2ac85c2a6031c6438e9300a67322ac416c88110594bae3b492eb0b6d4cde26e85c8a66b042c80e51df8b5e0f1c8ef53338b524c9a971d20925c51f161d2817d0f894cc61d4932f87360f6a979c18125e516ce2a684c30b654cb6279858ca5c70ef41c4838b061a4b8a980cb7f09de4c02995d1d700454ca601c806f23fe4b8406281a6a64f05941e491d8a64b03b4011532389aa1272990c51f08594c762d7931ca63f153426285b48a7314e42a0931d875a477a3e7c8050f9d4c6e81b83391fa54c6619f9094a62f19bc8e553158b3a1432989c5af0786477a95dc5af07864aea988c6a5092d4c3e2d683bb037a162c3c2530d8b5a0eec8ec530b8e9e1d342f7530989e61d3438b53078b4212dc2da53058b5a1d441e3878a8a1b13bc286530382ca4762284c4ef0a11213e428884ea603053c28652ff82820c4a04ac5ad079e1a9c3c440938126001c04a52fd8ea20e8297dc68f0da51ac635586b10bdd4be63538782a5ef1a6434f85eea5eb05dc04f805325c14b1e2d292c68f8b16943e252f38b5e0ecc0b281bca5e30e4c3af52c78b6e211c45287c58f8a228c96352ef80de01ec8ff40e182c6038206dc18b01b606ea976c59d03494b269648832a5d7211c974c8a511454b9e0a381a4a5cb053c0d252e3847217ba1dfc3bf02ca477a970c14d0292008a96fc41108a14b768fb875ea5b7226444b52d9a3f613fa96bc83910a2227c3af52d5885e4b4e41992d19132204a41ac88f10694b3e275854709fe47ec8ed52cd8b4a1d1c95e87692597225c964c899114d4b1e0d985230ed14b161e28784a58705640b952c18ebe16dc8fbd1f7112d04660328118a57f057439c8356a57b1d1c3af52bb82b2477a346c5a90d19075601a81d4a57315542cf850a8fb701ac3ed88910f4d4ade31486270a854ad63a892b38e721e12030c1cd0c520182958c6010c8d4abe0e780a304f208f2956c65d014609f411e41e78c36079a43ac6090d152006056858c8fd7200443a87eaa5230744389834d252207fa3f2c1d10fc94aae3078726a5531954953c09d044d079e0e281e6a54b054c2cf81a6a547188422543fb87ce11c41fd52a1a4921f4294fc1d10e2a0c5a406c84510194a7693a87d0a537182439352998ca619f294bc26f04794a3e35d928ea52b1054011529387ce13e41fc529180260c6a8e8c65523a14a3e3288678a51b180c92f528b8aaa150a030c06103fd481e023920690c7221c43152898cae1a12943c191031e008a942c6d90d094a0e3f487a303d14a06306868490db221c43642dda4ce0b722fec3e70bfa13e41fd51d38396474a0f0c1cb0c0e078293fc60d24fb072c0f0440b87d2102a93dc0610a8549de33c82d924ee21aa0edc1cb00820a2c0ed52798ca61e860e487a08f671ecc93bc8930fed48be30881dd839607723d0c09b08e21e82438c1cb245d1f960a0923a8f4319ec43487a10fca089a3d2c7a510e149d644887da8fbf072c024861303c11e8e3d187dea4e749c432987ef10bb173c3d2885ca4e3194c112526f8d0649b632c865b0b1949ae0ce858ca4d30b64933c7db11221fd20fec5ef004607f42f780230e7649960b3835aa4c700641198318a4c31fd416d525f8e1e1c9a92ec7dd0fcf224c3f3525b8de21a1292cc61124af072c92b41e38396078a92bc04103c5495617582ef16f9494e92487b0a4a30fa40248613080d493e1f480490c261022926c1c703cd492e0e5860703b9492644887e4a48f14bc1ad5245a3fe06a2437c67d018221bc3dbc8450f6d490e2aa92418b3e143291fc7b5247b221c405523b8e1e0c6291cc09b04a6030291bc1cb03b548d60e580490c26077a3eac8870fa948ce33380af047948c60a0870f06ee0c62917c6110e1e0c6400581e2a45b1ec406048598f4621642e7522b8fca2244434468d8b36154c2e246898d12174c34641e98392013c0f452298f7a489e45287c4a4471874322521f8e1e1caa521ca432446487c25c84a314b1290e913921f148e129c5215227a44e342c2548d0ea44f130425a8d04a44b07440c181870631488e26384bb095e349a910c4b90c6646c290fca4d14a612b4520521d809a18640f44bcf97b61c745e7521b815e163290cc6030e49485e17e80cf026d205e4408816a42b16a42ac84d90b89193e536863314ed038607092108c9b193c2e8864ca42716a427785530a8548460c081baa41f16ac8f7471181420294388520d8cbe1ada388c5430b1a1c442f7874f0e79482e1c692098eaa1d4c2f744538316008a226c4530a561132903c3e90a0e183c20552058396184c0f1465f8cc2197c2c6520388ba163432f849ea40315740ba51ff8306061401151fd8aba05da8fdc84923f3226441951f7913221228fac45708e947ce22f849e8437072c0e6821aa3e316a426591ef882212728f6c4110b52132c24c51eb8ea21e1a8f4c5ad0e721d443c591e7857a0e2a8f2c7510e2a0c621c3c5a702fa1d2c0da81798ed21f3442888ac82df05e4297816e86f70dec056823c870b0e1c2c58384a3c7185c32a8696a3c3180c32251df831a06f28eec089089d476e2d085470b1e16da8ecc1810379475e05080a50b19398e01a802d1cc547562f385d323a701140f151d183920d8c11251cf82820c5a8e6c1c503a9) (ReplayFast.packedGroup 6 0x22162d593229103168498f41d58bfe075243bc5f3251d21ce0e7929690d7071c95343fb8bf20fea433c01b24c521460e49270836b169c0da41e5838e07922ddc5a10b75089e0e48226844707241114229839208a2112c1c9044908ae0e4822a87ef0f9c1fb43f987ce0fe2243c5a3090d13fe27584fe89f713ac27d45b98b4216e23b4c5a50ed106e62d381b88363169c0d841b78b4e06da3b5c5a50ed51d9e2d287668edf16943b7448d8b461232245c5a3091512162d184848913168c244456f90a215ba40cc85110311eae44387aa9083224c4204809912620223e9c8930fa5216e449886a9043220441047f391021fca3e0c8810f8120ee447883a90af223c446483d913220f240ec89910391fc644c87f08e132294384483f914a20fa3fdc8a50ff5200e4018876908b200c433480f9006203a3ddc8450f751eb642287ac8b9f22442e74855912221ca384c8850e11173e42a85ce9087216c2e7484190ae173a2b7c8430add20fe41f856e907b21042b74525907a149241dc83b0a494e663988b7d8e9605f45be41eb838e07aa2d9c5a10b654e5e30187268367169c0d945b58b4216d29cac01906314cde0c0815903791db62d2876ca5ff157499b51ef899a47ba95cc1d125fd4a4627792b88c4f189c94845fd806617f2954c1c9255103862d780e0a42316bc90853938c22487a91dc1d1247547ae2d691eaa3e716ac8f951e583a24792201c3e9080510261f484088e2f13cc38b437b839e0dea0a2c4f50289077e0e581de83ff07340ff45c98b5217222e3c5a90b8d17162d485c48b8716a42e1450f89de143a285c4ef0a15118e1f68462880b0fa4202440787d2101a24cc5ab0931172e2d485ca88370fac20d423d839e08f224dc5ab0935125e2d58496893b16ac24e449f8b56127a3c5c5ad0f151e0e2d687828f0f16b43c3431983a20c6218dc1d106350c5e0e8831686270744189431583a20c528e7c1d1239d07062d781c0837716bc0dd41bd8b5e06f23c2c5ad0f091e262d68788a6131ccc98452ad839e4ab2919c1cf24654e4606580c5271f008c970815702e14c062ce9300a71b16742d4855909ae17129c5c14703454e260c081650792070e2d781c2a64f16bc99351d98b5e47629c3c4130a854e162d780e1018a0474011815f24214e0e25e866f23754e0620884cf08a14dfe0098152a6fb06341e181bf8b5e06fa981c5ad079a4c0a9bdc1f90c554de601b808aa6ef177432353758b3e032c0a881a2a6e7167c0d281a702a2052c9b8c0c500454dbe2d584110a85036e2d780da90db0fbc225480b90da202a9b6c89f10472144411536b900a227a968c40f23ea10ac968881ca58b16b43a892c4a6d34b4c214536782b2477a2dbc5a10b6d4d9626d808502e214fc228535791161d0a9a8c14702e520564478814a6871a3c164533782b202140b851ef8d5247ba451c8a50b4a228c3b452f98b5a4be2988c4f50a854c062d49336a58f153c3a583a5258d4ace2d783cd25654bae0598478a5cb209c40851ef8b5e03e48f744fd89d613f296cc3f123514ad6207842ca3d30fc42144b87897a301a5c2c5ad26ad20e62089310900b214441c47c3900a1f0a413c8a5104d2e0e30e86b696ff4ba443c487f910221fa44bc4cd241d0d561aa889696f70f040c691e916f52df61d281798b4a05e25bdc5af02ca06340e14b798a7e14f41ab4a7d8e7216b41e08a7c96271d1c38f92c094fb4ad43a888330f15222622a858c90671a9c3cf47cd8b42164c3a392ea8f8b2de45be88330b5216745c2871f25b21f145c387910e721e142e3906b0e9a154c39447c5a5b22df453e839b16f62e143a4871f16f24bcc589817d071e169c4198731074a1f143b49045114a22b43c983d9111222544288b83201e1d743e686c90366145c3a14a7d90662df45bf8b7b170a29f45c38791072640e253eca7d16fe2dec5c28b7d16f24bcc58983a5072640aa53ecb8516fe2dec5be8b7925e62c4c419859d076a4b945c387c502aa229453e88310ab605cc9809342a5cb2df45bc92f3162605f42d383a3076a06cc5c387cd0e621d2c42888ad0ed12dfe5be8b7925e62c4c2d388330b3a0ea40c39351034a2e1c0a38b8507be1e4c5c18b8116fe4b9453e4b818b2e2e029a8c3a90b521e4495a43559132222a1a9c3530a820d525c0c7470e6213ac2a5871d26a120ce5c085a10a9e20cc5bd8b850b2616dc9b1c8491132225c9b0c7490e3e4bc2990d3210e8505e60bc81b2a6bf053c9af52d996fa0ec45bc483394fa2df45c0854f0b422e142c985b710922264419839b16f20ea496c935d0b3e0c345bf872909d61c7481b833309fd4b665be839b030e069496c8b80a6bf05742ab81728f8b1d2c3e2535d8aea15dc1c4535b89d61c7427f43bf8b5e0efa9acc0e302714d5e1e092b4a687051c0a79342a68f05749a35355810a47f29a9c5a90f264cda9a8c4ff106620e444c88511116229c44f87430ece1aec3ad534fa3fe068a9a6d1f911154d2e03d806f00454b3639892cca58316842a785932581490e27792428237046c169934987720f6a9a3c55d02e51ff644c87fca68b00dc069534396fe13ac2a5859709fd4bd62ce81810b5e05642ad91d92422171c1ea81a725ea06929a0c59f25c91aae355933ca67f0ee482252d9828e153c9728b7f09d6163c8ed872125b1)) (q (ReplayFast.packedGroup 6 0x1e22a4ad30b0f05524e38e8c10a923183492b548f85ce52360f68216a8b718ec32085eea7af07bc10a52f18e924bc2421c843101a0fda9e3c2b1092d3d7e3a8838898231d1c398875b0e861aec3b34c0f85ce1f12605c0d728b61222604c2390715301e06b8112980b0ed4985878497c7203c3ec4a998c16101a450ca991142053c5f1418b831603bc0dd4b1f8c66154439885a508ae103c3488485105620b441d88ab0ace1d9a506c7cf0a3a06c220dc41b0a85228654c88a1163e4f5c99b48a19822301c6058f5f028e165454c88a10ab616742e287230942283460484cb09a2301460785490cde13fc9e388350ad2226c3ad4a0d8e46165450694558a9613faa16c74728aa480e44a875a941b115c54c88a10ab616742e284a11062209c901866f181e137426b8a0d180a4f4606b93dca40720d444d883710422a64450855b0b3a171425084790ec602cc1c7839327a2069a7afcc111816301c2ca8a991142156c2ce942d0b8a02cc7af85130a923014265920318113d7e54c88a10ab616742e284a1182250b40598c0b0e46301c2ca8f5f1812132c2688c05181e0fc433793c389f64f0c23d4f5f953222842ad859d0b8a1284608942d0166302c39181ad180e11f4394948507e2301490a84d7141a303c34480d70cde3d7c04f80d3000e03eaa42c59523ea4f0c27d520388ae1284450921509ae283460780d70cde121c9018478a8bf208c456534d89f64d343a153af8e9220fa41dc815107610b40aa948497c72a64450855b17c53036a2f81b097eb213c2db4b878e1a1c9a450ca99170e155c0a7859f114205bc493d28f124b053c2ab93ae91432e1c54c859f0aae053c28687190a1630346088593124a249c1ff8c0702de05cca3c806500ee10fc21a853b02b228348ff9445163e12fc9a081a30e8a0e3c3af8bf50f862282a45c7510f155226a1c81a8a90f14f4228548580ca05daa41c15d02ed52062088496a8ff01d40ad8170a8fb15a423c547b90ae20549b2541d8cde50742395479810a05baa3bc6a50f0551d622b883ea8e7010c20254718a8205caa37c0d7036951b6207931ea783163c2a384b707e24f02a32c0ed01e6008a5c3cb87180a3034605858f0a8e304460384b707e216d442491f928c951ae3548884a8d3020c0b740db82b2036c07092e0a8cf020c0bb54658e4613ea369c48b020a1b4a97dc1b101aa041497d849ea7b3205442b93d8a8c7190c26d8303089a087c02394578c26102a94bc15924212fd650680b301a6044c052809f252d2e1e54c8c0d170e2fd404487c497c72f8c0ae8172a8a315040bb544d905a21325fac7c50c86302c2c7854718222fd4a2691f91092515ca28546182b205daa28cc0718162a642ae8451082230242529450a8bf1484243529781ae4a5aa2bc4a10b692fd60b78a98970f302c6068c0f170e2834264858f0a8e30442da8849103a47e496d944d180e19bca2b87630eb60e3c2b4874908f22fd40598187034151760ad938ea8b715ac0d8545988221392a2bc7231821515697488270e8e1a443b3851f0915514e347878a970f303c54c8085170e3044a28c54715324e94a27c14702dd51360a3935aa897015c10b544987de1c642845447879a06f2a22c4ef0a16068ca21c04327fd50562069414a88320b4455876ca87f00e40d152d587e2165496a84fca87b035c1c3543b8d6a1e72a1cc043080d50de38a91cea86b13eca19d36b0eb54e2e059938aa7eb4fd445554318d52125aa17c48526721d9aa16c1a30356061c1d0542b81ea4842a14c09f01a5509e2ce81a6a84b15040de53e3899a4f8aa11c5590b8950860b283c90379507e23c941d8ad21d6aa0dc047034550660fa873b0c55505e39c83cd0f155056032844ea827014c04654118e8e50263989408a81f1d443c2540da3f21c8427d540b8e8e1d9aa04c6910ecd501e06a8112a80b15ac23a54038ad21d9aa00c23707154ffe8eb80d2a7fb1ce41e58784a4e3154c93853fb8bde4fe622e869b092d4fde42d8860a7eb20b424453f38e8e4fc63988766a7df00e404653ed8d6a126a217c42f27d74b4c27d53e9806e034c008808ca7cf1d2c9f2c7310ed14f8e2088498a7c30fc49e453df8e621f329eec40f090d21064208860a7b700f420253d98e3a18cc99053d787922f8a9eac6090d094f4e2ce9214a4c7059c93153d1830e2fd29e7c0eb09354f360758138a7971d1c3ad53c98b1e1c748ed91fba3f613ea9e3c3f109fa4f1623993c3904220da9d3c58f274d4f0627e91f9109216d29b4c59507e24da427e53bf8c0647849dec5dd0e4d4eee06581aaa69f16749a753b982be008a9dbc3a3276b1cc49d9c7470ed14ec633786d0a75f167c285850d0e5f183c20347298e5e175439453ad8b3a17129d5c56b090d4ea62fb91cca74f16d442491f9259d4e962c7871d0b6a47ec27f53a38e721e129d0c605080d4e7e0f682cea73b07b41ad526583e649929b2d3650e854e6e0f6821ca40b012490253658a3e10a2991d227108e16ea98fc45709094b3e39084fea58f011c20352a783da0d4a94bc49918114a3e01c803d0a1549e60b3927380b2150a938c59b0b85498e0b08022a407209c40d471180361c42452c1c924e522662ae9364912705f496348918b1e4b3a447c25324f122362d59202910f01049024387874a0e1a41cc4cd1071) (q (ReplayFast.packedGroup 6 0x51740b855f99dda42041329118888b00f43028445080d416e83090190d92416aafbc2772b8543960a7850a87c30c141f0509b883a1912842d085223e422c1308ef8a10b421485182571e1d421612a825b1db541de83b90f72136090488b5077a10a090c12a9076a10b421412490e4abeb00e404855e7abce41f4774826121f5579eaf3824f04923b6aaf3d5e7214557ce0a0831aabe33b2c1308fe2abc757c4af18ee5049a3b4aaf1c2532bc557c6784909d049643e2af7d5ef049e098483c55ef9dce092476b491d8dae4ac248bc62d002e003c1f4891d0116113c3198916a2cb18340ef510186ce440287ed0fd06d20d8487b50fda2ca0d9c87e55ed8f86214aaf5c2e1052957a61708292abcf3c3c12590faabcb3ad41248eb0abc7099483955e1808248da844d07b2172091c84455df9db242e412f908897230cac1968fc5172219cc5c655dda1163b6c12f90baabb70c847e455d986d24022aebc31f1fc55756919866306f61632ae9c07f00ea008aae8c2e707c5573e18f8fd4ab9b083491b5071a0e25734126824b1df5573684782531da141c6877907104ca3b8aae5d5cb2b9a443c120908eab9b091c126907eab9743bc86f825920e15726ae4909306763e0aae4c339066e3e928add1610e82456aae3d5c71da2090477555c78496091483f55c59dc6437c12b9070ab8718340ee55c18b36154c2e355bf8eca53faadec71f159556eeadd84bf09922bcaaddc9e3097a276aadcc761071e5622adbc54f0b6d56d63c387890e6e4c2aad9c52f2b630edc8ec55af8b2216d207ac591097a16d2077c0f501de008aad6c1051e7d21064208634ab57011428755a9808a012428555a78b3e1422a7bd4f7109156962cf9538ab4718e43518702ab43164c2da559f830e069aa24c599289156762b48484a8931d1c33785530b361a3425084572822229c40e92db08e651243ad545f88ae1a4423c945f0ecd5426387929aa64b557ca8491d9030206fc0a881632649566e393860f0a1556662ba85770715565e35387890f0e14b439b85750a161434307930aab2b117c01155938cb6118aac8c55508a1563e01f80430a154eee2cf815127755636038958b81c604c2ac4c181034d50de1c594370709561e3008218a6e747fc9b94453aabe07040df816308a5561699e8788ab0703740718022aa13167c8ec955f030214bc0b181bf0346142c04f8043004501f603e8071004506ae0209508834306842bb81aaab031d243af54c589825312abfc6712afb0b5480b46ab8f0a1aac3c3557b89ca415aabcd205043155de3ad80b728f9530e23c847b08b2530c1fc5385826e04e40659384aaeb18d4ab9c8450fb155c63a588a2aadf06340df556d8a5e14fc227556b8bee473494e81eaaad3557c18955678bc61caaa92c0872a4954deab3953706560c9c7e955679eda407c19e8fd0aacb1c8c448537181964dc2ab1c4db027555860af931caabf057c8ec555d83020692aadc25704ca3e6aaacc63500d6555e3d68864aaab1254272555388ae1222aa8c22d0709553e0c78316a773058c9dc554d81ce06faaa5c689239555262a5855115c54c3e3c8930eaa8f0edc07381c0a61f551c2e3852d0a5e4c3aaa3c5770aea0eeca1283bb0f09551635386fcaa871c748354525902e1492aa0c63320bd53b61cc94ecaa7f19bc3a48760aa7b03e40df553b83060692a9cc187073606929e1c59507e24f0aa9bcf6f064a3d92a9ac0cf053954ce38f874907264b02a98c71f2a5f1ca4835552d820a3cf296bd2d709fd54ae11e82bd0e9e1e2a3eac7d50f6954a641a889b25e1549e33b8760aa4b190c26d844caa471cc4648551daa3a5494a9190e104c23b82a92c24104ae095477255238492092c776551daa3a4204767824f20dd5476a8e8ecd04b641caa90c24104b2095487c551f8492093488c551d848a090c769537f800e4dfaa8dc0452a3318440f15517801200640a95515a3aa08f2a88c54f2a21544e023840aaa23152c57f550f8b2a13fa30fc6210c3e150aa86c6b70595542e2c784fea9f3184439554f7903a11e2a78c24904aa43aa98cd4f129ee4c648a854f786520cb485154f1a17a53c48c654f3a9e653e2451c8a30b6953cea79832929ed5426306828f03c553e681b94f9204d541e0a0815289fb0fc427e5505a6d64af2a81c7311909540642785b4a9ff1cc455e54fd8e62322aa7dc3f1290953e61928fe0a9ef0cfc7e854f3a9e6407aa7ac4d10b9153ce1968fd2a9e30c948b054ef8b3a171aa76c3ab29d708b41c554e9845a0e32a73c2f3053908d611a85eea9cb00fc0a954e38ab2171aa70c7210e3e2c0aa6fc2d929bb1f9c3fb54db9d2638b40858f30a9b302240ae91fca9af061c7af54d587fe054494854d3a96a1122a68c7a50cf548ae33d922b044d533e1f88f1a9147228c42354cd91262a5aa65c00901194e6e173939aa99302a401154c781f2127aa62c66f08f1530e2e78806a503197494054c189a21aa438154bf8e7252aaa5ec6a70f0d52ee2b985c2a9730c841b7537980ae4de2a5bc0190016034aa5ac03d081552ce1f6858ca963476c960884923f20ccc27f54af86020f72a56c78f29571a9c3c454a98d4e47aaa53c89317c152961cd94a385de0eac1ee54a18b1e16d2a4fc6a5092d52762958496a9371a943c454998e464bc2a4bc3b90d6a) (ReplayFast.packedGroup 6 0x4c404384de92430bb48ad491f923e0cd4490553585f254d2490d185067242723b1c2ed0ec60f941f1839b076224824e0c52d06b124863b1891907d243942f485d70e5a27044904919873e5a5a3b1c3e921ca17a42eb872d12320e7c17c80cf07b606841d5876292330fa487285e90bae1cb448c946905fe1d8c8cfc39b22b70eac1ed491987d243942eb800f03c6179434585e90e5a26f448c830507b2247c5c8d6c1128226ac33989c8923f42e419891849233175c00781e30bca1a2c2f48021003a1f1448f8919072e19dc8c2913d21720e6c18f8241047a0c6487749c187d243942f485d70e5a1d8ca3496990bbe192c010831922b60fa487285e90bae1cb4aed89bd8e421c7c4df49218ec6175c00781e328d217a4010831907d24394ae485e50bae1a2c4a7895912422e4439196c12171248e0ca81932bc51d8e491814707d243943b189bf12e20e44b344763828e0fa48728397137a25a42a5919f0e4613fc41a889b0ec619dc4b249bd828e0fa48729669137e26f42cc89a2937b0fa48729361112a227c974884f2d0a26ec2ce855b1bae171426993530f2226c44de941113815a161f490e50a9e16d42509691132e12dc4d156698a96467cb4287492cd1467e2c78597233e2712b42c54b25ae59a639084ff23f221248cf89c52d0a1284b48899b278226aa8cfc59d1bae26ac9a992150f22467c4e452d78e464b5aa94d501113d51562c785470e4654a427f4923828e0fa48729669071e0e7c49a892312821d2439185970ebe227c4029454acd35b1c176800f0bae078c93e9669019e020c1f2813b0dde5b262f285d70d055b1e2f48021063253cab34c00f0bae0be4067839f05320a7493e80832cd20f6ab62c5990eb61d8c2b4838f08f25b0e05981a0ad835b04337867712795b064d4867112593d7e1cd8187075e3d7ab5fc71d23955af616a9118ad77229cb5cd2db0eb5517e253945ea1cb167c87256b787460f6ab5ac5530b361422b59c3ed07d6134c0758498a34f0fa41f585df0bae156426c84490896021c323519f939a0fa42f285df0bae19144cd84b907e218cc8cf84d3136e1adc34891a6ad6357bcaf156af87720f8ab56c3e90bd2175c2ab96ab8e4e1422b54c7570b195a9e38e9432ac034d8cb0053a78e961d1c4b851b3a36244ac35f91b29333153c4de89a9274e4f04250969113315a962a793a6ad471cc4ab856a1ab925a7e18f8f8aad3b08340ef569b8b160692b4cc4db2d211da61f483eb0aba113a0d9c3a50ed2148c0d9569785f20f92b4ac1d32bc6098caf7437f86fe16328eec55d07d20fac32191dcad2716b427883eb213f1ce484f546f874a51ba872c55721c953de2c884a508ae53dca50569187d20fac042855d089518f62ae863cad1f136c045568d841e59b28a6c59f0a15427e0ae8542a123424418f831d213d4246848833122995a2e4bd83f1130526764d6899d07e22702439c0a310e55a2606f845f09315a1e26985c8ad0b151c2da54338b2e50cc27f53b189824ec2b41c68f0c5a1bf2b40c59b0a1559fe0f683bd06b54e962838408a6470b54991475d8eba15843b153238ce21b426ebc59d2c41373e2a793a49b9b153c9914dbd874a2f826d8cdcd1b7a373c12a8db09b7b090c6de4dcd9bae36d41248dccacfb0eac9564c3d987a3102b3dc0070022034ab3cc0431bef182c2054ddd8976334a351cdcb1bee09546ee469d8d461a742f74c3d98561a4461e56778b5616a4272567583a2073c1c656738cd217ba90ec1c72439597eb2f8388a6f304a49bc5671839e08f42f280229b7b09046de516580824592b37cd8f1b2e09046c9566d8c0e59ae02081de9ba3363c6d582591b2d35d66e8824b1ae959a615c8130accf095c3e256658b5a16a43cc56638c0e0844b30c03b03bd597e150838ca9bb0914a6e457f8afe15f4a75565d8c464ac637492b0acb7177c0fd8022acb3015c02982caacaf16b42d78c5f9662317c1d28c42911f17e444756558ca6089ab29c58f1125594601c808eac9f012c035564d8d860b62b25c59311251f563ea80b8a9d315fc2be85ad0b5e53a41e856498166069ab23c7b7017159165ca85ad0b5e2c54b21c3a5176159060269630ac7f01340f5563b8b5616bc04f963aac7b1954113563b823a1ecab1cc6c32c6f185c31a5635809e58c2b19c2fb0f2958c630d81eaac5f027c07d562d809e58ae30c81eaac53211ca50c5472941589e974876aac4b2eac5d384a51749588e0f58635108a1f8a3d9c05301f50b5e3d982d6a5434a8411356218ab6171ab0fc333066e428205dc03107ee48fc05d561d80564732b0dc60d04ee1a2aabac6172ae9537604d94dcaaeb17dcaba802f2399586621f9250a9bb195416d87b3a9ba089a05ec2db0f6602f2b0bc09b044d58561db954cac27033c0d0532381ae12cc99181b4ac23103c2558486ac1f156c0b9560d85da0f6ab05c337064241fab04c3370642423a682c4bd0962130c68256078cae1a0ab02cf7d066e3f8a603c05502d657d2350c6a1082e125a44cc4a9180d18f6042889902e218f429f840b08954f0e2a493c2ac07153425585b4ac031534ad043b382ca0ecc0e055ff8aa218cca3d55fd89621a4428987670a2a147c2da944d0909144e45588ad105a213c24285130b6957ee0a7859f0aae142c286860f26ea068c0628407010a)))) (q (q (ReplayFast.packedGroup 6 0x5742d385990e72296c1cd839f2e9e225444f884f100a56bc25b84bf094a284c9aa8ca91a2a05f43a484eb09f6119441f4a138d1216645238a1314b2157433b8e1526dd296e39c815d076a0d6c95f83db10da05248f2945c948f13a4bb48a5b23f6291abb4c4bf20a921b639c83b502ba06840b781730aba5d8a08dc11b0f2a321c2cc854f10da5d94a9857678c16544abb2c14f2eca06824ccc71f20d5046e64385990a9e046c436d74f113e213cad784a1097e1294511886d028e05240a7814d13321c7cbb7486d8a9e5d3c44f884f2b5e1294250880510da4bbe8728c7d8b3e155cb7096ad0c1e1c9c2f592ef2bf521b62a785990e3e3204bb48c7d09f61574042841110d9046e2a7859902365dac0a38149029e05344cc97670e3e56bc25084a52edd5dc62ae80852dee14fc8fe576faed231f4bb784112d115dbe4a9976918fa4d2c2ae976d88225bdabb5c1a102de04a49a45769990247ec634411b8a9e166408d8147029e5d9cad784bf14455d9e42491f926b63202bb2d0e50b3e155cb7096ad2682010c30789250e4e5b9c2f591fe823716642a785b710a61f0c0d080b3144605bc032811aaec700dc1ed835b0252081c02b808e88cf4b6c8fc85990a961c7427d846727d547ee25b83f123f616d208dc4bf02355d86b7391feaebf10449b7968924c55d76308872693c7278c583575b8936127c20884e893c7347c4f18ab8aeb30e6cba78ac92eab22541d29753a5d24ed2addc2e7151d47862c6865f23c1486e2d6875124360e2a4f1c5990a9e16dc42492db2e9e1c7c9b08ac907525d544f195bb2ea655dc3ca8aa52eaf0b841ee5755ae762a3aba9c5990a9e16dc42492db26c22b2438f89e32b7655dcb8f8aa4aea319dc1cb9186ae9f0e3c1cd839f2e9e2ffc38f86770eb95d3e2cc9360a3c31ad423147098b32153c2db84eb0e121c74ba741f583ea4782ba7c84925b6211c2d3859902fa1d2441f846788ce1d6aabbd2db103a166433b95769a3f2c34646935f1a9205746a7854f0b2216dc42491f90e42543c27d814707e205cc2ae8d1eae9b2e1c393830d07115d2e928850eae931284b7b5747896e291aba2c7192e87155cb70574187625832b9fc4152ded5cf60e78239046e07f2ab8c3a52ae15cee17f9330ae7307cc10e5737896e12ec52f57358a5a14bcb3f5733829e24949478170a8fb061c067839d034d4b7e2ac84cb25bd15862b0947c8a175c7c39c83cb0f160b241679733045e03dcb98850d0a16183c5c357338e720f2c3c582c9059e1d3411780fb0026059c18c835cae63052c0a88022ae5f1c7c337875cae5b130405b867308f61b54441c82311054d362a8859507e21c849a6572b8e6216643a397298e3e19bcb93c74306ab0d543ad56d788ae103cb6b5725839e4d3c0518022ae4718e431f930aa9cb0694a7281a6ae43421c9e490e6ae3f0f143a8950cae3b1c7c3908cf4858f0b1c16681ef03e247fc906550d830e0e74a7551538bc2073c2f3950ca297061406481a6a1ff452c87f915306ce459a8a5d14b21f20d84877514b86d20d8c8a5571b847a174c0f1571987d613c42a157178ce61b42066c0c7019a008aa2ec2ab054e1e2a874c52f28b9422684490e904b2090488350e9a27a093487457159dee13e475157138ba6176c325571182ae0512b87c5270a6a05caa38c52d28e15c360ad8062ae1317642f095132e115c2e2ba858b03455c26323956cae0f1ba40d5821eae0b0bc426a93ccae07061422f80b0ae033aac74f82591d455bfe0e881cd06b15bf629984f306320d624e0c15d138205dab7dc2f1026e1b8c1664f99a226447427c8f98adf3105403156f788a2112cb7ac60508155b962cf85572dc95bce01b808ea58b0f149628833291510d6945855d21ca053c21a817094af130425e84a714ad5bc62e385c509ae1e5a9f5c4eb0b2a20f2214c5510b320fc438e93eb08514b5625c863325a95bbe3549480addb1cc4348876d2672554a9d7c17d275d519e0ae9466ad4f152cb5356eb87961ce40ae939cadd303c48f948f591ea23dc01156e782b601dc0b856e5a1ca053cb70860f0346563c20356e3846e08b406956e1829e4902ab3c5d32acd5b7e2cc854f0b6a2124b6ed2db103a1c746e781472d895b6e25b8a6d094212f42528a7714e203acb6cc6a9241d5b5e398874b0d2250bab6ac4a708ae19bc3198810a8f71ce43998316a8a7156426585c4903f19bc33b8b2a902315442cc871d07e251ec40f8472890b103c22b84eb0b2a0fc42148811104e20fc242874528a55b4e26996d30a561712b69c0eb0d6a1272b68c4d30b8a14ac29784990b1206ea27ec59509f95a1e0b1813d00455636174958cacb70fbcb5a553f8b3254faa95c0a92a554f862a693e0a5ab152496a53698a924da2b0fc1cd2cb5585e1229616ac371974b0d551f8676587a9e4c2412a3d1c262a393c889db13b438455cd8b3a5a1a9d2c60f27494de61039378923b187448e54478076573241cc165288d07562d68838838b07140ea43fb80620fea918c1d124615b3e2d28b80ad9b056498e56818aa65a02b65c15d2c1d565624e849b08325652b63c5b30986213443f86d4ad571e3c1ee528b89de4a2ab4bc3e90bd2175c2cf96aaad0b115cb0855fd8e9657f2b34c2f92cd155360c0954cac2b0604b0a5669873e033c14c55db826e) (q (ReplayFast.packedGroup 6 0x2a162cf925103b20fd428749dfa896087a4ecc71f0a9e16444ec84bf0b6a211c42492e925b655dc9b08a9b15820bec1d4973315d61cc43a387670d1e08b454288e583da0b22452c39f2c2518c631888a50a9e164438f88e5096e296c2da8849103a4b6c9b096c5158a19dc1cd961315412396182859115c63454575975515820e6c0d08d01019e2a6a318c631114b2ba452d8b028c631ca438f854f0b2216dc423884910964b6c42b936125ee5ccc64384b714b623944ef8b052aee1cc43a392bd15421d0c3ad831d066618bc318822d09da22947c94c8795d6321c57152f7958a4f8456052778a9e164455784b70b6a212496d8a5b156a167ca9c973694b7153c2c88a5a94e30cf47f141af873e54d208dc11b14ce29e42b48a7b119e153c2c8871f14e229cc277859f29aa1554921929107fa1c9c93b84db2a7216840d78a68a4ef16444e783f5097e29a42da8c05a3ee4bc2538c59114e212fcb6d89ce94e31c7c2a785b51b9e2124471d2db06664af22b4c54f0b220ed43c787392e661e2453c8a690d4a1c7c0d7d2f111c629c208dc1af09b6046c2b484ef29aa155492192912b4a0fa41fe9277180a153c2c88acb0e4e2c441d2874b0b421cc445184a515f530161da878f0e721e2460288ed25ed49de38c859124ed4bfe28c848691c7227c25295008b431cd42f5975e8ad3323c97f856916221cc42a785910b422b2c58194e102fa0e943a594bf1146229c8fc88e327d515a63b28568a5ff0c142a785911a2a1c7c97f9755158a5da41c792bd113e201454084fb07de5492bb4c1a1019e5da2baac71f2eaa4bc2ba9d75311295da63a385a11a022a5c0be9768a5ff16442d08acd160a4bfc8bd5769874a5b6623388a7276951de3c783e2991f0c14998411b835e046c92192912b4a0ff455d8aab0e32153c2c892f10e4e2e1c44a889f0e164ba442795af094a2acc6478abd27970e94a5f4c8f8f1e51da08dcabb0a9e16442d0871f02362ad4bb48aaa82370c141cd811b0342033c55a8abd1a022a520d7c591191e06bc921929107d20ff41fa93cb15961c9c4498c0516214f2e38c92778e4e1c3c60291898a9e16dc423884925d24b6c8bd8893276a0e8c1a981ed150145ee9788acc980b1cd42f585dd0f1e30121fac39b030e0ea4ba641af991e06bc1fa88418b2215a44498aca8d271334b6c45699a2a2c421fac54f0b220e6c1d497330e522c0c4f28b110e4212fc2da96a51092214c19991f90f862a448bd918d09f60c0426686e30dde0fd488e8afb231246149e5869304be49da0d7c1af071e0e6c1cf871f0a9e16442db92c1109215a43a4881d13aa2a5c25f8a12835f06bc4205769a5e24bfe0be874909d6225444f883f109e2bf640295af11c7119427d48418a9e16442db884925b64d845628c871a2a4bfa0d7c72907525ccc38f841d0a9e16442db88471092212c97492db10ae06bc3988747257a321c3a1875b0ece2394471831d0cda19d430b84ed108106be2c8854f0b6e212496d91f9108e209c913871f13ce2c1425f935b2ed2148419991690ebe45ec0d78569099a121c57e57698e3e0ccc3af917b0ada13340d880d715f95cce3c78b84991f153c2c885b710924b6c647924325220ff4b99839b2e6f2aec9b08aaaae67167c277854f0b6e212496d884725d22aec9b08727170e2aac38781872d0e0e249db8abc991f2ad44e98abb097e16442a785b710924dec3848c8f152a2aac3c783af073e0bec1ee56ab876a5aaaa03c749280d565e3c79596addf19fc2f752478a5a491aa25d44b01195a1e2d6878f075e1d448f5921b0b1a1a643528462aa4f1e3c1d783dea5974ed43a392cb280d52fe9f293b50e962b2aa58c3a527cd51661d883daa80f0e54a9353cb8c8607b49cd82cf00ca501a9bdc71d2aed4bfe5668709162134561da878f297d34062c88ca9112a4ba4b5b93b499531c7433b93ca991f2af455d8c878e3a32a2634c6772dbd288e1d7940e942719dc05b847893131334b774953aaee274a08dc78f075e0f7206dc11b1a2a254c4c48cf91316288c0a3814f01b633cc5098a3a9447164499b8a231a02316a511c4b7097e335497f8a3a92ab1d2c25f88a292a7056498696cd25e64cdc1d18c8712a625546258c8f0b22153c398874b114612dc25f8c691446347e06d92fe9a030efc6808c9c9a2b046c2098ad899d712946754d018a9e0e8c1e696a31a01296e39091fa948f06048ec81bf013e5a1a209d2f31571046e08d841319fd10d622794590899104e523811b19f2153c2c88b4d0f3e296c62d815d082633548fd8cf30b3e155cb99441394b616442ae84351a02345467990e52dc2183c3a387310a9e262c4c485b72582224c423884b071e32749748857030e1d9c3a192e30d1e18b439d841326f5345652d8ca98e8e153c2c894b0886b05742d68739086a2e1464e870919e52f563a388a294b71c7452d855719e5296e38c871d2dc233ca523c11b15b1278e296940e8237347c2cc89e302362dc42a78b3902ba4d7c5b5871d23f62d642ae935502e627cc0a38a13897e5a9208dc599023605749af871f1426350c2a58a4726aa346c1f884fb106a226c9b08cc12e762f52523ca1302364d7c38f8729148e1e545ea94d909d2346cb9b91be948f284c08d96eb17a9284e08d935f14261e54a984a138a9e046c9af871f0e52) (ReplayFast.packedGroup 6 0x4d8c83254ff97da0b545104b0b87462c2c1da8ab6a4071d245fa920296172c2c44a875b0e921d1c6624b0ba5d24ed458554e787ca06849d79064a8c75aec9da53af85121a229b1c59f09de344c86286830e4e196c32c92412486143c29492510b1a489498c52ef863254da647cc67191e1e52945d28b17f94a462d69233014616343a7823ca5170b5451651898e1e5d72862c6090c16143a689c5d50bc61a0a680c2e107b5323e2cf87f3034a162cad281ad023631ec2cc8ac713c24d8455b889d076a1ce443f83db0f160b4c34793b08fe706b408d866f18ce0e7c344906518ce0e7c344839b071e06b408d866f18f616641ec97371546278444e82d5016e1fcc7cd833704d131ee633859918f6154cae0868d262a5a049e987910942134c38c83ef0c1e101c9dd838f191e19bc3ae889f1136208caff847308ae2b82647d759161d31ee63388a50d1206b408d866f20ca31ec921929107fa1c9c38585eb07d2535463387950b5a323c9b984152516059c55b4c8f98f6490c94883fd0e4e1c2c3878b8729aa22940f18c670f2a16b40d6811b0cde1a242cf953909de0f641ea878b2baa2a8cb0495cb063e3e2263dc59f2a72319c3ca81ad023619bc452859915ca5cdc31984b9113a21fc55b86cf0daa0ed4546868f05a60f6c39c878b0e9e5c2c0f692af0591319e0d686b90cea1e4cae0953097eb169c9d74b9d8a9615446894aaba5de2aac559c71f0b32169c62494e718fe05f43a4936109d6152c44a889f107e201463d84fb07e2319a555d4691a2a29fe5ec9707173919d606d811b14ea19d453c4a69882a11424a9d1ff034d19d62a7859114ce254c64789cf097e16d442492db0e3e5abc33a8a6492a7153c2c88a6912a6273c25f93630b69254e2a7859126c2227c42796db2b5d235e25295ae8cdb021ca31462f8c1a078a08dc11b01b618bc3368abb0a9e16440a388d70736061c53f89d3097e16dc6e7884710922ad497484ef0b3e5a1c55e871f276a254c1d18a95045a50da53fc8d707c22af43a394ff0736153c2c8814711d20e8c9da88a3114e29fc25084b7094a47e45578ab326b65494321808708222ad4281845087c30e6c3c783af07c1235ea998aaa8cdb036c08d862f2e6a19b246ac8d50c7e18e497148d583da5b14680821690bb03ac90748598146034a420c3970f8919d617d93308cdb21042a7859117ea5d2c3b287310e8e16dc44988471092212c46a88d72b7a4ba496d8857258246243b3875b2d5e1d0c177831d0fca185c33a866d09da216442e8a810ff21f8c0f682d9249a4312ba5c54f0b2216dc42492db2e6e0becb55871f22f52fd62a78591073e5cdc5fa889eae7b03ac09b57378e3e4d84b578a96ae670c14a3b462f81b62adc3179733158e5cd61779330ae672c24b83c5992ea95b16b9a81ed0a120d4c10b830d0c265cf434e82c8ad5f19dc1cb875cab37184493e5597998a32e49da92c926b554063778136a9cf3124baa8c8aa8970e4ca2554bf8f1e5abaa57c59f279f490cba553438c121c927c9d0fb21d6095483e4e818832127a1fad243080e143a08dc11b07ea29d2571c59f0b190fd608d8ab707ea2c22474c30507b5239e22a898887eb036c1fa862f9a2a2c2a1fac71f0b3223a447380db0e621d1cbaa8ac70736061c1d48c8f13c24f3c546830107ea1ca457f862f0c862b8c5518e81063a0ccca19935b1f3a3f0433a866d10620b6497484ed0ff21d9c30b88589d031d1c95e889525d21d9c11681ed26852b8e1cb8677016e3ec48c28f0d0356547a317c5992eaa2b1c3a387310e3e2b949a683f10c5a18bc27d8831106a4ba444d876719524af43ad8331066619ac3368f9287eb0e6c1d494af0602323c9e781870b3e0fd40d48ae313c22b9425d80b30e8e1cc438f859915464fa41cb86772e0e4af4b938e81113e1094411847aa79f1544a8883f515c94aae26a86a9279d1686277855524864a44a6a85a12555512e1cb8bfca79716ac208928aa5970e9496552f783da08b41645277ab3649021fad24325220ff41fa4c878e3a4f0a63dc45508ae075463d4a858d5212724ecc0a9059d18c607b80228ad30ebc8f5411b8a9e164406d811b0c62299c53684b714b616d453988490b3e4b6c2b488a52a722994534940714f115a653c89cf0a9e164453684b70b6a212c42b884925b615a453d873114b629cc38f87472aee4d843a1875b257a2994534862d0cd60e3c53182fb150a087c4ef803729cd18c606d811b0a9e164493b86310b3e2764a9c8ae9096e16d442392e91596321c9e58b10990f23b447783b52b2d2b0614a80d293b3036c08d92770c62167c2a785910e3e2764a9c8ac1096e16d4424881d25b65b149b08677114a2a5a560c59115825d5468a8aea93b3036c08d871f24ee153c2c889d9096e16d4423884910964ba496d885726c2321c4ea9577152e2a041cf82fb2d5645ec39887cd0e8e1d0c1d1875b0ece18b4335868f03da4e6c37f82cf042e00ec04680f709c1321e2a7859101b6276425b85b51096215c42492db108e4ba438f86310736061c1d48c870e621d1c95e87430eb61d9c1cb8331066618b4317866b0cda3e4c17d92549f271a3c37f84e108fa1a5c42a87f505b23e747c08d018c225d32643c39b0b3e061c0d4973313ce55dc5548a9305f62b8e0688a8513be18fc1fa94390a1d))) (q (ReplayFast.packedGroup 6 0x1e4434684a107ba0b1c57286750d721a24633927f2d6a182c91086830cba19642c681932bd12b9633a866f0d720e3c1cd839f032a1d74344889f10462b94566906295cb19bc2cc858d08aa11e45728a81a8c60e9454054eda9da034a910c60b0cb61a0a163c2c724425702a9ac6890c160bcc8a58683080e179c21e843f2eb2008a910c7910cea19bc2cc8ab70746518c1d88abca4372b34977951b2b76069c0c2823d2d622aa255bc2e707b50b1e1ee95c10f2219d433786b907360e7c1ec83d50d12418c35c81950aa65a5c2d481510b3e13bc9778acd2a3616349198ab728a60b1a572c9e7016e2aa255bd3bf13bd0f76ae087910d1a16a40a8859f09de19d433786b927a6134c28283dd156e2b940c381a7025a456a572c6750cde13bc2cf81510b5257043c893d30d1a134c35c850507ba2adc57292ef2b362b34a9a95bb034e061411e96b10f892ade1cd839f032a06641ec9237156e2c2e89e8f252cce42e255bd2ef159a16342318011015657d409843dd8cea1ae40a8850527a657043c885532d2e1a340a5859f09de19bc2cc82ff07ba0f6c1d1946315ca4bbc55b818728fa069ca8d812b2b76087c3018b8695cb5ad4928891e956f0bfc9778acd156e546cadd81a7030a08f4a8e8aa8956f033ca9a914b0396563401145058d12319cbba96b487bb0bfcae0879102a219d433786b907360e7c0ca83d50d12418c35c868d09a6154cb4b85a90b3e13bc9778acd0b1a48cc163c463003602ac16342098fe619d433786b90b32082455b8a8d0a0a472c344839f05e62c2c1ee45058fe619d435c8c670cde4194104c7f30cea1ae43ca866f156e0ed45468209086a0f6c179975e886b0e7cbaf4209ae9e1fcc54686750d721e5455b8739076a05442cf84ef0cde481c282969715ca48841ed820906a60d6c0e887e50e1e489490d92628413081c1048434a4431ae45468795156e0ed41cd87e5254d2b9635c8c6709d22b949df9220ae9f1fcc54686750d721e5455b83b50cde0bfc1ed839f2e9e5d7e3449062ae9f1ae43ca8ab7076a2a3417f83db03320654b9d87390b5a05442cf84ef240e1414b4b87e506a60d5c0e692632e9e021cab68131272e02ac3a6858cae9f2a3455b8ae50cde1ae417f83db071e0e7c3ae951b113e226c0fa881910ae5b6603293218aa218cc25c9320ab5b197434152cb8c021914625c5db0d052f3e02281529593395c490d5ad203919d65648c4b035a19d4490839f17de4b2c3c883e505e62f3c83552cba5962b240d6867512420e7c5f7859d073e061c0d394e515720504b6c52cb835a19d4490839f2ed22fbe3c982fb07c924865648c4b035a19d40a3977b2ebe5d3c490879107be0ed41d78bee92431c7c0a38ac92ef606b433a8c4b2ebe5d3c2ce8bff030e069c01f8153035a19d40a38c4b15925decbaf974f0b3a2ffc0c381a7007e05044904bff8b322ffc38e8c3119764b2c6a5574f8d1216641cd974f0e3e227c5ff88050f224d6c8e5867718615dee62581ad0cea1e4c4cc57798e924b5abbac39f27a6101c928860b2a695dce33b8c3e98972b243944bef97de1d2462556d987524cc4137838499030b84a2c4b018a5a14bc1ab4921835a19d42ce8bff030e069c4908859071a1d14580492192422ffe2cc85a7191e320433b8c3f17fe05f4b6c4c81991e5a9c6a58cbb074a518a5f7cc812ee62fba0fac21503ea087a580cb01154a5dce33b96a6ad6319dcb58470d8e1a1d5ab62c1ef043156ee2ce85a90326475c2c680d309a6118a977c5d30bc61c9a633cd1325352b260d686752b821e4c5648ab92b764cc2564c1ad0cea57043c885990f262b22444c59d0b5202cc0c9888908f12b3638687570ba62e1a3f9cacd2d8a319c3f94a27944e0e9450c4c678b3a5dd40d28183034219bca9c8c672ee61c7c9779062aeef014c04552ef9a260a3c977577398ce5dcaa31c74728c55dd6633839f2ee71a2438f976f8cde418abb5c791076a4e8a3f9cacd0fe65daab6cc3a5187e5b64618576b8b3a54e463397692a631e44a9857698b322b22bafc54b16012e863a4874717415d660f7821cae9b0a0c3444b0b87522c2ab6dc35306b6058418c554b83ee0d6aa73d5992a712b360d6811b0cde1fcc6338acd2db6539c1cf871f2a955b6e3378c7b20c92b3663381ad023619bc3ca96c52db62b32ba5c2d522795b6e344839f03424ebc9a456c58fe61ca2b5dc0372d0f09bc42c560d8c1e4db6021840a98f7344c9a14b8f87360ebcb064acd8e3e418a3f9cc7b0fe6154c98a96810c1e1a3425095c10f225a5cad285a90b3e13bc5c781a1034a563ca1c843f086210f45664cc98b3211ec9b6875a991f1d243a38cc8959b06840c280d3030602cc30783ef0e32319c2cc8727247617ac38591ff0a86017c647866f08f6208444e875b0e921d1c5664c8f991e0a04a9b4ac995925d545874c8f843a2a3a5c7d5c10f225694633839f171e19bc33b8c3f2e0e2ffa5c7c39f0b52154c2cf93152d02183c5c394450e4e178c1bd870b0bd657041ec838f18ce13bcb4b8c8f07de1c6434684a10b321d7444f882308f611cc22b845908b62e3cad4803d1fba394480b900304ae042c16b4b8f8b5247fc20381e328a6105421f843d0a86087c0b38b8eabab58247c49363863e3e8a647c60f1a261c9a3f9c1ad023619bc64787f318ce) (q (ReplayFast.packedGroup 6 0x19bc2d68e130eba44f470a8895113e226c9458bf51032215c22a94ff02ba1ce495f835b156605240ce8195058d2ace0b781731f8a01942ae8337264242e41018bb894ff1e3c5598a7f03ea2f2e0ae8b79029207b45cec35b06a61cd418c4b7982ba51c49ce4aab94460e6c0fa8aab1a8a330c5bc8d5317ae5bac6444b798e42152c3a583a527ca229c5eb91f928d2051ca874aab94461ca438f8aab01b611ecbb74aab944616640fa876307b20e6c1c7878f1556051c0a4814d03322bfc5ce8b7917b21d1cb8392d719712de6041813b02621bd410e821b00b603740114aff810a558a511c1f52eca2bfc0fa90e50aae5b84307859f2d5a053c0b78173007a14ec0ad8a2295ff07d457dd0e5029e31f2511c59f073e1c9c5c385eb23fe5112242c14f21ca249401e816e8413053c872816f011200f449241f5841207d457f96b10d721674581854b0b2a2de43c885c90b8e538c250852d15d2288c31983f1159605f42428afb2b9a27945e58aa7073e5da45ef864d25b12f7e17983e497970b54b9644858b4e0ee42424b79841207d457f96b10b3a2c443988b7927a6514c4f28afb0982035c34896ed2aa60e8c1d2882d159622ac1cd81872a721d9c0d38745007e5b8c1c54b79841207d457f8b110e622c0cb588ae90c664d32503ca0717be2de45e5577b887e10f410f94578092515a69fca5d1a9a2de469f52d98c664b62bbac1472a715da62029473008e0682b5ec4050806494401e8605043d5ac6b58859d161a2c0c4f28793271a53d42a585950b922ba457d84a107e2115c06b840f090e5036a068828ad6316749a98b0cabd3174c2ed8646ab7b19cc36a5535888e19329e6c4cf279948860c1831aa2b7021c10e4c2b808a18ba33ac3b90f2907d610481f515fe167cbb48675030e069cae087930b5213bc38c96b511125dec61582e1110e57a45534c2baed2456c33ac7192ed219d4b5a855324825dec61595c124420f5c34680470fe65a5c2cf9535229656f414a81cf2e625ac454855bd808e1fcc0e596190fbe5d64b985535ab7a2a9c4f283910ce65af2615c55324825ad4023868d094257043c893d309a65dd4a9a95e918554886bb4977b2b821e4c3c8922107b55deeae08793161919d638c8553248257043c9868905c219d2bb4c68d2b821e4c3c8839b073e11ec1ec83d50e32154c9208b0d2d6a011c3f9976907fa56f45538b1115d20e94339863323295da602387f30aa6167c8e98505043e2a42bafc5d30baa1d5aba7c141063152262cf850f24864314a4456b193be01e410f5667a57253caaf4c673123d07d61048aff03ea467c1738a90aa6b546c92896b4aa2b154c98a872f2d0107d6ae087930f2207d41ec83d7161a48861708689154e2c445658673074a0e448b341f583ea2aea5bcc0d72dd9141621f928f080d07d6ae08793161a14140fa8b7928b119d60a581512b821e4c2a996970d1a16a42cf84ef18ce1a24b5a92210c1619d434187df0cba19641499071832616325bcc793073e066423d8aa713ca19cc16a80b71de907d6a2c85532b821e4c277859f0b524c54b4b96810c1e1e441cf83d5159a1c9ca2285eb0e1e1c2c0c28b790a86498cad4928f29aa07d2282d7412b821e4434684a10f262c349e984d32a2a054428285a90b3e13bc1cf819503320f5461586732a6a1f94566951b0b1a48cc838831f16222b2c1d290a4aa6b44f479296b504ae4944aef5515a7a657043c985530b3e4c54b40860f24a2101c94781f583ea2a42615cc411802305cb6b8c2aa9870bb48cf53a185ce2f5a9add2330b19486e12a90baa2f7197411e4fb78396073c149447b873e1a2223bc4770abe11ea731c1ab035134067db833d214d2c260f782ca95ff08245844ae58a5a14bc1ac43f5a18a0fd24f1c791075e278c2e34ac7874a311a540c3e507b60ebc3ca491ba6921e5248ac3e507b60ed43ca4889a442182c2c687550d051fce21e93a08ceb1a241cf953484131c7c10442c7a3ca1632104c7f304120b1c39486750cde418c2cc86750d7219bc3948889122a16740a386891a2641ac3c88a81030e069c9d7828f2662246a540c6b90d1219bc2cc8d010746518c5e98ba12d4d245633a866f0e52418c2cc86750d7219bc39488890b3a1a2468982f307ca0f6c3c88915030e4cc40d3828f1237473ca7949158b3219bc1d19463028e16648bd889f100a13b45824889828e0e3c1cd839f03321d74a8b8689113e472c792880507b244f42768aa104ae091485c9515220d13b62a5935a86130b9c1f242c78fe619d433782c720c61fcc0a38675041219bc2768749158e0b1c35c86892e3e0c22276d6a715fd0c2635c830887bb061c3a8838a86131e5483542c78e5208263f982090cea19bcaf490632bd213bc2cf81510b5257043c8868d09420f741638ae50cea19bc2cc830907460f5ca3183ab2b3612842cc8acd15020a744448821113a45ea184d5e909de167c0a885a92b821e4434684a107ba0b1c572867507b6486c170859f030e069c05982d302a2566c977868d094213bc27b866f0b3256ec42c80d30e8a2e1c1c294370022027c3ad8cc90be20c240458895113e22741f38e63104621fc23c86d10daa115c34786170c661cfc16884ed06960d34a619213122a104448d521b8cea19bc1708a818b322a0490d55e989de167c0a885a92b82) (ReplayFast.packedGroup 6 0x5ec10d816b0112020c03a84e313960b048a582f30ff64b82160c2e70412051c044873f0d1205ac4e5807501064ae40a6872907b61fec4ce91ff034e0b0444685e10b190b0639f87110581272e2ef85e90e7a5c62388c73f0d121ca42f0c5e10c8319cc3378bf08bc337c419a8e148583034c00e86890e524ffcbaf81e3042e4adc1608711081a247c84886730cde1aec6199369182d086e0bd812f02f24ae40a6814704121ca42ce855b0b8a375c3c987910b5206b40bb853502b6178490a94530436190421e89cb22960bcc07d8bd9271e17944de8bd30d06412c831819308e23b225ecc1cd22a52f4e2f485e507da5aa24e5c73f03c60b9c39483db042a0b04344891f212219cc3378c3c8437056c29a814d04361da4ab691ff25c2254ea8981a722965d7c9ff45e18ab605dc0ad814d1bae1e4c3c8859d0b8a16a44e58bd10bc2254c8ff92e109c6069c8a58bd28bc317642f0864497a714fc29a93ff01a65d7c04f922323e52f462eb85df0c89254e0bb815b0ec64e444a949cb8ab605dc0ad853f029a375c3c9859d0b8a086c4e5914b05e64e3c1ed821d07da1d8c27182bf0582127a4e5c21b0ab605dc0ad8535029a375c3c8859d0b8a0b9c10f81e323aa175cbaf91ff2b76069a0bdc179029a051c1048729025e375c3c987910b3a156c2e285a9073e0f641ea847b032a06640bd816b0112020c03a840509c61fec39f899d00ca18ec108888d0b1a2f444e587211ae2381c2388e1497a337fc19c8dbe933b0fb422f92e0911b160c5e8461f8c3e191231dc5a70c764b546358b8118d918ee63289cb0c6646548c784711e2105ee0bc81951bae1e4c23d83d507b20e7c1c7812f257205340a4814704121ca42ce855b0b8a12843c885a9035a05dc29a854102b605ec44694532ef655b431686410c76078c9068215039a1cfc4ce8bd30e8a2b1e5638bbc97a700742c6871708c2516a5dec9cb1a7e19bc38f9198958f152c2ca87212a1e4b5c8fc952326ad272e5638c84933b03ecb3882cc911b053427187fb111a078c10a821f0c461912446c15b0a6a175cbaf92e108be163239fcbff191905ee2ad817702b606646eb83d90f264f4c3b181310ff60374970417984121ca40978dd70f261e442ce855b0b8a16a40b9816f2e1e51a4a3f81550a7e055c032807f01120c4c20284e3111a4bb40d0817b0b164ffc17983db0ff60e8c8ff85d70bbe26f4322904b20ba267439f93a702f1223639487930f2216742d4839f07b20f5423d87fb139622349a789bd1722418a446c38f0e52065c42c93ff01a61d14baf809f03c622343ab85dd0c8a2eec5e98c65177a18cc7da4bd38a96165439092d525ae422460b4bbd958e31946a695030aa218cc2cc972897771ca45dd49cb8b3a16a45de934f12da4e644e54bbd8e524ffcbaf81e317a657245dd87212d3d2eee19095c8825f375c3c987910b3a156c2e285a902ba4d7cb6581770e5205345dd839b030e0ea499881a7025e4ebcb4383850716160c5de8bd928a610dc2a1873b069a4834b4382e128520b425ecc12f2ca2004417080d2977b0ea41cd93312d0e0e140e8818707164d7c0ae94d905e6083410997692ec6034c30a873b003a48225ddd6cb029a05240a3935f0e5205742ad81770b3a17142508dd70f261e445dd8bbd17b20f5c0978b9d00ae023ca2982e10d12511c5118bdb940e247c337867318820e946004bd99bae1e443c996cb177651625d0c1850b0a0574b7f971924f24b82503cb790a961c84503866f174250ca5ebd14b25c12e7e5ee8b9f2e0e2f6a5e9cd4b1a925c1c65d4bbd8ab6375c3c887932d962eec0a4815d02ee2ef4a2c4bd18c3e5d7c3224bbd87ae081c5ce4bbb829a05240a3935f0e5205741cf83d907aa11ec0cc8b9d03da2e6e91b8a2316171f143398b790e422c2a5bccbd117a65c1c5cd4ab38e4226642a88bd12e562f4a555c633176e2eec5c08bbc94472ffc5ed49999a2e329cb838d188ff717642f081cd0396191410b42c79332288c3fd82c715564e841f24aab81b61ca438f866f239646341f2974d066242f24ccc7fb058e26641f2830117ad2666511872913321fee3fd82c715562f5c173891519112aae51187fb1a8a1c842a582c70f1e354c55581472a1e20c45eb8c8925d20c0499883db19860e8c9f34aab94460b1c0fa8aab02de02245eb4aab9a8a1c8439497691a3a0fc48ba83331f71238e0ae835a88cf169c0be874908cd1fee1638a230e521c7c47180db0f2a19bc3fd818715020ebc3a8838b20c609c434447fb91c6036c337879514461c7c2cc82c715560e8c1da8c7f18921d243fd96a695570f6c38f872905c21a24a25918494ff0a04a2348e394461ca416381f511c60eac47483db06020bec3788a7f029a48dc48f86770f8929fe1ed816f03425aeca7348e38f1e288c38f859914fe0e8c55587fb198a4ed447188a68ff705f43a492f1072622543fd94b895571664555854b1a8e5c1c65c4aabab2e1d24baa839325ae351a53fca2314fd0b1e1638a230e5207d44cc8d450e422f5c64494d91a3a0fc48d78405029a01fc0b742c794461ca41cf839b03ea0f641ea8aab058e351461c8a61016e1c84559878f01b611ec339974a9567330c6a983a51e2a32240cc8b7917ad0b1e55583d507b2288c394839f07360e3c0fa85990e3e29fc06d847b0f2a))))) (q (q (q (ReplayFast.packedGroup 6 0x115c06b8811157e5c7c56e94110d224fd2408d361112a209c97f8bf48f930e1c20694d509de156446d88dd099649c43cb8aab1559142eb8f8abe885f130405b82d511ce23543df887b0c5a4c8c347811915a6035c08b4119a3e24b7c06a81188853115422b8ad309965202206cadb070e2b64337891f13ae13042cc8acf0aa218cc2858ad52daa0fc438e842910222b4caff842f081a14842b584550f9221f497d450b95b6247c4eb838715b22b3c31988d5114215442858abf2e565c7c56e450b95b6247c4eb838715b22b3c31988d5114219bc260859911b623740d69361113a21fc36786d50d1e0b4cb838a8315ba2ab42a9859d03da142a46ac66f09820b54473887b0da90e1e9c68adb123e0e1c55f89d70b322b3c2a88ca115ba1cc43a38a0d045a0b9446a8ad507e21c7427d883125d24ed43b383a3155a1a3c4728a8291ab2b6c48f89d7070e2afc50682e5073a328456e8acf030e236c46e859d17fe05440a58c8715a6288c41688ab276a2a0c1d188d51559321e0a5815109a21aa4aca80f701e25cc2506cacf0976228405b867711ce20a45568a2315a628346438ad4941b328456e8a0d159d288e25d845727a1283625d88a10cee02dc3a387310aa2166438f9727199218b454183ef17360bac0f696811856085a473c81d016e19dcabb937b08ee1c64b2d8ad4870f275c2cc859d0b4e05f43a48a0d14462b7439883a5276a4e641c388ad0a3a035c2b788e715a528363a4817d13ae16642ce85a7159e12ecb838add15662b4c22b80d7081e121c414882f141a20f248fcadb0b3216749e98acf0aa232e456c866f0c66247cb698ad3197a4d8455f8ca711420e5cb974cbd881e115c25c8895113e22744138823103221fc2438479256a1b5406a80b300ca0b4c098491fa7a62b3c2a88adb15ba247c398874715aa1c74b934cb9a7a62b3c2a88adb0b321fec26e8add123e1cc43a38ad507e21c7427d883123f220d4974888b11361d9c3a1875b19521a3c316866b11421bfc16f8a82994f1674a3e4ca18f1a32361e294a898ff154c98a4c7d8ab21044265844a98970fac94a4c41a5b61d7261ec81d25b6507a412c1170f862092600d6f70086112a5ffc59d03522f7e2a9958f2a292f762ac859d2de12f6e26584110ab2534c96f4bd987e232f25dec73907961e2a5ddc0c924c52e7e3c694aa97370bac2688b798d521bfa585c4c1016e19cc23c4ac7a452045a559c78d29e92aae39c859d0b524dbc20884cb02ce498c2e191ff08be16343b9849694471e3499d4a0787de1c64b5a499d8e720f2c3c449538482428a48fd5c10d1a13743cb488d8e8e1d24650483399325c1c67b47fb8f1a4c02322c6010c891f6e2cc94068ed3487402687da8e7f1c743af40e581ca008a0f9c78510661e2a072d26303e601c4072841900c51c4641688368bc3326c1d28cfc886f016456b42c78aea5a6a160c5d90bd61c9a10dc7390d4e07b43c5874d2db507d6020959a82f717449de416b8bae17a4393412fad2e563c8ff405983ea0b1c097859d0ab617146eb80590736061ca9c81a7029a05ec1eb812d02d505ee8cf805882f31c7c3908d4882d75a1ca1b4059825e16742ad85c50942375c3c987910b5205e40bd8147029e053402c921528a617840b5843704361c441608b9f05c21ca491b8bda8e230f6c1d18a07173d190695b81fe8bc3167402c921502f605340a781791bae1e4c3c8855b0b5205dcb84815b0bc20f64320873d271e452c91b87108e7b175c2ef86468e23375c0bd814f0bc20f6409787108c83056c29a814d029e1da4ab6938f23fe254a2f0c55b02ee056c2ce805928a648540bd814d029e05e409785c50942375c3c987910b52178439e92372296190239ecdd70f221e4c097817902f6053c2d4859d0ab61714250814d00b24854a2981770bc21c4639496668bc314d43948147071e0e7c1ea847b032a48dc39f87110c5a2ef456385e10a9616543a284ff0b1a20d4919889b21125cbc5f847118a6a1ca4ab695132ebe163491987c516f21c8484442c1a75e1cf40d385850a8501662d38dd70f2205ec0a7814702f21e4c09782c1029a086c2ce855b25721c448a58b9f155616a40b5864d0292016239ecd130e7a18ee2e88c4a80b3272c394863b039649f401185d10baa016439e85431bde0cd470847118c9a48dc388873e8583375c3c8879302f205ec0a7814d0436193409792b9028e16742ad817702b60b048a58b9f0c821c462d38aab0e5218ea320c1cb24fa175c9c7463b956645648c0832521690b063948689246e1cfc320891e84371ca40a3839f07b211ec0cc8b9a82f705e4097859d0ab617142508dd70f2616a40b9816f2e1e055c0ad831302f64854a29843f088e0204872821b25da06842c593ff05825c948ff85d90396179c34195ea8583175c93e953684371ca43c98791073e0f641ea847b0436288c16085e18e422ef2160cf9d1f8a1b247e0421ba46e2eea0bdc55b02e6056c0b781790b3a17140bd81a102565bca0bdcdd70f2605e4242812f0ab605cc0ab831302b605bc3c8839f07b211ec0bd808f006e00ec10d8bbb1445086e3948b0a82f7375c3c9847b07aa0e7c24281790c9a04bc2ad817302ae0c4c0b780650f2216742e2812b00f6101491b8bbb0c76288a0bcc12f0b3a156c2e284a11bae1e4c3c885a902f2) (ReplayFast.packedGroup 6 0x213c40285b5094212f425b84a501b62b3c5698aad0b422b546df83ef2a4a2a0a48cc303027510de48c843715e1467e2cb92d69233246421b919ea3e316240d351e9ab0604c28cfc5930a9e2b0c9b097551562227c57b884f076a1ce42da919f15be46b4a568af309622a1c5768087279946b617f8a86a33f16ccb018af315da1e3ca4d4a07872e281a48dc3950ec1246621b8ad08a3b07cc3cc44378a3a10dc2a78599035a046c25e85b510924b6cb9b839f05f21ae448d8918a32b0e8c1c783da8a3b2ab421b854f0b322afc0be970726c22b7444a889f0e72489c42785b5097a12dc25280db159e2b4c20881d50d4a11542c3878b110a2fd41d180d50a3a06e28c7c6f70f3d45662528c96a2a7014c01150b58e3a120a848c59928392f666558bd91969295652e8a4907e229527e0c57323d92b1e56381b49f73175c01141f38e720f2c0f94fb58ea22062620cc4110913d6633797729e2b05f4a374f11871e0682709d1d708c5281e338875c88e711cc503875a95672acc35284d10ae615d424b853d0f053846251946c9a8f1ac45de4cbd8a9e16da276c59709d9329e2cb840f0aa205cc0bb814700ca13b4969842c993b1e8cb184bb7978a18cc5d94ba1878a535a511c4d90d1916de2c985b690672e146a3879e90331a9c5de464590fe2272249c4db0e09120e25c842e822b1a946a24059822a2aac2ad8059029e43942ce85c5262a183c282816e80b3120c55581151bae016424986448d5f18cc47246459932156c67a971d0b3220cc978878d18ae227c44d8cf302ba206442b8ba929b23344b6c81768927016424181151556156c2ce85c50e5233d4b8e85990926136426984dd194e33446738cf311421544319866f197a5aba249c0590906315c2418059146e33d408a8aab0ab616742e28dd70b5205744738cd114461e5c67984e30e720f04319866f2916124c357854320ba191470a4a2389421e3426886fb0dc633dc6738a23105220b4abb88ab175222849da83a325ed239ea6c8ba88e2318cc5db448380b204545558dd717421e5c02c8483022a2aac2ad859d0b8a137426b84d1143631544738c5089070454555855b0b3a171402c815d02e605dc0a3806509061364a3384dd0e21120e08a8aab1742375c02c84830f2d1c465d192d51759120e08a8aab02ba156c0bb806502e605340a38ba10b2a152c27b859d0b8a12846eb805909ae134437187292e3a13fc4188837106a209c40b889b0e22120c03a8e1107e210ac2078ced12fa25fc64e4e118b2a152c0a384ff106a226c66b897512ee327665492bd25c222841c7914a890713dc20280650a96023c0298ba307e23d648d6842b193a120c51a4c9d94462e9a388ca3f09ae134466c8cef07e2288c3888dbe97af0fc46df4ba197ae2aac08a8dd70f1a13dc2ad859d0b8a12842d480592e3a2e8462d842f143613646284ba189ee5c742ca854b02ba1ce4b498ba097af13dc02c971d17ae2aac08a8dd70f1a156c2ce85c50942016462e8c5b0cde10bc64e859509d6310c628920328a6115c62a4c9d822a2aac2ad859d0b8a128402c8dd70f1a2f5c62d842f18ba38444148c51193a2e22217c59507e218cc2174c9d8ea2156c2e284a128a6022462a91fd01ae115c24485410d1e0f143c54bd7955604546eb878d0b2a152c27b855b0b3a171425085a900b2057439c96932e3a2e860b981772dfe051c0328ba109fe20dc8fc8835102e2084445889b1c262f5c33796a70eba15841c7964897af4d84b578bad193a228403a839d17ad384e67f9321175e536466b4e11830e152c8fc937b2a1e22840a38dff873a06926dfc54b0b2a13ea6a9cef91cee03fc7a64d4d8e764e1a69fc27510b12aae02c8c5900b22aac08a94d917552aae02c8bab1556316268ec39d03512aae02c8cfb0e3e2aac66984bb0aa2166408a8d1d193634fc678872907e213ec21788350c66226c67c96af11420bdcb5e91af2346351e3cc86e31a8b1ce41e0948a9a7f167c2ab8cc3829e24949478cc29a3b04542cc80592eaa5bac67e4d178c16100a217c551085d2aae55580591471330e0ae8174990f15740a794d52dce43941f48c869557016467d8599022a2aac38f8cc3028e053c67884ed106a226cb57936111425c7c64d4cc985fa2bfa662c39d2c25330ea348baa9973104426796f699430ef4a864c87a3fe57ea5ffd0e50b3e155c0a796e12d5a183c39385eb29aa5d84afd4aab80b21e6408a8985130e33ec51c8cfd0e3e5c1c64d81872bf654ba506c71f0e42351248fc7312879239e2ca854b07e2503451148e58e6205f41d2874b27ca229c45487fd10ae1d0c19a832306dd045602c8115086d23560f6821890fb12e48f44825898202dc4128b0a9023156426585c28f930a54149866b25d5142e39c83cb173d10be27d883723f2205c445936488530e2c206c66708c50e1e25491f482331c74a31411595b6166448f89d7070e2b64260866f081a10bc56a84eb0e3a0454450811915a6115c06b9203157e5c7ca168adc8233167456d891f13ae0e1c56c840d085e2b5408a88a10ab2132c2e187970a161c74275866f0b32480c35a8428822b1c742a58559098202dc16a88e711aa20a43df887b0c5a4c8c347842902322b4c06b9485090e04541f79414885f103456d838715b2247c4eb84c10b3210bc45087c915a6)) (q (ReplayFast.packedGroup 6 0x1a8465cc5ef24124cb2659c739076a1e22658c457181b035c6064cad89aa527a653c4111081328e31b844c990b0ba49ac4c6985d247a21b8c371114d31962c481a2988f1c842414c458a6a056c9954bff8d22510498f4be5829e05ba5e4c4bd19d52e8e296945097334a1ca00802286e31ff41b84b97830e59d25c7c24d1ff12e362529056885b01942164b8b808e4e925c0c05915392bfe3ce903895f7099480b4aab843a085431f81e2951714ac24c49af90061f8a4ccc045246d258eb98924292bf07440e7838492330114acd491581aa4fb2420c0eb28d503960728c5d01ca2b6c420855b28ce2eba420c0e515b6210467d8cf5122a335c52d8ce2922b05749aa48e780b2338a420c0e515b62634417cc8709091c26041813a81cb0394417870915a233749e98ccd1082314c67086330ab605749d6855b0942134c6538cda9083156c26e93ac8857103c251842a905f03943848ad118a61a3426c859b0aa6330a384c0e505fb16c402c41b18c161824284411b905e1f3c0d840e581ca2aac08d82fd26aa057463942fd85fa0394555811b1a121214694872910821c2465848418b2e15443a4839325ae051ca348bc28e13210463942fd81ca2aac66f40e5823603940c38afb0e12157404288e702361c24072818715f60bf448a935502ba31c248ac0850aba061c57d839b0e3e164c2a789150b6a212496d96af28f24d540a6853f02ba5bdc5f584db05f22a0248ac0850aba128425e84a501b60c145458aff029a052406296f7197226bc6254709823603940c38afb0e520bf4384891510822464b52814728d22e3248cc39b18c2130c63a83e111d231e41d193b5114e47e45c6895f09d921061cd871f07525cec99888e905f219345db88412301245638f85930a9e47ec48a89192d4a31a40a388a517c924662c9854f0e3e47ec1cd84a1097a036c1f0830511d22e2c63683a30106518c09d8677019e2f9248ac39b07525cec99888e905f224643e24709823603940c38afb05fa1c246388d070736164c1d4973b266223a416982f91a562edcb63867118391c2608d80e5030e2bec39482fd07361c7c2c9854f122a1c242da884710924ba496d96af17d60be454083db07c20e8c9da8c84922b0e6c1d4973b266223a417c80db0c9a1a24337871123851c2625b8c6481cb046c072855d010a2ffc38488e7a8f24d540a3814d0a7e5d24b524709810a15742c9854f28f24d540a6853f02ba5bdc25085b510924b6c9b08c4681cb0bf42c9854f0236245438488e701ca31143a48393171a4b5c4afc14728d1039627585930a9e0574072874907264d84baa92d7112a227c0a38bf5109e51a40b984550b6a580c2d9852b09422f145e4949f177d039607296a5028e51a45cc40e592c61d8c25084c3095632cc65683051732020ca348139029a052406f80e491cf328c3a4839325ae051ca348bb28e131c7c2c9854f23f61c244b0895f13320be445280cf028e0524b5284a1094a04ec65288e7026d266638f8bf72d5e227c40284ed028e51a45cb491585fa164c08d8915090a341c65793612eaa31c444f8d2f109e0ed42d997331a55245638f82fd0b26153c08d8485133216d4423884925d24b6c9b096af17f6311c17c839f07b62454b5583a3276a32fa4ccc4b7097a31944cc80db15fb0ed4b994a8b860a136c57f80cb0c79246663484bd01b520ce45485a190ae1d0a21bc08312310bf608d8437028e053c0a681490b4220cc6e784ed094220d444d977109420bf44bc897b199a314c26184ab19c2336c5d2808306060394062813a85fb128438f85930a9e47ec25e84a52d5e25d44bb80db199e228417e80cf242e04ec473c0df269520ce66e883319a2239c62b48338e3e164c2a784b70b6a211c424884b104e4ba496d88572d5e228462b80cf1752020c54582f5027633cc4198c1119ed2a2e17e813b0262135406a968519cd168638f85930b42373c276883511364d8464a96af151612f445080db019e33222d0c5930a9e326466e9361113e213c2da84a1096e12946688ce70aba0214bb64437823651e408d854f0e3e168421b8afd28d22e9257ec71f0b26153c8fd9469174510de0c38afb198a22842c98cdd086e5aba57dcbff2dc9168608d8afb0b4251a4a3c8ba5151713ac38f85930a9e47ec649936108ce225444f884915fa2fd22d0c5930a9e326466e9361086f227ca3c884f260e334208dc11b15562bc208dc4370b4e16841cd91f3028e36fc5c7811b15e62bbc5c08af7075e46b41ed411b835a046c33784bd2dbe2a2cb9d8ab4971f10dc2d08dbf0e3e061c1cd859f28fa069c34480b324462bcc54e83970ce2461c5c78794a447164c2a781ad023619bc25e85b5187a212290ad3b5259213b28f9c4370b421c7c1cd88a52b4a1ca46df868923e62bcc54e83970ce246128f9c71f035a046c33784bd230a5b7c1cb8aa09b7f06b435c830502364cc455845a1886e16848f98ad91b7e2b428fac89f109e32f26dfc1471b7e12f46e78ad4a3e7168456881470e3e164c2a78dbf15aa47ec27696a5159e20c441a84a1094a4ba444d8ad32d5e2284a3e857303aa520456e868f27e536fe38f88dd11b6164c2a781870b3e4dd40a5947d11425abc44f884f0b6a128425b84a5155a2b3c56984112d12039454145a18e3e23742c9854f198a228456896af113e) (q (ReplayFast.packedGroup 6 0x2ce2788c1471e215b1e0ac81baad7b375c3c885b12c925af402c8b152dd62cc2b5ecba52dd6314a493c14f124e05ba217c71f085d5aee5d682d513f101d60ad807502ed37fe0c38dfead630c8c80556ab93da016451956a9a036402c1968fcead4f1c7c3908b6cad3f3adc07f8e42a79316b43b991d727921632b45d68b12ed01a640787af00d15a6e91f80c0a13f16b484f5693830223f447d91fead13056c9395685865e402a493c59d0ab6249a709ce130b19029e053818101f559d623880baaccf599c7e7567384a641bab33cff504963ada622c7211079055e0ab8c44a3c316b43b991e0a793197c2478462a13b156ca335081a10254849e490e0a103420484e824720e5596e398883329615946107924aa7bf0ed439c92bf23ca1e1234dc69b29014ec613f9446a3ef0ddc18c4a5d8d2212d43a393b110f2291e41392e9263e147c3b34a378cee19bc6184a1fab120694500c03f148d20f650f883d146e4cc41738a00949f12f42dc4a2b876e0f6a4f7d1f72b5d20f641e89ef1456293ca998a5c949f0164527483d943e4bcc51b45198a9e4f7a246c7c70f9620f44168519091959261e79336ac53156c9d6561382ca4762b01c3b7266d57fe0ad807723f957e68c390a3049a43ea99cc4a52b5e4ce4423484387ce210aaf7c3ab04794a0e941886aabdb13c427985810b0659caaf5d5eb1ede0cec81b55eb86660cd47bd55e388d610841fb55d98ab6172a343c23f0d0d535e195832f1fc142867d2902b06c20da47fc5093a9ae3f8a7d2c36106ce3fea7d0c09b0453194c114406180c207fc02f85429bbb377451c4f8399a612bc6744327864e57647d0833f064a3e92193cf83064e4284197908c864f0c9c1a090929f073e0c7c283291f153e86aec8fa1065a3ec2aecc343067a0cac8a755bd82063adaaddd01d1e7e040476547bbabc657bc13382511d99036604e92a901b21eec3f647ef8fc61fbcad2c1eb000a089aacbd039208a0f4c80e55638c0a192aa9ec3b72a7954be2cb9778aa2b051c975550f828e5b2aa85c4dd0f26172aa81c6a90e0111d640e91f908e906260c481ba8abf134c2af54ffae864394307814f0b3e155c0b785050d1953d61e49336a9cf053cad254e3a08a576481454d79efa0cac8144fa7a9ae3e9c7c6832721293e9e19e83251f4d535e8518fb306564542a69ce85084a45daa5ec01d001e034aa5cc01b001a034aa59c60f287152b622e849ea9531b0c36491c897ff129c5ff54038756500aa4fc1cb039a0852a4dc7df24fa181c227547fabda045a111c22328fb49749265479803a006c0089372a8eb49fc14c9236a8df227c42794a09f73072c7dc927ca7171c3c18a447587e213f49c58474a8db17d490e83f710121f72a35cfd304823fe2a16d42d05720a4aa16c04524fe0ae414c4ed3a85a3b4a4ecc9d90479479e0c6875123ce4c12a31c66504794c560b78177029a14d429d815b262951666d08da50b1951462d78181265916ee2a785baa8971e44ae0544583025624a1481baa88309cc1bb941d06320064b8d543d80760782a19c181037d50b6a16943304aa095c7845433a85a3bd413095f8a85b098c13282591dd93b4ea168ed31d9e099cafc4ed384ba3b4aa16d0871dae096c84e541f9fc23d9427c8fd688374adc20d540385c20e641ed4c0d904e489c60653a78b2212fc2dc53398b461644a3a476f9f920cdc85e456d89de13cc396456b83020eb4ab0839b2a725394ac48151148d120628c84811079122e39c878a8913122c244851f2805157e07496d10ae615dc24c85218a7e06ea0dbc6010c95046e259855f108e4e9c08d41b5836e06d429085230ad615b424693390edd5076005800906ee09cc11e94158bc60c62916c471245950360c392a4a80f009c2f98471280310941fb53f58f220f7a9f6d42f0aca20ea6a3d30b1a8d47ce64b83a519dd157e413922723e5046e2dc85bb0abe046a9f2c5930b71246e2c9891aa6eb0ee49ba52eb8a8e542a0c7c18f25d54a562a3929489fb152427e53d98aba5b9a41dc55110752c7e2538b1e8da712d436953d18b3e511248bc3eb122d4f362a493d8a45b00c49165373a7764dca968c4a325a14ef68ed858f10924b6ca4c4c058b2630142db41b382fa4ba4913874b03654eae259936f2c51046e28b811aa74f158c2dc411b81ae046c24453a58d6a4e82605c0d709664e942dc83a3108e1e2c91388270d1e302a9b7c4b326dd4e9625985b926de211a9d0c3c529153b4e12f8ed2a73b00840078152a71f181c8e9538786e60d6a3b0c7470ec14dee74c810b1e954dd63c794bca6df209c91380d726cb06dc0da852127554b3e2a792cea6b30954859442d8c6610b269fc0411a7d4d3e07f8e86a69b14bc1ae533b8e325d0cb8e532d89e252ca995c24f21d54c8e2c98760a64313242dd5315a3fe1632983c4b3199d4bfe83e90bb04a63b6a97dc391193d1cae2eb85e90e554bde2c992bca5d70c2cb8852d98e8a07ca967c58f259d34760c38d1ca5ab1d242c985b725a747dc3b052958b1e13ea48dc7490ce2246a945c5b1258949e60fc82c88c6303c431851ad8a7a018a605d1ad0966302a8f9c0d723e548a616a95bca42f0b54b8b51f3981646b6290848a9b7f19c436ac2d50da933ce2dd884925b63312675c71d0e8533162c9936099872f5c67b4cbf8b56) (ReplayFast.packedGroup 6 0x3d9e7f2976104a63ac4af080338066593a053d5e12ec2094c7f280a7005a00ccbc98f6704a60834bc14f6784a6091cbc58e42814f5784bb08253048e3f9411f80a71f9e3adc0209788814f029c30c95e12ec2094c11f978104023acc02095191fe20cec7b357819fca029c30c86172f1d029ebb08253048e3f9411f80a72f2121960cc8f6a814f029cbc3976104a608fc43282011d663cb4020809f023e034a432cfe5014e5e1c79582a91f95029e3f1976104a6091c7f281e92f1a21943d680a72f02012c03657939d62593e0cc8f649ecf06647b340a7aec2091c7f28fcf1fce029c10180fd2c9e390abc6c5f9047e18d435d978d2f233f3c75b80412a321d0480d578daf1a5e3e7e582ab1fbd5e361008eb30e820104a8c8ff0af035e0471f82011c795e06103820d1f951f8e2fc87dd2f021f8abc3c7a92bc25d8412982471fca08fcbc197872f1708fc7e78eb700765e26a8c819920360cec7b55787841a3ac47959785806e04a4a145783847e38f471080412a32066472a833b1c6d5786bb0824704a23f94335977f201a5784106820f0402391c8188fe90f531864212802d0bf21ea2af0c66b1fca5784bbf577b80825de611f9236abc308fcaf094aea52700cc9495763847e4812bb0c66b1fca3f34bb08ff9004a0cd48035761804a401cbb1976103323ad2bb1c33b1ed158fe3039256ac4700ec91b5447847e511aa03c619009e588a7f2c24d04ca3ad43358b8f066e5dea012c23f245e1844a8c9257004a012401d97832cfe5de4b2882011fca5d8c82c8fef0c32013403687a724ea58fa7f2c2531ffa40047f28425280e013440787af00d95e0e11f94bb1d8a3afc7109651040217e47618eb3084a18643d4c04d00da1ea43d79781901221141fb86730c6952bea578ebb1d6a0944762577f9f9a3f741288fd2aefb13e482652438086101c921840a971f5df41318b8eaefb400c1249032aef706647b457799ca2094c720569d80765a72bb9c5e30c120e84396859f030e49b2bb8d7711f9a09847fc5771849e092c7e95761847e546cbb0576d8f4e49d490e5763a0b210948245761847e5d84bb15765a002093c8185763a3a6181c306966eaec308fc129900723a6181c3a09000acdf418c3a09058a95f52bc801824f206552be13382531ff1365e8358d958e82417a6c9c23f1b263654053946b0c1a365c8e98049007659bc1228f691ffa39040859761200e13e4a57883caec31834b71566f9b2a029ca358d930c1a08fcb378ec92dc74bbc345566f9b2a029ca35823f1b2618348e9833b1d3951aea358eb504823ac2a35c257048a3f32862c2451ff136ae75d82431d69365e11f862f1b25029e6ca8d93047e3fd475b824b1f9e029c6cb80490c5d365e11f824b1f9e18348e98f6b0d164bbc80d901109f2167c41e80b70e3e34b22fec5e30d15029e75b824b1f9e08fc30691d303461a2434585e30cae40643938eb704963f3c11f862f20363adc1258fcf047e18348e994af0d723dac00380490076404472184f9107a02dcb4f810d0bfa3cc48098807014e1bac42a847d23c640526cacd93047e365cb378dab1b2a51ac0cf8197218a49b4345546badc6090ca3550c5833e43126cacd9504823632862c199218a3dac1208f64a18b1824862901b06863f3a862c23f0d120664862860b0c120904a0f883d2ec238f401b9762aec30444bb05763847e0664862860b0c120904a0f883d0d12034c04f8f2b02125d867ec86ef1fc536ae6cb966f047e364c6c88ff51f9a09547fc8199033e065c7b4926d0d1618241a190069b2f06ac6c9c23f2cfe52ec6cb8d931b5636a48018243048240cc7ee8199033e01047bb93ff01a6546400c90632eaa0cbc8124d93847e097412c82471f9a364c7fc8d91008206640cf80d327fe0064a8c97552d0b5a147fb575586f25cde38a8318ad0b3da419790069b2f08fcb3f94bb1fea405c6cb8d95049a09447e7900d0082067c06993ff003206647b580412e6e495ca8c85d520360c64b4257498676406ab9bc1991ed601041bc95192e67402c197901aacff59fc12f82531fe959fe8018245202d52ee75b8ec5048e3ad2492c0e126e122be0ae967e8f9f1e5ca7747cb924a1012244c7cf115e1f2c41680d70d2212229b2c559099652eca4047c790521f1c9b24be38bfe0fe45f181c4ae5f167c0d1572da7de023401b81a29c23384427e55ab809256aaa0bc8390b16505ab95d3b90a855ca639c835aae4f0bfc04181309427115c50952c3829e155c961572582b203e49084e119062209c7085719883a0fc425d8ec128e6411a658c4a9196153ee2a8871d29f55c5e01d816ea8ff51fc2dc570981ce484262dcb3918b51986304868288c7198423157079bae5bceb5e879698eb1e441f14b39957231d4b018b3898eb5bcc63a56ffa1d205dab79c0590b62036ab78cc8712495bb6acc959e8873150c21c8176adcf07440e68352a80317d4a0043c7831a1d441e3838aab4b186c32a95a490d749d492481e90b9a21aab71cff5201a09247e756e18c021a0ab6fc3cf01f21e2c2c3858b093e14fc0e152cd8b2e1c7496656db811247f2a15c15b28555b66919865d100208f2b6ad4d916395b4e18f915ca08340fc35d9040ada3186432992828183194c04d80c124a6089a96bc4f306312cce0a392d6885f2cd45998b3b085e)))) (q (q (ReplayFast.packedGroup 6 0x1e6425989930e960d7c2d185e50bd2008400e897b08ae164446b88a32ae2211c42483a311fa209c52382eb12921a3c0b281ed03820b2406a823d090e5844240897706d60d9432186fd063209ec8a84ff19fe2261c3c68dd711b93fc646284b31fe223748ee89772c02263a7f8c593131d2ce69798b389f4b151c8fd4f15a0563e948104a819e2a0c8cae449b987725d5a3ddd6950f7526de08594dc936b0fb427889b3832a49aa4d8c7192405267e929965492ff1d2c3a489cc8857205c21549678b5216740c3932c91c3051c96748c592fe26dc1f488c521ca2382462cff11366259c1cd85930a9e412c0a381a1133e26c4a9389b90e8e1cc44da88c5297a12fc17d96b7114526d63b188e09363259c7f889b30736412c0a3899f034226c438e85e90bae1c942f289b515021a0c25e866f237204b4272504b93623fc4ab289b29fe3259c1f485e90bae0e6c2ce89e32a7226e40a387272d6a26c490a96cf074626d4599c79307bd259e4b38b33136217a42eb872707d25ad44d99533136d2cce2a580210bd20c644b389b70b2e1d241c98b3309ee1cac390800f0bae3c540f1839f1f620c848a74f15ab920c84b504ceb842250f25c7cb8f2efd15f62c1857d0a8530e613f922e98671a04b7747eb874e1fac1154c2384e60ddcb8d4c1b8ca6585a60bc573093d304e2c9946f29312fc6bb28ec297df15243198cea8da71b4c95a4b99820238825cbc39f17dd192ea39864b03452cb620783f108ae10ac97284868a4b103c292842a964b1c8c9754ab38f264c02553c691148d285630c8222895b103c25686912b3a4fc2507cb97173124b602c892c92830164610448989122a9a49fc3cf2a9924be3c68ab2903f137434643578e6a0c341ab448997e2207c61c892f142a1224611493badd61f12497cbf1125e4d7c619492f903e30e44978c1718464f04498c14728d21f12497c55d010a520c5f8481f903e2282494c55b0f2653ba40fc5b1128224fc97a8b2d00b2308a244d35f1866296c60b84bf0aba12245f8935f02e630cc0a396a4891305745f844479252207c45084472c5212842ce945327a6375c2d8893b141e304c5928931125e122478a805917f124be4978c1a92635af44988c249a9b573c8104c1382b24cdc1ea8028964b5b543e24a0f8b6222dc45a8a0f25ea27a230aca0f13d1111e0c3859d27a64e34b14855b0b522284a9c839b29ce1a24394814d034e52f4a5c80d310b2029422383ab286d111e0ae94d9075247f491b838b087e111c2c187550c2a353465c4a0f80b2283a49dc5b1271a308449d893d00b24bd45954931ad7a16c44a2894325ea0164597492f8b6224c449792f500b22c92495d38d2e0d24a6494892b103e16c445092f5164201646094fe581f24df240fc81f11413f7e15882af28652f9e8f0948a95374a7490e481f9536207c9798be7103e16749c692f328a62fc49798c5b261e2aa4979859d17d21cc43a3866f0b325044a2f88a701664b6cadc481f8ab23f7c5968b230b3a4e34a77859928a62cac40f8791164a2cbca2494110e8e2c9c453871d2d713f7e2d88b809fab56a4a8c4fcb839a072c10b441ba4f6106a7b8c3f12059238e2cb88e29ecf0ec41f14ebf828e5b0a71bc2ef297d363e01694009b1b0bfc8ad48e38a9213fa443c3f125a11f8e27a84ef0b0a5392325c0470809173e7e7832520150f9e1db932486f30eec9ba80950b16509204ec4cd2901019e2ee864a80530604ac49445007e0692012c66b1fca0f9cbbf823f0b9e0e841af976104a63ac41238fcf004a3f5c0cc8f65033e363c6c686530fc60de4a2180fd0252047c71e8f2b009600a404e822b0fd21eac03347e39fca0f9c335977f2ec2094c75881991eca1c6e1908fd08b9f3f941f3866b2efe5d8412387e31f9d0f9e012976104a60f9cbb18ebf047e0104a8c904b03320cec7b843e7804a5d84128866b047e52bc443902c83ff00a40364025804a3f940ff8fdb07ce173a034c04b005a17e421095e3020e01a22e7cf6506423f4494681c887cf3f940ff976104a63ac40cc95e083ff0094af0976104a607fc761819907cd0fe65d188e287cf08fc020951920ba0cec7ba41ffaec2094c335823f00665944a5d4033847e58fa012d5e12ec2094c1238fe50066109401281ff03323ac20ffc1ff03323ada0ffd3b103323882053c5570a11009601984252bc25d841238fe5004a3d9471b93b11ed500967f2976104a600947588033084a38f420f82471f9e029c20e83ef047e072439490e527d1072619d8fe0804b00cc21295e12ec2091c33580250676406c9d88e54814f04a40968e4c80675784bb08253048e3f9405380331f9e076c75b4033814e578401981db039107a6094805726f207fc9a3808e83935d84af080a7006617e41f382530ca60724335823f004a48dc9d88ec9008a388474e9293100e49d490e8eb305563b1c30b871b0b9d00ceaf0976104a63f9475881e91f9600cc1548f2b013a17e432982a705563f547ef86bb0c2e3d9c2358fd928660fe4403924910aa08ac34a8fe3074a0f6437d8b4c87f3066401983ef07f213dc394941e9ecf17e41fb86170d76194c40388550d2a478c7f1876508fe0f643cb86fb1fb11f8e1ec8fe283d33f940f487a91c7907a67b38fe52ec2094c758812904a63ac401b8619047e1f8c0f494291e55) (q (ReplayFast.packedGroup 6 0x7400b80fb137a253c45945bb895a261c1df45398ec605aca7384ad0736061c1df81ad118a003c00e801701f614e446588c7107a233c6e781472a7206842ba94ec8a7317a42eb94e70e4a26f44a744ad82d60efc46285e50bd2177c2eb85b112ce12043a88725095a24a44de86b700b2419c4d48691135912b6240816b0b3a0e6c0c385ba86370efc18d805912f50c6e1df831b114223144c7859301ca22fc65e84b310922074509897a863716c40b583bf035a231400e801701ca03ec18d8f3f2e3e1e6218dc0d7117d05ae18d84ad0a7220ac4b985e9004225c4464879312d6153c2db884925b60c640b5871f25ee0c7481348c99056179418d8973095a23142ef896d0f2a1adc348848112e217a42eb89690e4a1c74833482b863614e446c894b128d14e618d895c895b12b41df80e50a7112b629c84ad063620ac4b588c51192258426d8b8d12c9232618d88d907d241344b283f121ca25a2415c31b0bd2175cae0896912e21c94aa144ad863612b44158147063625b446283e90bd2175c45d896b096225c43938dcf204225a245dc55929dd12b6256896c905717942eb8539114a1a2c5c890648a730efc0d6831b118a007400b80fb1176035c79f44ad92c22f44aa041bf87360eb40c681bf0a72479a23cc82b115212b21dfc4791192580c18d88d9075a0efc99782e71219233e25984a51185232623c831b12ba0f0c99b88dc8f8f23244cb44798042003c00b801d11ea23f418d88f92e6a233c23c890707d217942f485d721ca240434187c712121c94b5f4479918a242c481890709620c6c47c83e9119e4394480858f2942212440e88ff0f8e24243cf845708f2373c1cd8ebe921723f418d88f909020e6c2ce89012a72278c484814712164854b6783a31666241a322c6450ec125260129016925b02dc78e48f1894a164428a851f0b6a513498f48eb8b22115c2898a470ece211c28a85b4919b214c3e181128f8f23fc33789088e571bc482b45bb804253921dbc74b28110de638e89ba86cb1e3c1bc431b86ca0d7c1db87c70b760c6c3958793260223345cb94bc919b17a42eb84810e4a003c01088cd11d6054c0d048eb8bd2175c392800f0bca00741cf823d0d1626f40f19089125923362ce87930b921be46cb45c78b3a171c29683b9173d1cae466831b876e16ec3e3872b063623bc2c9889311e10c6e1af80210bd20c6c1b285e5003a1e3c81488eb07460d84a719039073e08f2475d33f06c91cae1db85bb0f8e0d94462872b1b5a34542a7817d12fe4ce44778593112626b2395c72b108e32f4477472b8f1e06cca9989cc8b771cac2dd89c32a6627222ddc8c511d612c41db87c70bca175c2dd884711be115c2c888ef0d062fd43378da691d71cac466c7c711d5232638e899a8e571f1c240835f0bd2008418c872b273a26f445cd02706423dea3e3c3650ec61f1c1f490e5076e06b41b2835f118a007400b80fb119222e44a688cd01ae0fa4872835f0bd2008418c872b1e7a0c8c79948cd929223324a6c3e921ca17942f480210bae16a4b6587250eae26f44da8319204e0c7481b48b9956e22e2464c3e921ca0d7cb5e894b0e5625444de88c9129a253e06b8f3c929b20f460988ca929717a401083b506324afa3e3c36500421f1c679894b0ec623343c793de9297271c1f490e5137a22e42a783e921ca5a644a7894d1296163c8fd49c7925200844e3878f27be2542679c017076e06b400e80fd01f6231455bc0d707d2439439589bd1e791f1e1b2892907d243941db817d118a0e9455b89491b9a0e943a5892907d243940be89bb134a035c2d1845709524fac3e34ab78ec60d924a4c8c72ca620f21dbc365118a0edc4a48ab71252240c67984a511fd33ce1f490e5120224a44818c1312112f4e3c99620956f233c4a4c3b706ca412c17792f3030216bc1af84f1145625245e9859f213d25261dd9476922f43d4871825520e90ede1b2835f09e20edc2d4859d122e4c3c4a44917a0560ede46283b71206241c258854f19e624221dbc36525e6412c84e83b707765a5c48b8ab7213f17a42eb872506be008418d800f073e078c9ce8a80922f175c2ef864706ca0edcb6483bb261a42741af80210bd24bcc18d83e9001e005c84f808b2ada139c5218917232246c48ab836117220e7c8bc509fac2a0d921dbc5df076e175c323909d0bd21e54b4b87251b2d0ede1b28795076e574284ed5b306c9412eb018364a05723fc48385e50bd2175c24089090e4a1a0c480871d2edd232625984b1119140862aa95a69fe31c741b54bdd8aba427a4e5c903130f01644d2494983022f4a48fd0bb1e4e092c8844913883e40ba46bc2451d9522b687d911f048e461a40ac3cf01ce0b321b2c36512251b4e38e898286cb23141b288bf11ba1b4c4c3881507d254944bb84ab115a0fa4a5090e5130522b642492db198a263a40ac8c506ca22fc46e86d3130e262c258898f0a9e33ca369c5a90ab6427407288fd02b25af44e54487ad02546cb5a44818aa65a5a1b5c75f25b64d5a1b2c36506d62374b75894886d723144c584b513261d2c34893f1115a213c1b585bb130d0dae4c588c513261a443a593f111522054455882d10fe0dac5ee897686d712d42a88633081e1b4a1b2c35f118a3fc44c98365123e16742d4800f09e2005cb498bd286cb264c39889870a9e) (ReplayFast.packedGroup 6 0x97c1238ee49ba74b4496b8dd31f014e56187835ca703076c91b803b02614df657d80a311e94de6a328452973b2e741ad814128e14dde91b899924454d8e25c83f108ed2bee0128cf315f6405a679c02520052bee1208fdc91eb2bec47a8fdd04ae3b1257dcfcf15f63ada405ccf310154d6e5fd83a5164d3e761228f979f2e0c8c7ce53578076080c91b50df84be437a751cea3048a094c7cd4ea39d46091c7555347a3a61754ba7532da60a50740f1507b9faa1422770c24104ae3ba2767d32d2115202e4058ecf04ca59ca767cecf049a3b8276cced9048a41ea6e9d2d1048e3e226e1cdc31ba6359299fc2592c124d8a6f2c259063e3bea6e9cdd304b20c7c6f24dd3863e374a6e1d33f1b6b370c12f8db4a67f0c7c1328de4a673518c2c6532fa65e0cdc18f8f96a65f582c7c0532da1d6092c77c5325864636da98fcedb2116091483e52d78442090496b476f8ede4c6e19c833b1f194c162e985d5272a08f2975c20524954b9618a83130bc6006411e52d7866e3e3c1268f9aa5a33e447c782591efd4afe12282471d5e4ad60d58fc6a53f0b4c088810526f54a7616995dd04b2095c7935293a0b2412420f9050a50308bc14b527b8c1a1a0a935c187071525ce1da8972a4cf1d34385878aa4bb14bca775253ab82375c0a950a1a4a6428450287e522d142868509253a4ba407c9298331066a3f4448c9026a4bb0c7c191831d064240dc7e989191edd494e80f83331ed946e61c2929f071545a68b48fd3066e3dba8b4c33106663d92502d31b066a0cc47f049fda2d2281425e89fca2d3132425f8bc4a28b3f6418f9022a1433fdcaf5923b0016566a7fbc0452e9e175493e4f159e2a42848dc83631fed3ea684b914506720cdc8b487e51f51451684b831f228948a62ce85c8a44701ec0b7477f8b0e1dfc24f52198f2e172290bcd590f09480e2ae9380a263574c0b750e782b205c2466c8cd29413bd627c875a96ff502c5bf86ce901733cc84390e704963bd233ec5f91ac2202c33e510d8d7a1b1480b4e2d863e0c8c85e437b86f64d6a6e6d67f297536768868323226131feb5a92c718fd35862fc803107ed35666ac8109022238b26acce43020e3cc23c2d0131c9a042c76046e58f161b943c24d09892a138a682c5431a0a16142b8811f024e048ca0d84ef2dee3732682c1270a8636842a182f11ac2049c2b88123089617146ac8d9d084211b46858d0901d634126b0c11f1ac11da60138768a3f70094762900304963f72323c607041e191a8f3c60d051a474a8efd49d0b891d3e3a6874f0d6256128eec8512e9e53ca8dcd0a1203d454e8b5915322a146960e681cf0591454e1b490fa905720ac80549ef897a27bca9f4cb3876a454c6595191a5a616d28b2c1b122ae1bf28adc7912c41455e30286030a11454e4b982ab07c5023e005808ea29f14b4a4b51498aae49da87ed0fd22914466306958697bf13d496b4bd197a22f7c70550e38b0a15c40d150e1887e4f6a84fc2b90f1541d683a8e0ea13b361c70a84f91c0941d63a08e14a0cf17e435f865108e219ea5e8c46d17a1416e36d9606a097591c3f6502b89e613bca7c480f901e1ee4061502182ee054a7d8c5850ae2069a7d2c5350a4e05da7c5c04503513e1637786829e3f00f46fb4f098bee3b5e30c8634930f10944c34ecd89e613bc90c4ead8b0a15c40d44ea5809604140354ea18dde13a2700c4f309ea0dcc18c4dcd89de1012278c03709e213d404f91529b83186cb1a89af0d2d369e1218f089b2f08fc12391d31d41345668a8d971dc209447764d9784ce094c8704d159dea439c127911899e733cc12b825f048a41e2679cca91dae09047734ca9848e09647664c8584ae097c6e04c23a4a224642844be386725b4a5efc4711c0115b6304856c97a311bc7024b9f898a13246854ae389de2b8a5c6c85106e62a02599cb33098212f45224b339482132468447818a7a1e0424b4ab78ae6125a509ca131e36469423791aa94b345f419a91be9427284c8dd846d1e4d284e23584711e3d2146428951f1f0a0ce47d849e399ae0fc467a4851aa3e0cc419a8f8a8703079492e8850844f195404d964124ba089a1bfc38106fd2736b8a8eee938f51acb3349bb8e3a2f5a4dac5f30c2e21dc9fb8634932f1b9caaa4987805a51b210dcfb5043523162cc88c492ff00d45f1497382ba5ca24b8c5f92bc525b62c88fa4929713d44a5496b84ee4a0234dd41d1845117622e869a92d31c2c9cb4967ad6605aa4b2c2812d1925861479164881b02bc20641fdadce07f231ec4db0c79209616a882484370f2c10d495d8b3232a24a8c4a72dad253e2609216929b1304914494b8a6a5bf2486c5972931242e0388c849213166c5ef490783f20d6a481c59f081523fe04d969a91fb156c3cf48f9808659e4ac88a9891eb096412f8eb091b3197443a48cf894a29620eec1dd246e174c004823c91933ab41918ea48bf717ecb0e48c58952284a45fd05b117e1afc3619058917f405c35d901481031574040817091670b64933924c90570c7c7e745dfa0d23cfc23f90568b7741a482b86bd20c914e65a7871d169112b62ea9376877f477c2a0930486f31ad4b6f431b86f227120b5c31b0a7212b40b5839b030e0efc2dd85df0b3e069c05988ef11be1c7c91145df82d6530c2f485d70e4a0efc29c81ad118a))) (q (ReplayFast.packedGroup 6 0x9041228fd329223aea54cca99053934be55783f1156134b60f890869a57152c38e84fe9a53131c9e6456f8e9215ba11ac235071523ae25288ea936b1aec4da4d238c361a5a2b5d6cd0ad5348683c95949953097c6544997824e265a3f1c5710fc5344615c952a96770fac59d4d0780564ea266ec4711ac1236613d88d892e300b44b8469f80861fca22ec4cd08b91a6634f86990d4a05ac2f744758b2a11d20f4c03703d114ee27b97188873157421c41578a76055a665c5f7280d331e30496e2996f128ca7d4b99a9b65a7c0828b9898ff1cec63f4c4b98961142657c70f229132ae95b908698ff14f439a93fa98e311fc6e04c6f820238d230fd1570c3d318e1e592a6984748142434c1d8e664be25e0c3cf0d552ede22b8bb69677175c2f48b3a902b1a9c40a4bbfa6161e2a3a7c3eb07da0d42355c74f0d552ede25193dc976b4d2c8f44b7d870a553c1c54a23944628dc2444499893205aa596c54909462cb25b0c16b2b052cee34e83ed298e05aa58fc2651d752c660ad806f02ed20467e08810831b06341e194ea89ff541427f4aef881e128c9b4494f85ee253a372c7390ea20f043724aed879e0de4aaf816b26f10de61e7837901f215040e04aeb9ede40b427c90368f131e7c3c44ae7a5ba16da358c6b502d61ac241cd2b30b1620e2570c1f12615253e340863f0e09220e4a7888316152a4e83282891d952966364904e948f19cc2444a23946e19cc6a449a3aeb613924d0c5870b120e222d3c2f3269115962c987490726464228bc1b3108e4c8428b851516f9121616a947e86a3127c0b542fb99ba0bec2b28b6085f70bec65783511a5e1214694964b1a590bee66e839b06a212145778c7107524cc41ef87290f2a57ac502830105f6053491b456794b245f41988333216624647df435195de0d446384565a5e631c2242c48516c2268c4d08cdd25ea2bba242ccdd15de24a45778dd719ba12141cf8cdd1a5a1ca438f856505c244741c98caf266231c22b2c2d307b60ec4638448599ba34ac242883d1a5a3074344867105aa34b4394871f072e44f41ec9184890b3374577855b2a16337457784851a5e456c2ba976b18e112166958aef0ab6169c69687470e624f4cb148d070942134c31984851a450ede2b383b6883702149014351add62f021a7c34f06a2106a242c4790d22103c9f643b78aca50ba1d9c3b72896166c9a983b31a6e16c4b0a805916e90ece1db859b26a61a3426984850766082457c43b39446154c2cd9353076e12141d9840f18b6519c57343b39446154c2cd93530d1a0ecc1db8485148e115c398874712a21284a17868f05fe316c1d8939b024a4e7a523caf328ce316a242c59b26a60edc24245a180b22c62242ca8f08e74d7c62d43b787661a3426984a10b364d4c51183b70e8e1c7c3988485148e2a4c2cc84730eb62ed444d85510c661682549c731176e2efc3488b7e948f12141d983b70e3e1a3426984a10aa6288c523863315c25124549946718c1291e398874716fe1a4452385990eb6226c42b87430aa22b86631946715c1291e549946718dd12161db873107661c7c511859b26a61a3426985530cde291c5758c61090a31ba575d46715271cc45768adf090b15443198484948f19bc398871f176e2efc5d98551090b168423c43b78766166c9a98a230362512c2a98485152619bc5238aeb076e06ba575d44b0aa6519c57b4a93890a0ecc38f8a230b364d4c4a881b12896154c549946715d618cc8e183b1291e46249534a93a89612149af8a92948f19c43378c24890b288ca258485157925462cd8553277e455c63f44738d221d1c2cc866f08ae291c40d889508e50ece2a983b3178e2bd4a338c768767288c2cd93530aa6512c34684d307662c7c4a88b3b12ce16c42b58b1b80b22c6a59dc59b12ce16c42b5973b00b22cea4a8c59b26a6288c2a9944b0d1a134c1d994e7163d0edead48c232b364f3a1d9c59b26a60ecc69a85b1161a4b0c02c8b728767512c511868d09a6259c65583b3076e34e42d880592c2a2dda1dbc6330aa223941f3895087671a3426984a12896288c2d88d211a1a344434883b7115620b4aa98c6b01aa0ecc02c8b5a995717641608c7e92a32d8c4a88b68963f332c6558cc7196e32d458f8aca8363154c63381b118fd15be2b7889f26c115ae2b5839b075a257a840c5e70bb24a12193c1d103960c9a442c139006e04da290c6a901d2135424d88850b12148248bc917210609248405083a10642625f1d08f20fe09645f1508f863e0c8caef4e2d9c5a425419c9160a0ff3b4483f825f211d019e2ea8066a6574b44ae54c87819602142ae9391190e5cfa96bd5c72b894b461908dd29db35aa418f83231db143ee02686192ab139a673782491cd10b7616e962c9df314ac296862a9b4f369c88f932b1df105a60a18168a1eb10943b44da79b4e43ec12d8ee8a10f1a741645083922e090c8415081a1ea090488a4f939f26420412482551fe942067e782431f993e4e7e98ff9048240324a9cf932102254c88f5081a9e2090c845507987d60fb424b816aa0df4204968906f0486097483c506fa10e094483752d1a10254841319720a1f30fac1f6816b09aa50c2773c0a304793b9605481368d3b1aa40b5869c9b4f09141218f0e9a2b34547728ee7048a369a773cee521f2096c7734ee584ba) (q (ReplayFast.packedGroup 6 0x6c60d885b11152584c3fe8a7b144f016457b48a9836216c455e933717ca1ca4574841d088e22a438f915b227a4664abe8a2722ad2ba699b8be5157347a4322c05918f106c62d881b1083a111c32288a92c261ff4a2648a995764cdc0b78199144a55f475e86731a65191620e84470b6219c432296130ffa55f490146458c8a55fc4e94645915219120d8cab903622aec5f28c46957316c4b0987fd24063424503cb8114c906c60d889d30c8b2f940b7883d028e5b3a0d8c59d071e22a40d8864491530e3c5f2816f028e13fc17d8beb0cde55f23fec55b290506c6a3b81b086df1cc43a3871f02fa0e94a5888a711521ff496d885706de281c5b284468d5f2ba456586af14f1191655c8ab5157619144e984c7155d19164e98abd152a2abc31986449a133dbcabe495180b20bea0d8c68d173206c44a88d09117d4106820903c9d7b403c75e810b1c91527658a964317290dc63a58370a107420c68146458ce2165c3228dbea107420c5a75499857a55baa4bc71d05f525064a08b2a874308fc1d0549581d6134ca224c6b94ee0164579492d898219cc4964c4798d631dc6238c82a89f2dcc02c8d34a89b2bd402c8a7899ff1e5c23ac59d0f1a1e4c2d88cff15ba58a449584a109a23364a338ce519de060494b84572dca035423a8cf699ff1e4ca26855b28c224ac2d8838f11ce4ceca7f944f00b216645a18b4919fe4af2a27c2fb289e13fa473c8e7169d5136a268793071e525426e93d302721a34073946f81ca44745a18b49168a1d1ca3754958f26208ca4a48878b2a221a411c38f15b6275c5688599104622841ce8abf26c222549748aad276a0e8cb0948238cee1d8444a889f25d2208c9da88c507462b4c268945ea92b1e4ca48c5b1246d523e7219011084a405223acbb708ea20a2a3fc55b28c151de0cc8908a8df33fc39f546d8b320bea27fc54b0e3a165c27f4e95821a3a52a35cadd15b64b3456a546796a201646725237a46e29aaa2fc59d23b214bc2e2544d85d6513239fc5970e7d5116a22849ca89b1e4c37d9449ac522a0aa22c49b0a5615cc2e25203a406273a4ffc4bd146527ee4fd889713fd510e25f89fa9cfb504473e543d8c1a0a3c34551658a5a4592a1cc8cf14bd45e6a1c84b7094a333a8b6c0cf0d11445625484bf19d13d4613e8f0c9e9306ac09d4f0582860c4a73ed1791cfa10948b64eed9dda3d44782418982be062224cc3eb07da1262776ceed1d2d3c167a4810322293bb677681091e094d1600894ca9ea3043c0808f509e1b028c9a24ea79d4e3c0c27c8f0c9c6738cc7378eed021a44523c0c4970f02105ca4a543999a6128c67453fba67a4fea0bac53502e950debb88ebaa6ff00e49bf53f7897e2e92430c86127ee39ba939d2731c8d17ee12685fa9b8319446e051ad8a8246b20f5c619000a07aa9fbd3f72229030e061900ca85f107427445fb90d61f442fd52739d7603fc79a477d8d7e49a235bc05524e5197e01d959a8c4b197c312877d0d6d4d769ae959e86a317a41f686b106a12cce2638b32a82350448b784271cf5506e04d880ea823107c2108e7e9e030994780540b884a332aa03c471101d4fde0838f489c6738cc9fb51f3a3e62d1a9edc5af2e5548469dc921083874ee40e14e338222042c782486190c239f40848e3281874f6c79a40bfa4c60d62001c0bf0006030a9bfd37f01155006013806aa7f718aca4a53f79c4a4fb60878e4ca7d7060c0a953df822240ba6c0cdf31bda13e46c053dda4925692934d2692c814f6e0828e46a79f11f49dfc41d09c5185e30b861b219d0d461f58350880f10742034b9f884a2e7a941d5732c71218608881051ea120263298253250518d630c863510be218493a880903d600041fb51cd8ca63c26a6887ee8fab00ac3ea8d069d4b10f492842dd8d9a0b723e9c5f70c323c2442f886124ea1f4c0f5800123992e7e01685f51d4a555cb1c4a419482294e25f8b9e919f233c529539f8c3218d49cec8450fdd26beb2089af1a454e6e35d9636a7231834141969ca5434a840e2480f80625a6c1fb446d8062097c238880f19b902ee086846d01754de611f862ea6d71c8c2444a41948212f4ba351f18ae647c29b4c23f0d11290652984c314814d263059438a643107427052dd810e54943219578a4c349d493052b7847e034a3bfc0372eed1a96352877f0f050c1e11f8306a567534c8c1528589722942561c059158548de02c8ad0a40701644ed51e996ba2dba3b0c5990ec1470e5a2866f169d2bc65788ce4a32333945788b44a1070e9464f4d33a32234e2578c3a51929291e8418d4f148e34ca53acaf100b229d2841d083186e19bc60f5191996a0e945b1515b8ce219dc69b515796ea0b544fb46658cca1d5a7f8c7310e8e3fc28a4d00720360914764511d81ca2d3a84cc0251eed42560129032a11f095c7e94b1fa0662c7c7e950838ce219dc6984fd5ac4648dc022816e8bfb17542fe4fc18aae48147ea80a6920f1cec4834f6f9ede2c3433b8af29edf19c43398af492bb257467fd36b137532be18f8eea907720ec338867319c520ee67f867719c11436b1983de88f3155c657850c846b482411a43b78e621a4423c840f076d11e639885a50c6611e4207883a96cb154431983230e852d765bb8b7516ca42d45ae4e35a4c64f2a6e0c61b03d626bc34a4d61847e) (ReplayFast.packedGroup 6 0x1ef626284bf19991d0e2c9891b096254a204ac3cf284a0252397d00907b23fd2390d2d319791c4601290648b8f1a9c1dc91a50f1e1a9c9ba83b929561aac2ba916486df47d448d41bb8cee3c9200ac36f0b8e06ec00a8711229e53ba388c8bb2452138c1dc82ed18e9171e1b781bb002a171a2b1c2d5016e035c22b8117104a1ef42b18c0c8a171ad44ce437b9c5e38ac1958e3086df0dec388850b002a375c2d8872115a22b6c02c836f16991c8600a88ba8e2306ec00a88391bae2ab2285c0151bae2ab428581ba8c97152444345399c12385c2388d72890731bc71441bd9d1238a42388e8e837706ec00a95c10e5253bc297839f1bae14e42d881bd260211ec24182fb00b2288c8e595472d4d120eae087292a8612243908f6f239506f63948c4520d506ee00a95c1037600546eb85390b6206f46728b0500b227dc9e9930116b906f60dd80151bae14e42d8838f24064f4ca3741bb802a53bc0c0852f0376039c00a94ef0a5e06040de83a30ab216742a9864b0a720e3c41e8729188a46bc2418a5507e24b346724539802a570429c46af9efa5df483545398a7200546eb45398d5e14e458246af8d5e00542d8838f0a7253bc02c852f16061c4444a92e9276a0e8c8ec8a728e2316643a3871f0ebd14e635785b100b214e400a87292a860054a77852f2b6229e2357c0150e520becaa18af48a7300546eb801515ba22ec56785392b822b5229cc0fd15a216c456d90b5246e208c56c448394924b3452543b787961aaa1bdc0152b8106c67b18101228505e61758702802b00541c781b102f20decb1484dd2de50dee9e98acf15a216c491b84830abe0e8c569840f127e157c5698add0e622ffc56c881f28d500562ce8179036216c400a96bd246e236c0c08aed006e50fa00ac01506f614e400a962902f206c42d8838f2e0e24ac268971d0d5e239ca33864f257a225444f92e9100a0edc02c919127691abeb8e8065252e4cdc06a83a30d5e193c446875f112a227c97488050e224ed46618cd88e2333949f38c948d5f33d466b8ced165a338a29cc179002a156c2d8838f12565c7495d88e728ce1d1c327875f113e20141db80590a720574629453980b2333417d935111c50ede29c8b44802b05e40d885b1246e00541db464f8b2e51b229cc53916922f5c5a144ff89a64682217c4570d22220a00ac59d271a0052209c22f2e050ede0bc879686f758a42ad859d03625d0c872928f087e1cba00ac181002a005cb96401583025cb49a28007002a014c908436f885e2d120bcc3d50f260dbc0bc8b0d0b624cdca27417982f20dbc3c984130b6231aa0bcc36f0f221e4c1cd838f29fe05e46478d4b0a96316ca87919e82f353fc394879306de05e41ea933707360e3c1bd8cbb16d60e94821437b89fe051cb658c5a86df1e441ea836f06f62c442d8933716ee016469c437b86de0e7c3c987910c9e0dec1d9871f0e522aa4338843486f7193c1cf839b0f261e441ec81b106f6193c1b7839f07361e4c3c883d9036201942d8838f0e3e1ca41db867108f644f455e82d525e6480a1dbc447142e131c1db464f86de0e7c1cd87930f2206c4032838f2c521284a7f871f0e520edc357867127a6020c3ae864f2a6a1c4482e46afac5212841b7839f07361e4c3c883d9036201941c7871f0e520edc338875d0d5e0224b11847b211242e489e8f0d04ae3c92357c89d10fe193c41e8d190c6636fa327c89f100a226c9e684ed028e5b2c63643b7888e300c61a93cd0e92226c39f437b8d120dea1b7c3d503620dbc9e983b309060edc327954907361aba327c39f076e12240d8836f0f260f64041962926ee04ac23d88f4876f06c41ea836f09060ecc39493d3073e1e4c1ec85b1071e0edcaa4847b0c9d120ea19812528bd11d601c9506876f0dbc1d993d307360f542d8838f0ab658a499b84a109a611d417d8059076d0dbe2d8836f0906513430fd2f31575120e1b783d50b624cdc24194ff05f601645b6448387aa4cdc1b7839b036216c4241808916362f1a241c7210a96120c02c861f1969120e5b1848316b5187e02c88e50c6634321b7c39f07361e4c3c883d907aa06c41c787fd0c3e0dbc20e844708f619c41bd8729107a0b5438f913c86df16742d488a913be2b141b78a728c3f13dc39486890e850dee2ce85a909de154c3468c230c3e107421f8447229a5ad40cc92ef159a0dec40549df8aa6308c30f48a98b3a06048ec80552e591ff61cf85b1071e4cdc23d94ff0e521d0c17d8a37107a0164b53974b164d1d0e3a3854b0b2e1c7439f8ff1112a18cc974844727e619c4361913c876f2d9c1db8b568c3f4a3c2778093011a277c02a861e88eb165c3a3854b0e7e3fc444a863325d250245aa94b1194910be5a190b5169106c60d8847528fe10bc9818aac88eb06c42d8842f2d7a48da217ccff036311d42d8838f07aa0e6c1ec8791073e06c49e983b308f61d0c21788a88e8716c43a18abd2c26289c8f447438b62156c99b9483157110be39493d30b6210bcb0987fd2a925134327c7470e62281c338871f227a1d7444a889b25d2215c9f886c30e8510be9e98c4727a616c4217954d2a921d1c55a85970e7e3fc444a864f25d252c4561442f8b6258a499b816f0942051c27f82fb00b210ba0d8c39f0f220f641cd83d508ea16c423d81b11153316cb0987fd18d5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24d45fe84890e920e4c5f6935f02ba0f842a5890d233e225444d814725d205bc0b994b100ca157461d8c15196634a43c78c36926b2fb455188a107364cc41d483df05de24d414f83dd0f2924d64b987949213016460f48f3854a0f721b8c3a506e24f9a3e7c59317a91f361f0859b8b36005448487cf2d5a24d4479814f09061f3249ac7cf0b36005447447cf8f9e512c45047cf8f9e2a945bb88a08f9f24242a986b914ca1f3c499c8d311a20f9a484c5b100b2111c20e892715391f3648481a087c30f846178935126622843e68b2725ea2a823e6c95107c322841f08b2725e62faa1f0c8a117d6256441e872905f6122438f87cd0a9e0f845fd839313de2bf461843e185f60f843448a3720c5256624485930f9a25245fd875117d61ce46a28c0b0d6a309a4a4d53309111f362a78c350e6225243e684889293122461a81ad26b62fac45085b10e3e1ca483597350f29239616988e50d89251e456824304ba442247bd5f911ee42ec128907c91ef0924131910891d3053caae46c18d8244ac89a86bd226d1b0647486c70d8244ea474cac522591b168d986c50d964702472c6c30d9a46da46bcd751b952296452826304c23b12452ceb104ce3f7243cc8d720111ff61d88bca8ec725241218cf28e9f3f8cacb8241201119b6336825504c6405a336cfcf04ba3f7230fceb71d7609547584521867241aa1d6c7230ff90e7e3778f488733481483d42f9aee25794a1b413f854a0a8c3a740e19fc641941328eca80fb42f48e582651e5101d61d68075027e0be403e839f07ca033c474878f1f6e0e8c30f852125e603841cc816b0cd9187e1cf80752e82187a336d37317c9187e03e83ad14d101f63b18b370cda21e430f8075114a051c17c839f019e3edc09f83e50f1e23bc5888a791596153ca5888e5114e18b48fc92cf16062aeca3c814b26e601f4b9c48798cda01d43b18b372e762aea336c39f027e01d447482f907ca1e3c4528763166e0eb4ba083a3019e47c47db958d255605ac9b995110cda2af43a385932b7e2ac445184b7155d1d8e59b813f00ea0be4a348083293e0e7c1f280cf0ec610dcb9386f50dde0874b34805b01524b82367c15d173a0d4a1d6cb97027d0e661cc83ac827f0e7c09f4691894e29cc34888790d9d02fe0058021028202fa0d7c0eb16c104fe47b8075114a0be40678fb712ce16740d385890b16251c09f93d307660f6c0a98045007206bc56192cb043d251e2ce855b26524c5247bc07505f20f6c33a83e48c8b0ae409b45a78bda0d420b0c161148229149428a5e814f155c3ef95a92b36029a286d5a92b1e0a720b0ca5302c1104e1da89b885c34d7c979886d2d4e54520b0ca491a3612ec6984155a7960584a6a81550c62104c104c0d117750556a6a8e3480eb01d41cf8c8080eb0b841cf82090b3a452c0aa895912ae2aec5c0855b0b4e4b8403a8b9282ab08245cb8c5b0a1a16742d8839f0c8a28ac5c094ff14ce5b3c0a3960f2a72169c0aa8947273223da533c2fb00b22cd22d3d60f02b6169a515ca6700b22ac24fbc05916dd25569b18ebf09f91e4603a90a08b4f27dc5ad91fe8a1b0e7c3c8448396ca4d02179cd53090604140858e9a84130b8453485a704120e7c55e8abb0a320e8c28642e1873e0b845154209873e500c59b82f307b60e8c10485a712aa2f9664494fd0c9e31249b0889525d24ecc64549558a9e08241cf82f307b60e8c5f29523144a32446268c830b1e255463b4be5873e0bcc1ed83a32a66146462745a7873e169c59b4be387764cda59bd403073e4282534cc7300b22cda188c3331f9108d603c8a6883230644904928700460e241888234978f5d4c66249b9802a4fd23c8c7911371143628683da977f14ac29f817690671cc438e883327692ed62c8858f05f52e061cf80d1029a06825bbc7932b812d960a794d527b247fa5b1c14917692d7695c953b06252d6e160832696af40bc366903096ab44048aa4b3d808e2a62553d1211d0e042c78b41918322006455343ad875a257cab0956f045a227406896ec9677036c57946458c8a2cf2599c59f075e3d7ca07947b02962ad22b5c59f263a15ac2979696965b40e4538ca711ef92c6e18b94f2960b391c72a87591ca10d460b580eb06a1031e06e80c7045e5bea57ad4cd1551023e009808e95df15f43c543518bae0d42576c3391ec91216264848495d33844b418aee93ff13244ff4ae7abae40a2566c03b1f712b1635d912e958750b40984ab99cae40740858eca956b14b43999276954f08cc8dc4a99a4a22a6253dc1f1056e2efa1e3c3bf29320f1a390c5930e4129ce2538aa68ac7129c2b14a5586064b7205dc42101751f4e12087d290fb152443e4a4b89ee5382473c25f11cd141628290e0893312649c245c785de171a524c0fd1665289e2f9939a902b0bc440a4a23802a1e7a503c25f20cd1dfe08e877e93ef005497649df8bda2cea48dc2d317c523feb488c8691cf365c65448e384a623fa103c56d2ee507a610381e891530054806467d88e219f244ec0f902d651923aac7551811221ea8e917b1da5221625b8a30908319942c6409189aa21040759705110a106404848838966336a41cc23f138e45ec47a48259d9e3b8498f48239dd2099483e47fd8a8e1ff240fcf9b224e13e489e47fd8b262b9a1dbc3b70a1605aa1e6c3cd266d) (ReplayFast.packedGroup 6 0x5ac1f480b3172226ac8d580b714260fc446584cf899e266a2d3c0750102169c4658763016e26aa3b1c9bf0ec6272436ac8cb09925284426887f00ea02042f285d70d0a17a4392800f003a034c5c88f250e821b523b1c075010205ac1f4800f07da0fac00e8cad03aa1e3c06989ab1196266c05b94ce8c7b134419345418a8204fa0d8c1b11e5118560c0844685c70b8c04045b780ea23d4040458f84c6422a2a0c2e703bd13b603a8081001e175c0f1880a89131d8c84a4447802a509a1f0d71f010104fe04080a1027e3b4a14ccd15053202021e3c947115a43ac128913e87770c741919036875f2ed42dc43278d5241e214dc02520663fe46b0900c81430a6c3dd8081864e020405088a109120ebc0ae935f07c21ca438f956520d6051c1ea833728e205bc1ad93571fc10ebe24480a12a660204450839b17c10c9e276808107362282074c1af02610206244832707c20204074815f830e4d02074c32707c202040a7859f26be2d743e24081864e0f8407480810142274446988d10b1e299407293730026057ca3c859f09de061c5d083af166651ec5f343278142476c42491f9064e13dc39495ea864f0284170c147164903a604080e91286285c554832707c21c8c1704327a7765bc2170c08101d2285c55480a109ee476c4488849028e20748fc92db034202cc0658c2517ae111c31e8c1881030204450415faa662a5a040c489010203a4050815f15524b0cb6683e1277a300a0afc08125e62f8c98683bb0a82057ca1983c71a222a5c1898f148103028404085b70f9a1ce46a2868f0ffa122465e884923f20b8408d83270c2a0282170c0a114ca0b849af83e08ffb16dc04087cd0e724a2c05047cd8b6e020407e88a109120ebc1ee818701422a549a083e10e521c7cab29037028e0cf40d08d3f1fc116de05085b712922f823e2cfc12a6d16de2db84ec8c2b21b49af81472aca0f822dbc93b010113b60508949152d0c9e9d28a9e810303a455484ed184a21248fc80a10102306419383e121ca5d0c0a7838ba9660682193c4f717ae0fc49e09769068240b2040c0e9165e2aa42768c2510924b6c40e8943128a028424183e1064e068405984892aca111c0748aa909da212496d89451286120c1f08489121a300c0c381a50aea15cc8fc80a10a8e30942c8872309f60fbc0d080fd010250a442c93e3071630b41d193aa810315740408037008214fcab6844b0dea2cb2276c0e901424e9c61244478142164c0748c3f1eb212f423b85611de903a645080a1088e153c07483e10c2a053c3b284890b2616dc38f8af5108e21244258a9525d24b6c42b8c1109da2a9230ac0e907c2167c05084890e8e1f14ba18fc108f21c6430a47c5888e0284244859311261d1c07483e10b3e1f343e2838f034a061c54b47cd8e3e12223e2d2c10141111e22380e907c22994ba187190b3e3f040a780a1091211e43a38615a5820e3ca9b45b3829606ba2c7c1810b3e23a40d381a511a623440a58924888f228407483e1258624ca1f3c1812a7a05ac1f3442d8a9e5a8a1d5c3bd120e4b8a074c8a10b66111c1d580e90142163c449842d17ed16ce1d585b302ba157419381728b67111c1d580a12ca62a5c216c39b075210b2223c3ab25e603a45908447109247e453280a102ba15744708172888f476c05043ab8756111a2cdc84b10ae212496d884725d2524a223c44717c22824050858f11262c740c0953d17d212cc6098488888f111cb0a8b1c888f02842c7859a87570e6c1d5842c81d302842c780e90b66212c42b873117de1222074c0a10b1e03a4223830509121854adb451f906220d4974889b0a3d1856423884925d24b6c28f4447888e02842c789d11102212496d84891496559419992f68b37529c050444781d2111c24480a112625592223c0a10b1e111c440884710924ba496d82ef0912147e3a393b5232a1cfa223c44714120bbc05093310912592c5054447ac062c7422384eda4aa4cc2223c7fd0f890c9e050814726d62242074c0a10b62036c61040a181d2005424488a10f9a02840a38327242a0e8c216cc0f07b50c9e07488a110520c9c61f892915510c9e07487cd091202840a384ed23f2222c41b8817116a18542238829098e2fbc5f98aa90a3e156c2169482814320a40508aa91052028407496cb17e5028607480150b3a06940c080a1064e5b2c58e432781d200542ce81a503022994050c059153a03a400a88b50b3622842448729064e06842ce81a50142060ca9c87cd088e2f4cb658dbd10661f14319893d226122d60748551088d185607488a1088e20a42ce848912120e8c30a83b326a60f8445a893512821c7402c8633184a596cb67977517f122d62ce80152b12517c09094328c2b03a42ce8015116a22dc30a8181143d242648480e91142167400a8935030206940a3893926a624da49cc0e91052122450b92150f9924de07488a1002a16740c081a5028e0ecc1f080e9088e20a42449215184a42d461f493581d22284223859d091227a459187cd26a642d4595490981d222840d6890915661852484c1ad00b203a43e684471052122461289410c6620ca414c8a101d21224a25953081d32a8c49a8a11126e24e448481811a3e4a5cafd8c1f182a035407483e118522edc41491f9141a2f5a484c909165124d64508aa3126a2ca49798bec926b)) (q (ReplayFast.packedGroup 6 0xf4e1e98fc68d0b3a8c7c845e59f8a0c8c7d143d38642457a1c8d07f221e095c77d41f980ea0e6c276401d87360072069cc5b0ce619c463b401d872200740cc868507b2034c0f4d38b0edd034e342801d03320e4403a80d305fe52dc1ec81f881a71a141ec83d3003a067c0cc85e5072207a4069800b03f348ec3b741e982de1b3c0fc81e881a70f6423d801500ea02040128a8d15222a1c5479383025a3864069468580ea02042f2847b15f517b619d908881a72f7c06993ff00325cda2f2c01d07222f7c23d807501024abc2f191f70016216427682ed1ba116deaad970084cb17b4132913d04ae17b21cec9b31b6a359200ec47b00390e4623d8075010216dc8fd847b0b6e0e741ec8390873b01d4040839d2b9516de03a808108f6179434282a5054648cc00a85b68bcb01d434c82a5054648cc17685e48d3301d423d80810d321b4e0cc88f48d3301d4040932f0d321b4cb04825f064236dc2768ed08da701d40408f891af6097c27697008d3336e41908d7c8d0b1a140cc86990da6099465746d3863e443a34cc2571bc91a1699f932e8c7b36cc6428d628bdb3c9412c8ef68bd32a04b5481991235179600a975b13460d447ec45d792365aa22dbc2ed2eb6268c1a891448b4f479cb8b862e8ad73b6496b45699af235dc03a808108f60e6c7ad84ed1d32097c1328f4b1e82150617381dc89db48cc0518197033e4ce21a8c4ed06a2150425484b31a611506a1c84ed94ae13b425884b514a113b652b8a4d07d7132469243519a82233c25f8d268583009482841fd83fa236c0fe898d03fa0d4438f82c103960744ba1898107d62242267d0091fc6092c765448184823e321f6d74310790faea6b902686a30f5c00a835087d31bcc05042df85be02021ebc1fd13090c9e0e781cb1f6e54740404295852a41bc04041fd864e07f41ea83d900ea073c0e683d721020b221ebc32703fa0f6403a8081039e072c0e895cb10160e760cc92d083fb0c9c0fe80750102073c0e581d1104a0e460cc909283fb003c1938075010217ac2f381cb003e003400d85d903a20f4c0fe895705de1a1462d867122be0c7c85d43518bd6072c2ec81d10e4e53ca193c0750102073c0e883d7070a0e442f381cb0bb20fac1ce832706a2454c846824d24b643fa1c8c397072225ba1ebc075010217ac0e781cb03a20f5c837929b29e50f5e03a80810bd6072c2ec81d107ae0fa4a79839707221cb44b794e711d90fae03a80810bce073c0e585d90d1641ba1f4c1cb03a2428c18f9150873b073c0e8838505ce243a1a8c32700ea02041c881cf03a20e140e583691f510c9e03a80810722073c0e581d121da0c7c839431ba296020216ad50d010106ee2ce80152ab9033e067808082d7003c0e794c88043003c176807528d2020c97081ef004104fe0078015088e06840a691fe80fb0e740404021843a4e3c10a4017801e51a40418149029a0664634400f801e0fa487288dd0042003c2408017139500860108cbd10924b6c00783e921ca01d4040871f2d5e237a010c00f07d24394477401d80ea02042db83d901c1005e00796970a5e167c2f285e90ad64c343ab9450801f005c0b583e90bca175c007898f137e01d4040868b135600743c989c91722259c46594bd016e24b478c84cb07e2266a00ec01702d60fb41f5801d09a250c200ec00f131e01d42f285d70d0a2e440dd400f801e007400b8075292e259ca5e80170b621c7402c861512010076369800f802e05ac31e801d002e00542f485d70e4a003c2f2896712f61a0c4d488c300ea020416a96c1297a150489e401d802e00542f485d70e4a003c2f280210d06007403e807501025b048c28967297a3c9409f825b03be0b9c89e401d8bae17943418017002a05ac1f4800f07da00748d38c7d099647b45ed907905620af439e829904222b0203ec98312ee42d44c54021802e05ac49784d120f21a3c010807d0f26260c4c9897727e64b244dd407d804205ac00b84d10bd2175c39283e90bca46bc8df846b23961a2c03a968a80434e3400bc16b07da005c010898f130625ec38e896d12ee262400b898f13061c744bd85e90bae1c942f286830f3e4c5c4c540219396277c4d2831b138a005c2f485d70e4a17944e186830f3e4c5a00bc017004258544e54021802e231c010831b00ea02042f485d70e4a003c2f2801d134a034c34580b71e4900864e28075010219dc4d2401780ea0c9c03e96c1002e01d42f285d700fa1a142f681bb06a21e5200bc0750bca175c03e8685064e005c3ca96c10375005e03a807d003a003c06985e50bae1a142f4816b0042005c26784ed2ce21ad47af8d45062d133e03e80750bca175c342801d001e034c19396c103760f642a041bb8bd2175c39289bd239501f61938075010217a42eb8725001e179401085ed003a005c87c81bb0d321e3c069868b0ad259c4276830103be26f403e41bb82d60fb44c481bb099e20f49f088c2899f01d400e800f01a615442c984c50b6a212496d84cf05f626b438e8dcf1e224bda267c075010226f4abb41bb80ea02042f485d70e4a003c2f2801d11821f1c069868b132a02dc0dd4327899e26fc0b589ab064e133452d899a864f0c9c0b544cf8b4e26fc03a80810f2a27243b186d5139217942eb868502d60fa45c889ab235612f41f884cf23751d8e2f285d70d0a) (q (ReplayFast.packedGroup 6 0x353c67c8c5b00ea02041d48cc1072a1d249af8d430a96467c0a3801d10d90ea667c839b19f2316c1d483df076a1e52460c9d90591227644e8832916f32840404673877a19cc1de954a802f005cb018473ae0e1e7a00bc905169a01d4040801716e25af42418b7516d62dcc3a3854b18b65b2c0a38397233d005e5a6801713e62dcc45b847316d6316c0ae83b5168251546098147098a05cc2ae8b58876b0ed4998839b11e6351245bc5b10f2922d60fe840e890700541c5d74321ca053c241838a915b36444568243048236ea456cdd5049236ca452c25d1e41224675b825d1d89207e448881f04b6097478c8f2509f23aaa40fc81f04ce2732369c0750da60202450c1c924761c6a44dd27527b922467cc8ea704be3ebc8b884f9230919b60cd907086e305f41b84091994e02421d5c66d20663f4c12c900c801f003c1d54155801e0552241c00f0905082600782088323003c0c84631801e18c2077c00f01dd222e0078d469103003c53d45c7801e171a43ec00f27f51e06007878090f3003c5704875801e56d241ac00f27b520ce00792108387003c0e14823801e31fa40bc00f17811aae00786aa9027003c6194691801e5bfa344c00f277119d6007896282af003c0ab4673801e283a319c00f262918be00793708bdf003c65c45a7801e32fa2d0c00f140115ae00790e88abf003cb914529801e5cc2066c00f0199147e007926289ff003cafd44fb801e4a1a269c00f26e5114e00784528947003ca2d4461801e4d2a207c00f25c10f5600792e28767003c99e4355801e4c2a182c00f24890bfe00791fe8477003c90541af801e17ba011c00f0045056e48f92ff049a208a08cc1af0232005c57b4119876606bc17d815b023201d4040823b0ce2193c3a387310e3a0d545f7423bac2a16c400b944c835f056c08c9615076600549e99769156616c403a80810ce612e40d783f10476204c85a863310fa103c02c868909fe2da211dc81d23f225520d7c11902b658541d985b113ee18cc25c8075010219ccb0a83b30b621cc402c8b6d0e8e2dfc348868f292a2d9a0add3d3002e2b7cb0a93d3002e0bf45364119ac2a4f4c55985b102322d6402c8d0a823304645598017035e056c2518af2835f16c45599615289d056e03a80810b620ecc559961502b6046400b864f0e3a2bcc22b8bd707e219dc9e2415b9a9206bc17d41199566005c57c8ab302b604642d8855f00ea02041cb944e835f01645b5895d16e9056e9e985b11a1e342c2af805916b104661d9801527a65da4559811909a634f47b88d2682332acc59c8075010200541d98ab3275a15142d8944f0c9e056c17f83db0746046417d8d370a3e1c747f8891309f5046602c867716d604645ba415b8b422f1208cc597023100861ba83732655005e00780750c5e05240a681fd002e00849b8815b0d120bb403a88330101056e18283d48043005c317814d029e530c03a8b1900de149c294872905da0f9411d83d50326066c010839f24da1a2c2ea91dc8043005c17683db163214ac037815b0c5e07f40a6814900421f140d782b300c5008631781fd029a01d40108fd48477005c17683db07ca2c642ad8674802f0bb40078017002218bc0cc81fd029a2d8a00bc00f0c5e06640fe8149298601d404092e105da005c919846101565c9c9c0880b0d1621d42ea83190ad5005e007862f03fa0bb400e92e1032a06640a68149298601d400b85a7035e04dc05886ef0476236434593051c59005e007862f03fa0bb4970814d029201d404081af002e4e049be462fa44607f4b78807528d23f5439481c887ab0f6c1f2807507aa18bc8ea8fd50532205cb9348339da60a647ea816b2e4d008600794690292020c63480c5004120a61218e58902f02a4af747fda26a445c1338ef284cb0994aef43d587aa01d4040951d1da619743778ee52bdd1f3618a8a808f8f00543cd422d845a02023e2c075171e0202324c41d0c911eee1cb8bae8f1f1e6c84941c98f1e0cdc0e4471b8f760cdc38d47bb9eda0c7c7b2478f95da3dea3b9c609243d1d8e3cf91ea8e9f1d3c9928dc48e9f0c7c19c8de68e7b372c19c8e1c8e5f42cc19c91be8a4314847f14699a2925a1419d86988e4f21e480e4725801e4ee48ec46d587b20b4c03a80811d963f8c125872e8a834b5c997831f0642150234ccf9d11911a1614082012cd515067bf82451d3d10d61d1807501021d3c7f18249201107764528b1e81a740bc1338ec0803b150400e8f6700ea02040698434803b10d403a8081004a01d40408435003a0e6c0ee932d07aa4a9c0694541803a1a141cd80750a811a1603a8081004a10d223dc47b0d0a0c844738f8e8d0b437c771447b9d46091c12983211dd510d623d9065073601d400e847b01020f6421a92592a365464438800925de08f42b4c69906421a1221ac56908f610d419d8f768bcb179419d832122b915a61ec839b003a11ec03a808103324d1c2b48699064644f47928245220d1a668878efb048a43ba2b4c01d00ea4e3c8ea839b268e0f541ec920508f60054919823d01521a6436a82cf2eb6268c9ab83511d1615a48d091b71b3a2e7c8d846d5802a1e5400a85ad0d6a1dcc27283511c1626ca34cc39b00ea00748ea823d01524e3c4cc819907aa0f6400a86d5026e27646c6869909bd1b569ab86cf856a04c234cc6b50f29) (ReplayFast.packedGroup 6 0x5403a86d90f320f3ca0b83bf2ad103b603a817301d91266811832d20a905ce00a87990f3e1a9ca0b9649155903b624c8081051a07f403a84a70a960ed440b84ab01da4c9c55640ed81da03cc0fe8159081e05ca255c0f901da564c2d785270a5e4c4c8498e2d0e1a26ca253c0f901ce0054abd449980ea4e2494b8aac891b42cc8df83431f7d06de8098ec102023ce2078c3b51956204a040c1b7002a01d40788081036b377425f8884810303c403a8015036a06dc10583b50cd6020451c84a919d247bc24c408180ea005410584a1097e12942c88a3d146a520422a807523de27b40fe838f00fa28a43a49323112a2fd42758a1b107a208c04040f180ea00540da81b70416128433581fd071e338c66f8a330b261ef42598cdb241e52048f780f701e211545a2807d0826325417d92d50cea14444d8420b8416106e20d8a3909820ea220dc4bf097a28ea105ccdf13fe33820dbc01500ea106c66f841b036a128413d8291050e005403a848d22f2334c07584b9026a0ea407582cb093a18a42558703041606da246c41b036a128400a8075091a0ea4253885d19d1123620d81b5094209ec1438075091a1c0c255c0150f32205424cc0591695123600a86431755106e0da80750836123425b84bd09422f2442e8cd4891b106c25b84a503fa0a1c250849900ea03945a38ca71685106e0fe828709421264148841b091a29bc46f813716a603ac2558b5e891b01d4072441b850e12841488075026e03ac49b43b787664e820dac1b500ea106c1db8291050e1aa42508ce12e7a27fa20dc3b700ea0a121dbc1b50d5200541db83a9098212e435486572dc2005403a8cd31472106c56b43b7836a1aa42508291050e01d425e84bf2e7a28ea0dac3b70d1e1284143866b03fa0e3c03a807d036a123425f84a519da28d4677888d0ec2126444a91f32c4d123625081fd071e336c64a8ce519c612cc3a58a332646126444a8b4525d22bc43b541b5802a01d41428ce9002a0edc03e868f09420a1c0fe80750952115c8bc8cfb19fa326c51c888d0b3212645a5817d0bc223fc06a81b50b46123247fc01503fa23fc56b43b780ea1a9c51183b6938700545d54937802a270c4e28285094e24da4e2cbc90962336a4e1c3a9179233821dbc28d076e17543048e2d0ede26f60a0807d06310ede35386b503fa01d41db8c5b002a31642588c54926f00546744285802a337a0cbc2e7050a065c012419f86ee24da0cbc2a1032e067c4de871b041a08040b789bf86a62ab24dec0a3050a00541bb8bdf11e619fc469858d05d61e746d7478f802a1e3a4d6c33b213115060fe84f50b021614058840f159a1504540856d052d26ae1c7952e9353271c4d3c199039126969c38358931f155c4c7499ba4da182c24148ff810a23fc09949998cba120a4cac2e503fa09ec93c88129327165c95e498f829e219a4c6d2ef0479262e0a28022906b054427785291066017441a4989ae8a20f24c2c5f31dad239694f937b01fe3bc2362c5f925311b0636088e50d921b1224cc0e70931260e30386fe92f71e646d349778bea109487d48c19dfe3abc1978f288827476c3918c40802f2b6462d8b3b002e104c58741ad837606b430a401795b22c343b2801700ea0e5c58940db81b6338211fc23f118125ce11f8ee689db08fc27645fd847e4cb20aac23f0bf902060aa8080910f08fc443420984120202286c50d0101031e0638080873308fc1cc496f967a02020c8c1910101259eaa8808080eb01d40404963953202024aec23f2851256611f967a92af08fc7864955847e59824a8c23f148d253e11f8a54831b06340404949952602024a3c94f0101251611f9304890f08fc2434943a50202024a0c23f271d24f611f9258927708fc9a34939847e4baa49bc23f25c924d611f96d8926708fc8bd481390260202498c23f133124b611f924a925308fc9444207847e081a492c23f198d247e11f969c923708fcbc24029847e00a23e4c7c90101244e11f9650921f08fc9174909847e495a483cdff0101241611f95ee920308fc97e48f3847e518a477c23f2a3123b611f93d491cf347404048e1847e2aaa46fccc90101237611f8c2a90b308fc42c48d3847e4a42066c0cd0101234611f971a919f08fcb3148cb847e59b2463d4e9010115fe2bf8080918708fcae14871847e546a436c23f27d1219e11f93d08f2b08fc8e9468b847e48d2340c867010119fe11f92328c9f08fc438428d851a0202147c28f01010a0e141808083af075c04041e3847e078a143c287010109fe13f808085230a44040428b8516020213ac275010109e613c808085030a040404285850a0202144c289010109f613e808081a30344040427b84f6020213bc277010109ce139808084d709ac040427184e20202137c26f010108c6118808084db09b4040422f845e0202064c0c90101077e11f81de8a9719fc04042f785ee0202172c2e50101120e11f868a847b08fc11e429d853a020214bc297010107660ec8080876b1a0404042938526020217ac2f5010108ce1198080835b0f0c2d04017875216740d68017167229da00bc0172c4106b60d680590769055e0ab8172876b34d41d48075010231ac69b89a70906193c17d8c5b2d96051c1cb8d2a87532c1c6a78c5b19f24d7c6a183a919824bcc5b883b51aa224340d98894876b)))) (q (q (ReplayFast.packedGroup 6 0xe1c07f8bb6853b3b4c14e46918636103cb2c86908c830b940f68641210e204c0ec8294812b17640e585e7090641ba014c029012906260fe81812d8e545c41940298b3a005403a879324ba00a204ac6a10376051c30a8701012a062490a83a30e1707f42d0418983123394b5e8ad083134e340dd8615007e1a84380809509ee101438e81890e1612ec1f8871719de134439491a28e2f24bcb5e8ad28e1733644978cce8313025430a80b3271a32dc66c96bd159d02562ce801503120254ae088e90f1a2b7204ac18119ee1e3404a41898376185401f938d0e2e0bec4c08cd10b420e8c9da88a711562074416818919ce1344b148ad483131c2c5db80d503111c5e0dd8615007e167400a868d11d2052c26881fd0b420e8c9da88a7103a2b4c568870b918a032444e4701a6663172350ca3d0c2a06ec45e85a1074616749c68a310166051c00a86a1107a23a44eb46a1946632dc90a8a35125e28fa34dce691cb519062ee85d105d634b2314d51d0de20282255c4ab1ce1187e14c88dd2a391786031802287070e0c33245c399c612ec66b45a79d924154087901a8af7014c0b545778ae62a2a0dbc1b70aee3a4c0878f308aef0424ade423f9ab2404c79c81051c9908e606881d7053903ae26886a9288a1aa407582a3047208fc2bb80f70af603e415a821509a258a454384d12c5216c402c8a628aef1344b1486a9054608fc11c80f9056a03ac05485b10dfe24cc2bb821914c60164543457b8b3a1344b1480a9002a255c4438ed3030e1ba40d4936527dd15de0c38957088d14f612a90aa8957095472f445d84aa42a21eac3d50c3e096c84743d58c3e40341308fce86a719743008482847f08fc03a84d108b908fe11f823105461aa426881cf06a60f5439a84ab0a5613449d644ab81ee0ae415a81cf09a21aa41518231047e0d4c1ea85770472125c2b984ab01a214f22bbc0a9039e05ac28f93948a7b134400a829d0dd2491c2e144ab8d52134424b85870ae6073c11f8353054608c41ea82b9045a08e415a80f701522e6c10c92ad0a7a12ac1ae87170a3e4a3c394453d802a0c3c0b5803903410d4e20b835287ab204c0d7863f0dfd0d4e31c9418847f01d4268944884730a8c15a82b901521aa4268801504720f5438086ff0f2608fc13a853d092e15cc2c483531f1607821a9c6a909a203dc15c82b5054615ec11c80a907aa1c0437f8793047e08c40e781d70c7205ac0d7845d061e0d4a29ec53d0a7e0d6c22ed629155908fe26882a30d5202a411c83d50e021e4c37f82b5057203ac11f88cf08ba34fc92884872ace167405483d50bc223421eac93304ed08e626886a9054615ec1168239090608b426886a9054615ec00a81cf0e021bfc3c988cf0b4e15cc2bb86a1092e0f545df8aac8b4f08b435482a309a21bfc46787010f2603ac69f82390af60ae400a81cf0b4e26848c485690bc3005402280492b56207c63e883d05f638cc05b85e1097633422f0cf1d04ba3bc22d3c4d1030e169a2bdc60d130515a60f193791305150604f805b0045126671c82451c3d11ee23d9763127a21c48c487290af6150424c89250ad115eebb188710e5245348c4890f03da2b9223dc47b001323bc004869b2ec6243c39492ef047a0dd495384990a834394556447b8cd624f44388611231211ea288ceff06423aba259cee9048e3c9a255c52d269912a6765906504be407224cc8ef00120e6c4c641758a4e05d2231c799258a0e821fac48f08c50efe30c939c876f0edc19c831f1bd10ede6e383231b710dee1db837b1fc20ede19c831f204d0dee1918fd0869f0bbc00e432da05e3b041308fd886570bec41e84bf095234ea189c10b01710a4614883131c9a04240818e228627041c472429186f64dec0888e94851b2f7c6f58dc9065a386a143c14d081e5a24348427b8fca1482076c70b2535020607683bf076a497c07683bf01020a3414886ef0db20d3c0a0827b0632473c1b9899484f70c4c13d8287077e0a4436c828d01021bbc1a780ed00ea599403e832a869f0d3c7c3833b21610d3e19b83391f790caeb2c81fd028200e4011871509e64ae44d980ab059a0d14165431381da0efc040828d06261bac374872f076a497a189c28d050e005403a821f06561e641df86d901da0ed42a5808103fa01d41db925f09560c4c40c83cb0e2a2652189c59f06264ae400583f4865703b41df83b524be0a46146852081db03b41df832b0dde0a34849419580725a3cafa40ed81da0a34143882a81db01d41438291051a09ec07683bf0a960ed4195807d032a1bbc36d86b9093106560ca86ef0dd61b6c0fe96590966144426d84d5024a57d460382cd059615040b6840f016215ec1a786408a2300e4377808b029e12de3948e2c896707f410b948d0966317c1e88d4c89670ecc43c87828933395c8349009136e3b2a195c4b3010212647b9832b204512ce14680811fb112661df8499076a01d4259808120ae005403a879889671a9c3948b87029e2ef45564499851a02047ec808109310efe1df828d002a01d43cf8c671c5912ae4e18baf1752304c5ca44a78e720d721dfc07d094e01f4146829100ea344cba792252e5e5c2c3b98a2327fa0efa253cd1306290efe3e3876e81db03b41df8d1300fa4c9c18a43bf81da0a341df86ef00fa4c9c9c592b90edd0efe040905701da) (q (ReplayFast.packedGroup 6 0x4e4c84e435989de13d4114c04502a608a42c285711f4a29fc0d342298a6a149c9d8817682eb36a42778097249e0e242c2858302ea080414f8d9106b20e3432f844f12320d9c1148ded063a3782114c20112320a7c6c8803108e208a41f98dde86cf13bc04b924f06cd113e14f8d9104023ab41acc27f126230e412988e882eb13bc27a85350a4e05d4022835920410d9e6b58d691ace113c1b38bd887e70c8c6f9435982ea0e241068931276208341ac891909de025c92785850b0609ac6c8838d0c660fcc1f886110452359c22783671969184648c8ceb0dc108a604d92390f621ee492487a504521b141b387591bcd0d6648c84ef012e493c675872c82eb15c41c485850cd20e240ba827f1d5905d60ba85330a6a0d6448984ef012e493c3088685064234bc6f0468589de025c9278d831b0a3554238842518c118462778097249e34bc6b54389839616142c1804110e6238c53f861112660e341c4829f01460ab42f0461190e6238c53f817512ca13bc04b924f0a6614d4702909d1c1e356c30884250d0a0d6455748e38332238a439c28110e6364448f8871125a09440cc8d98925b259483a491f90e63644140804109de025c927891f11de427248fc281126609444964873850201040e5829f014621cc15185d3123e1782499c19703b524b6140804109de025c92788ef1b01238e2c285832cbd22ae46182828cbf197c6f882531ad1025e04b84ef28ad18ce3198ded125a35a2319c5330a6a0d644558759126618cc4718d6692673784471c367189922ae70386331ae11cb670387411c051b866f987411bdd197e128824f1add18ce018847111c63372251c0c900450cae1958e0c889f35a43ac8d70812f128c4558097089e00ec31988ef26f224cc3968d5f067635c2319c0970946107427984f50ae218cc815808104e6364447383190cbe23a4370892d8bf211c4a0d46338ae2128c2c280970351113e2938531089e025c25185850a6614d42b881a90c6624b449c86432402007455689a5129524ce6c3833b1c291cb612f8d7f06763762319c5710946161404b81a90a4e14c42278607083a13cc27784f511ce020413983190e5a364431980fd0cbe1b842fc88e9013659d2474cd5f1ae20cbc6b346e19b0e38541978de28cbf381c6c1832f1bc118ce0e585270a62113c22586070ae2128c2c280970352020413986e111ce01d4455860709e613bc39686330cbe2a0a370c6e10c6e57b2319c535040a48044a58aac812f072c2c1858109de13d42b88527008a054c04b86328cbf13bc2398d731bb6386c6ae810b1889025e27a84ef008a054c251841d03960224498865f24fe49f449980750be2025c4748e071ae2501c70a48e989de5c72455c4a30b0a15c445593b1034d22ae45580450a62149c227820f293522ae25185850a6215c429388ab089e244c13f81a89157128c2c285710cd34ec40d444a38a62149c33484a312ca0a04a23844e8cd3010427784f50a6a054cb6d84ef09ea01040a98199039614c42b885272ef6526c18d8077081d128e2988527094601d4bbd89090c0e113c04388aa894706ac02081cb0b06160427985310a4e23a4227949b0c0e128c102890904ea19a40ba84f50a66251404f8023058a4994556494581921782474c5310a4e33ac224812b11560a2c46cc5850ae20692455cd3f1b2510d603a936905de23a421a839b00ea197424189450c1a19fc0aa88d9003a1d3c54083b7136638dc332443580ea10d41ea88e90cba22ac03a48e980ea23a421a89830c3e10d40d0898391d210d403a839b02aa260c30691e708f6078c00583190d31260e21a88e9138e01d24c0c5e7090521e6428814129e51cbe226967911f21054269469b8d36095439748299fc2406c12a90368e5f20a472d443580ea4da4397843505da21e4b3e83da90f310d40d58878886b10d4a5292ac886b06ac397843492ef150410e4435886a0f7a397c72f0356269a43cc2ed12ee01d414dc879053525de49b82ed00ea1cbc4d4493785da2bec03a49358b164d043944933abfe103a497d0a51e2609848b3416189420d449078160920b27f41d48bc30982280a176c8e905d90f667ed8ec304c240c2176c2ed05ce0f6403a88ff92625dec0d048ed808a01040d047c59fb24144131902e8bc314d429884f50bc114be295852f00c50bb6176807507b21f140ee9687007e45a23e2c3d90f89092680382491fc123a603a82ef26d12396306804503bd237e2d081ba87d30fa414948c78cba22ae3068482914f0944793489d8b160be449a81dc910f006400592b6910b06ac46e81a090f3122443c825b04aa090c7e681ab1d6921e67fa824f04923adc0d58fce905b20b44a948758086439242ec037007e05ba41bc6f90dd60a72418c51f2622008a416c3c70356369a415c2ff0349208e81c906504c63f8a410c1fd018a032c07388328d0f1974343481f8b22293a276c4ed04f102fe00c80be902f51d41494815805a25da405d77b00e9081e10380808f8f01d446343838e2a0e0a2a0c1cd0a8117f62fe82728f03202c14b476191da0202397c925010118be482807485275474149407b80f601bc17f81a5034e052431745a383a21c3c0d745258b46149238bc24723991c063c0887481230bc4048442b9a2e515ca39829c870f20dc2158837104220c441383f10b2a) (ReplayFast.packedGroup 6 0x1bbc1d286e306de24ac4938729053221742ad859d0d22097483143a58396073c14a4389885216321b7c92b124e5c72195c59d002a16a414e8295032610341c1858c85d70bac41e8175117a0e2c4eb42eb85d628f2187d2e7259d0bae1758a3923b6212496d8a3f2aca0ccc19542eb8b620bacb8389d685e3167c0038151025d0bbe3188e8100450bae51c86a12d550b9651d82eb05ca28ca175ca39147a28ec3cf82ef05d620f2177c2ef0e3228ec51c8a3d0a9e06cc87283ef146627fc07a8849103a4b6c84842ef85de20f4ba181b285df1e7c51d8a39147a0bae2c9854f05d603d451942eb8b3628fc5c28a1a85cb28f43378a290d7206ccb838a390836153c2b2412f834204bc0d2406380c60fb417282eb11fd098e2e9823c84c318c4690418f878a0f72034c04112b9018e17283ed00c614e403486f307b20fb417584f30acd01a627c8063874a09841f682f105ca0bbc17581cf054a0a84151829f01460e24232848d0dee1be41b783e702ba098c28d80690c0a010c481806305fe103c011818f2c8a051418783f280c75be403186212ac51236232838904c20a7c15183ed05e20b9435c848d0a62148a246c3d904c2028c2bc83e688cb0e9413082e505e2216443a81cf04c2028c1d282e505e20fb41c486ed0de2256420786f307b20bbc1759679089a1614304848d08ca1eeca0845858cba120c172438984c20a7c15082a505e20e24172457985ca0bbc3cc81f30dca23ca29cc6f1171d11965dc94431765098613083d9874a0eb6b1486fb1bad09861f682e50a720fb417282ef0d720a94151829f0b4a15e437686f30b0a40e419683d90bbe119420e82611d263acc6658eb084c309841d645ef9e7e040c76545df85e20bbc2ef8a348b4b0fb417286f103b916168f8849a8af30fb40ee82e48713255c1c4456d90f22c6a131cdf51b92098c70b45398c52579a034c53900d23a3c8e48f61235646ec083842108fe27ea034c263215a42cc7a180691cc914e68c3917d22ee3d540348e848a47148c29382631d1e3d8486e91c5281646aa298c0432d0d149e8c3918322ee43543d48e848a4742dc856906d1cca1ea485d451ba14e45ac131919a8a2b0734b0f85ee89f30fb447b82e489e70bc417782eb089e27e2275c92f09d6099c1318ed489d73c0484b43f38cfe21021f3c2ef07cd0fb617783ed002a0e3c17583f289bf1bec07044659f061314983444fa7ee2eaa1f9cbab17622c4c5d7437197622c541b88b94865f457c1978fc682eb05d451f43ed8d4e0b941778901177a0f9e1758b8887bf00543cc43ad82063caa1d2c2eb05de2a0a1c4c91b05a10dbe05182a10f0e47ac479436b80ea00544ac859d10550d9e127900886cb472c3a091c486b70ee44dc4359872e4bea181c6630cae0a520dfc8df0c2906ce4eb80750366279c4f288b10606273c98783e706f20d944f0883d13ba005c2a38743037e2752181c1b313ce0ee418189b913c10c0e03a89e5072e06cc4f383b906060e6c105430380ea06cc4f389e513aa0c0c41e85c706de005a181c54f13ca1d242c984eb0e7e1c7444a889f17ea213c40285b5252a11944ed41b393ae01d44f2839713ca275c03a81b30cee276a0d9c359112a0c0c4ea89d313ae06cc97989ce86070d6418189dd06b63f94901435b913e213c65e89e486070d6444f884f112a4ba44f28303197a2782181c9d713ca1d1c1819409002d0d664f2871f0eb90cae3918992860701d40ba89e50f26276c21a8677230d082e1ef82ed07b506e6029802282f31adc17f417582ea05e41cd89d682f305d41cd8303071e28f40dc817925ed06e638c872307d905e644f884f112a4ba41818175073628f42c98747002a0e3c3b287990a9e1cc438f93f32b420dac4fc868f094218b40bc820a82eb0c0c2d2832b06b21d2c1ad83a502fa28942c989d302ea225444f922725d2213c9d9876b0a46145428d868f0372568441f80d508fe128422a849b14390d6e19589d3065627ac1ac8303266e0e8c5e38a2482eb0e3c0ba958086b32864195c32b14520d6441e832b0606594c4f694f513ad0d66195935f13ad0cae18192f3065628bc4fa9653107a4d7c4f2432ba5e60cac41e935f06062754b2589ce86571d1c181838f07590c0e00a838f14c20c0c195883d0e46264c44a92e906b228b41d08a2125e652c44f84359802a0e6c51c432b802a278400a935f14410c0e00a8075147105de33186fc82eb24344c440978a6a149c0ba8177012e161427985710fc60e6c5ef975d0452068c49981ab0bc908a627784f5179d05d604b944700e9025e04b8281288e025c02084ef09ea3e940a9809705022594020822911b224cc4779074812f025c00a8fb0812f08a40ba84ef0b02025c92782fb065614c418184df0a4e14cc29a857909d2341424f943b012e13bc9278538865713bc17d83030df614e2181cbd11ad635bc2358d6c84530c0c2c285710452398a181d1e70ada0c0c5118d8b0676386a181c8ab002a05d427785810a621b7437886f30606125c195417582ea0d640d590e286b305d4114c8dd050505d627784f504520d640ba858309e613d4299853517be0c5c1ad80410ce50d6e756835986b205d42778097249e13cc27a85330a6a09fc49991f71c020c5c6c8835b04a608046b58d5f121e13e46b8435982ea13bc04b924f06b2))) (q (ReplayFast.packedGroup 6 0x6646e683a1046e0dd4022821b03fa0f645564173a04a0c8c83140ab876e086c11491e707220dbc0b98021002a09cc51187990b5a1a9c16482cb0dfe1dd44d9821d0156124409287b2876f086c556802106de52341c8c21b15050dceb58901a86df018c51143438222042c75443378ca64e7a197d11519bd0a4610d8aac84f70344023970a84cb0e84040421b84ca00543cc879f18ba086c5d74265802a1e641328a7d04ca4d7cb8e829104f60cbc142c05905090cbe00a8799071e4b64960427b967e0054a998b4a84cb0a4400a87990f3e0084197833707420994353827a866f005462c807d071e104c33b8c52865f16b40fe832f00fa061c3a88343066e2d221a1c14f0aae13fc433433781ca263c62b432f802a316462b97430e320cbc5988c5301ca12fc50d432f8b260e3c2a785b510924b6cac08c42852300543cc879f00424cdc98193670ef60e84961827b18ae099600a826518b109ee04084a10dfe0bdc5c442659826310a0d1c3770bf9067614f86ce82af0134212802d2eda01aa053c9ad20c5023e047802115cd023e047807d004209ea048c1fd08ea05b4143408f80421dbc946909300430054047826500420cdc05380cf02ae1e643cf86f5027633ac0ce8a8101221ca20cec3370042020405380cf04ca00543cf86f5027633ac09b83e700a61e640ab832f011e07f42948729033a18dc31c95f4833b4c241db8a8103fa0d541a181ae82df267c05c4157814e023c0fe882f02ae068c0b7819d28d207843948a808347029c0ab81fd105e0084067833704ca023c47e87290dea10dc09d81e102da2a020b7c0a702ae07f401080cf066e020458c82ff0346103c0b78ceb128505be01080a7019e0cdc132801502761bd43cf4157829a488a053c32f004207f40b78b870e52167c1b7814f0aae029c0688156814f05bc010872906de43940a7801504ca1e649cb879f0dbe499c37a832f170e0cdc040808f014e0a5c15c84f9088a0a42053d0e50b3e029c02486430f950dbe132801502de0cbc5c3879903e62ab21a3c0ef10650d0e0cc80810e9e0a5c33389b282df05bc010808f04ca0cdc1bd828b19d600543cf89d70dea146c3c2416f811e0dec0b7808f2e860084132833706f60a2c6758015008a078410289c10f3e286c37a971d0b4d0cbe3018607011e0dea010c343065e00cc0cc8265002a4e5c19b83a10f321e7c49286df0042499a1a1c32f006606640478a80865f023c197891308f625041f986990852097c2f286e912d50cbe132832f0dd2288a19bc265068d0cbe1328015091a099404780150bd225a42314265811e01d41cd82ed065e099419b87810bae370c1c8867f0c063b345c389b2866f099419782ed00ea023c23d89410965099603a8033065e0bb41cd8075011e17a497792af126d023e946808f00ea0e6c176832f17be0dcc2fe867f04ca066419b84ec84cb09941a1974f0e2a0ce41b7434386860cec2328f8086e7023c19782ed00ea4a34253860712123732047d28d002a0f7c047843906ee0dcc8c7879f0dea1b7c374948b28f6002c2b484a688730e840474347802a463a047d28d09165d0cb8e808e82df33ac0b7408f811e00543cf86f5231e4a342d3828b134d023e24583df00fa00543cf86df068e147c04780cf26aa019c18a974f2e162062047c51f09160f7c03e80150f3e1b7c1a38bdf0b5a148c04787130872019a047cbdf0b5a0c5418c87390872023a291d1fd02de019cba7451f891600543cf86f5231e147c06787088a3f0f7c00a879f03fa157c36f84f9977a286a245d28d07be01f400a918f0f3e1bd436f848b09f2033c09d8ceb039113e60e48ceb051613e428dca830c86146a245c48b2571146e4eb85a70e3e170a27cc13b0f0a275a245c14123ca2ef21a3c1431e0a0d1c8f2848a866f13e46e383371b1113e619c833b1af900460088013282a08f21a1c3430b6d129e3c08199094d0d1e1a38f0489e700c42fc847110dd0c4e0138312896717941f9825f0851129e2f68dd287230e4499743f387e62322197c6e9003903a65c687cc818f0b4c94e80e909663c9c12e8f0f08f63ca406381e30baa51041918efe81d30b4c12f825b048a461c884847b239603a4022941d065d03a612f825b230e0b4c23d91cb048a44240f185d528820c8c8af40c7808a50744604091819e1a9c0fe84ef05c60f842d680c7000e004cac680e301d20244b2c8057081a0b3c3ba84a704e626cc45040c780ea2ab43fd80cf03fa01d41e581f3018e14a4b8544a783fa134cac690a0891b018c3cf43918722575483f825f06425c021c8c259063e0e42232d70104be3e22214d7331f2d0fce19d83211df9081e103876087cf02a404f878087b3147c25343ada05a40d47239031201a2e7c79a439d85720af43c4436f833218f41ce417582622e640ba435d8a3e0d72183c063060d065e0cc819686570b8c07441799bf237f435d8dfa827f375cb14855b2d7a167400a9707125613741d686ef09a2249c1d283d902f21ca41b7832b1a7e567c3c8813e86570054a79832b1be60cc46e241798ab6167400a85a903420694b87947102de21740bc43d9802a5c1c1d68dd72c521bbc1d2855b0b3a16a414c885d07b20694b87947102f205ba1ecc0151256249c394836f206e5c1c1d6836f1256249c394901b2c525c1c00a83ad1bae) (q (ReplayFast.packedGroup 6 0x720f4c2c31fe5070603a800900421c440d59604837306ac3884015802a06640109605002a0a2c0d593b1127a05cc19d81c1037200549d888648383005414581ab276224f40b9833b004206647e341b9802a0a2c0d593b1127a05cc19d80090042091c0cc8f9482ff17cc329861928fa1fbc38b9655044a1e9422d817f0cf216642b741738012008488591cb048e450a080c00900421c4403a40f5a0123f8c120901c81d300dc04f81b8802b0054063c0211d9502460048021104a031a00ac01500422b9c074870f012200544de80212c0903a600a80210a41024601080b3002a002441280630042005400480b302b6235c00e82070122092c7f140c781020a5a048c009004241f419c910a802b024401093b119d602cc01d80f5010200543ef927d0be24074832905f209a194c36487a0812300240109008802b00240109009276202cc101803b01ea0204675802101d2005489c90c7227e186432980910be6031c78440f5a6f2119200ac6b904064ec401080e9218e33ac89c8619002a020489f80af10121b1c7a69133024a5552074d3b119d60084122808101d202bc07a86c901020f9a07ac6b9048a020404d8021002a47143298c1b0d960b5c92491b501fa04047ae849509ce48b421f83d881d303a4122808119d6008407a81732389067e42f8175a4ea49320b9c619116503d6122837281d30914040809b2762080c675802121b6437436485f30ca6024491580c78ca6094c23792512c3210748da939f21b102461298021111e0dcc894408f80420cec7574019857a0aec0e04009801208b40048075012231749938015001201d4047809118ba006413c826d0042447482282e5210656ec39c839c8123031c048808f001201d4010838f0b2603a4621854f0e3e05cc3af889f109e03d464a41738e8a4e8c44640e9aa660242063c019001201d400a80da8123002403a801515ae002403a8015011e4cdc1428b4a811f023c004827304f209b403a80210e520a3406380e90e7a38b41a4822f05720f2c048817481d300843b740c7811e1ca400482730791023e004807500420aec047899d018e053c55640c78012167c1398021156a1e0c3a683152125023e004807504da07a4139808e815f10e48e391c50d7e44e204bc03107f648fc05c4019801209cc0478019001209cc040826d00ea0884010838f0dfa551415e82b7042e50cc1b84019801209cc040826d00420aec04786fc801300640578009004200641bb8ae6803300641a783a08033006404b923108f60f6a04bc0c70033006404b83a0818f11ec00c80c70741006621a8018818f0ddc1ef4019804200640cc839b255e178c97785d312120f8c1d880e88033008400c80c707620aec0cf85e90966250437e801c80330e6c39492ef09de167c11e8019247605cc1bf85c7003905ce23d8dc2818f00841f140af8736025e1bb829108c609cc4638199012e05cc1bb8375053e26fa04bc1fd08c60df4010933b018e025c9d8829f05462efcb86840f1c3a02ba063c19908c609cc4638021018e450a232c0210951118e01083771c590f260108e2d0ede0ddc95c41e983fa09cc1ba82b9045e07a40a8814f10660f44a468a8283d3020401082bb0dfa09cc2cf81e907a2020401086fd291a1e3c23c8a8283d300841e481e90f1d10e6a54913f0d761b248a044378bb2179c34183a4885314b4a434413808621621bfc23d0e1a19fc4004119823204fa1b5d301110d0d6e1cb8ced19c62ba466b4309872e33d20bbc177053104be18d8529025d082e0d093eb034d046610580750232242410d8435002a208a105c0150436375c3f1859d023201d42d481a1034e567c3ca889c8233086c03a820b023224c400a83088233082c0fe835b02320054476836b0341082e21a821b0b3a0054b1087e300ea00542d4820b06fe2e3a1f9c27f0a410f9e010906487bf008484940af815e26ca1edc02115cd0f668d586c923510ee68dd91b50d9244ca04ac1cf01290ede7f7825d1fcd0e7e10d879e86ff174c31780ad015e0dfc2c683b92ebd0e4612d8e2686df09741338e2286870ca480d421b84360bb40108075068610d41d5804101460f6c31785d303c50d0e03a82ed00420a6a114c2290686096c1278ff48687431480642299b563ada10dc02100ea0bb40fcc435015702ac819901704b63b12055c0ab04ce2242055d00d04be3aea053d225034a0504a72402180420bb403a80ab014e068e8f3819902e711ec6e681a302e502ae055802105da1b4c05340ab886a0082053c02105da01d4053801d0dde1b6435c80ab08f606ac9bc82910076068c8a4833b1ed63a747b48f7909320d0ca6e40ab8392542438d40a780420bb403a80a7039223d438d8afb1ba21c3c8fb84f503f1029e23d829103460094053402186de0edc055802108f60a440d18025043606ac053421b9b9a08a401d9378804302ac1db836f00420204145827304360e7cba4833b20ba418c3648390873f3dd47b58f771d3a3da436483728723406c83190071d920dce04d94df2ca90a4645c832306763db210dc3b70722086c00a87992312318c55642299b9a4da41cf8d9281570edc1b7801523ce02ac0a081a32eaa08a403e851d257102ae055839103da0a42114c1991b9902ae00a80ab0f3105ce1b9817304be3ae41918ec881570dbc1db91e70156) (ReplayFast.packedGroup 6 0x20b2148c00921410a2e173800905150a361b78e748517086c1f2428584ba163a13fc00924d5068635881a084f300248174273ae9e0dea136c0090535099600490388497002417c41c1aabe07342a0845283430ecc3c4412180120682053c363070101ee127807b086a099498080a70e06092c3549624814f0024132807b210a254c21a81c102421eec0534265801242144a992ad030e01ec21a8859008600fc132860929121abc5d44265801226644a9424f80120d4c4a9424b8012092c8be41c1a692136c209407b8012254c84281c10dd601ec10c81998256255a03dc009210a254c32e819903da120c2ea831700f6221a0e0c009210a254c051865d0332093cad18265056e1c0c0e0885084cb002484289531332446403d8956849f00fc95b807b09050666004819884974d648994199a63206647d3407d85ce01d4125829f00f9092e03a824b04ce243c1b2424b9e363c9c7918e290f523b7a120c10905b908f63a68c1c844b0d543cc41a580120692110c009058d081e004838a809f013c6e041e3881e5c420eec21b0f2d040e54d8d0681b317d431a4001a5521fb43db809908fe040c05c800101b1076e20e8b8a8383180c2d140bd817a0b6c0028c9d0ff106f60049032834700248424199801221c40cc81a3052506660048871034636c445681990cb2196c33641b983fa06ba0d1c65d0333182424140a780121bbc36d86eb025645dc88f8f552306462c5cf8e84811f326c8ac8c9480f7018c0cc81a30012174c0678973030e0314646808f0c1210d403d84d52b261a8c98c838315c60024b8e882880f700240fe808f0ba6033c4b980c5191a061c30486010baa1c0c15e86a90272564c351931907062b8c0dc819b00f6029a0dcc08f0c121dba0d1c08f032f025c067408f8012033c2e98973260202cc30686070c265dec249808f0e0a1bf4a5184a10256048415b81970a4e0c241cb835b19f6338c66b8ced068215344f194848333002441680ce82af0024818403380120104bbc9763006624f40e5829b014606640ab890b004657ac1dd8141203d055e004902d206203f4090812b075a391c15b81571fd10666004804103c60a6c05188d1035624f40cc85d52ef25d8c01981cb01fa068c8089015202e06e4090812b1e62390ca47804b005a1ea40358fe70f5e0adc4228a27203106e6485802306520d0480581b91ed5068e004804103c60a6c05188d1035624f40cc85d52ef25d8c01981cb04ba412482c81a31216008c1948341204a3ddc0dcc30b239d068e12e80fd024204ac79d8e5102ae2e7c1db82b720c10666004903720c6097480d41978012072c2cf84d3073207bc2974173801212220b7c0091f25056e0049750820300241e340c780120772060c0091045025e00483aa812300245c7408f89aa540a040c0092072007403ed10904ce3ba2010c009295d007612788a6802b130425f83a88013002400a807d0166020400a80750042243c00e847a8043008404781010029023e00a8075003a230a010c07d0166005403a80090042119446e808f0372442a047c01500ea0cec047407d802a01d403e8197018d01f603e802101223ca419c8eda80fb01f4048c0150332070203ec07d002a0024040c6d5012101f638c801500ea01f4010817310e2193c288401582de06640108ecb02de081c0108015240e41aa00ac021040e41ac010904d004205bc0cc80090182025c0ad81bd0bf211c400a880f0136402200ac02102de066400480c1012e056c03e87e5002a009c0de81470846020483e831f21e10206238809b0ca648e427987b50f6248f492483fb13563e8200ac02102de066400480c1012e056c10380151d223994903802f0101025e00a80211cae00840d1827f266a068c13f81bd02de051c103807d001200841c7906b201240743f292070136194c1109029209a11b404b84f308460db48cf41bd87ce030603e82648103020400a8009004239b474781bd018105be03e83a102dd06e6122914282e7008449e81db035609040b9416f804205bc145960482df0084b02820704fe020400a8009004205bc8858e9122863ca40dc91ca82df4624010851102de005401082251c7505be13f824b010208f4085816e849700847cf8321222108f601083d282df0024010823d064205bc7ca423d80120084878816f8136009c0b7420780fa0e84103408f80424c6c11e8f9f048a091c95a808e847b01f4004802106760ce41918f9520fa24ec878420780120084804823d002a00841038e56847b008414581992635081e38c802107e6020401090651d9640740dcc09b133e026c18941a380fa0e820cbc009004206e205dc41d258d01f6004802100fa02ec0cb8199099d065e01082071ef902ee0d1820700fa005400480212ec6244c11e8f951c763eec7e185f501763abc0ed81ab032e3f1a05dc25301363f1c05d8fbf0de64da211ec07d001200848f38710834701f411e81a3047a081c03e800900423e5495f8f9e847b081c03e8009004202440cc8f9509023e7a103c23d0e52081a112c01500420c8473c4207849601f400480210e4e081c112807c8497051c010820703561dba120c197239508f60a3807d0042167c11e850f2ec61dba11ec07d001200844928710840f081c03e422587da4da2110c09b004e412c7d0420780420024388401d8602))))) (q (q (q (ReplayFast.packedGroup 6 0x1ee01d826d09a217641da836b01d22044ae6824e807713442bb807b076a00ec9388bdb013a024c17b94c0813b1344aec403b803a01ec1da857709a21bc436c832706ce00ec09f859d011a225c5ed809d00a6117c2948304811b0234a098419093901ee268832d0b961724295857327f2125c241860d00f50cb637885850c1a0cb22c2c4d109064fe429593ac8aef573437884d12e790d9e378832d81d60a4a03dc6dd00f509b6268826d023a172c2bb85c884db13449388bdb049e0a24a60424fac5221b2125c3671d950926bb1829283931ba41274155803a1e62097c59f025d02462cf819b03561c6c3b981c8804300742cf859d0ae609b401080910cd64da436e86f30b8e1bc424d8265072e0c2467d8ce319da1294a7b80b30659024600e826d0b3e16740aa82492ace24f404882a512e6018c15087630f360302124c1550336139a0aac01d04da04840638871122659bc031883a804309b40aa82490546008408f80688493055413682a30121055600e826d0b3e4da40aa85c705461bc49a1824b04ca066cb3c830904920cfca0f426d8b0a00ce1368097015600cc69f45858b3e05542e393430a41158e031936889f716143778e4c819b08bc14c40b1804613ec06682330161149e04280e4886b10d428cc44d01c913a682f9057083e4132044c08901c90f163a88819078a08b42934491aa020a72242c5c30dde0022033d71300ce188c30381ae88ab0a6493d8292822b1c94068812081cb007466b801d022a336431c86370e8e03942cf8cd123b6212496d956506661cfa072c01d0c7218dc08a8cd901ca06044ba81a7034a16841d18518822b007466b801d01ca18e431b95331926124462840e5803a18f42fe845501ca045462840e5803a18e431b863d0bfa335c0728a310f7a4f94424881d199a188446283e088ab17f431e83e1003a18e431b80e5146233349d38849103a16442748cd50bfa2d0c2b180b7161618842428455122917f600e86390c7a31443cc801d04ca335c38f839720d62b3c2fe88b68c7b007466b8c930c7254cc31b40e5803a03945a14639803a04fc5674637803a334a251c0d1094518d600e879f04c9188600e8cce866b1ba437583348a23104c2388380894f1bbc9b444358a22129c21386210011108e0c39220876303241d8430185ae042c18043b1845e0a4a19ac42305ca108417c4311866a0c420f0c5e503c1070e0c081c2865f0bfc4c542ed842e0b9e15b8294852f0a5c463807a8477061c11d428b803a0cbc25f8882850b00745c442598bb2260210dc5750b16069a0fcc66d150101d603d81f8803b086c00e8075086a03020fcc1f9050a09641d84285850a486a0fcc2d7050a44fa00ec01d0516202a03ec96102e500760fc801d05ce22aa00ec1f905da01d4a23826512265d8c00e807c8013002473e463380122d5a1f4c00907d1025600480948453002411440ab801202aa0bbc00902ed10de0048436825f0024097420b8012082a178c00905e118be004872e874b00241d24629801221e2310c0090d35187e00490fc871300241c4456d801215b2181c00906050c3e004830e831f00240c7461780121f12196c00906590f5600483d48c23002441b4239801208e22fec009126913ae00484ea8857002421545f5801221822f8c00917e117b6004861e8bd30024ac445e5801223b22efc0090c81175e004935c8b8f002444245c380124aca0c6c00903190c6e004831a8b6f00244bd40d38012034a2d2c0090ff9057e004815e801f0024007432780120c9a2d1c00923e11436004850c87bb00241ee459b801225ba0c8c0090321163e00489668b0b0024582457f8012258a2bcc0090ea915be0048e328ad3002477640c38012030a2b3c00924e5157e00493de8aaf002430b453980124252297c00915d5149e0048b7c8a470024acf45218012281228fc00915fd147600491688a37002440b429980120a62288c009122d143e0048f1489ff00243f144f980121f22276c0092dd9139e00495ea89ab0024a06429d80120a72269c00912bd133e00487c6896700242bf44a7801241da24cc0092b31124e00484d285270024149449180122dea245c0092681122600492a4860b0024182423b801208ea240c0091db911ee0048f0688f3002486744758012434a236c00921951196004917488c70024781445380123d3a21cc00922c5108e00491768827002473d43f3801243ca1f6c00922250f9e004914687cb002481643e3801245ba1efc00921990f6e004917287b3002488d43d380123a0a1e4c00922fd0f1e0048f0a8777002481a43b7801243421d8c0092145028600480a0875b00247e943ab8012397214ac00905290ea60048faa8743002480f439d80123eca1cdc0091b310e660048d9a834f00240d341a9801206a21c7c0091cfd0e360049116871700248c043858012430a1c0c0091c490dfe0048eba86fb00247d6437780123d121bac00921910dce0048fe886e30024733436d801240321b2c0091c8d0d6e0048e6e86ab00247a9434f80123a5a1a4c00907190d060048384867300247fc4323801242fa190c00921ed0c560048e6a8627002479a430180123c3a17cc00922f90b960048e8485bb00248c642db80123d5216bc009223d0b1e004916a83f300240fc80748537096c12f81bc84b309640de42978012) (q (ReplayFast.packedGroup 6 0x19c2d386ef0dc60a74498927d0baa0a442d681210292148c6a282330ae20c5c14387790bad02c60d18121065600e413181490af6129419385a300de124449880b10521068e090814f0e520cac01c8263029215ec19381a30e9a06c416e828506620c7403390bd22c211847fb830d0d0112960908093073e170c0a78729090b1d348354195832a19142eb41b7826e06dc03344738dde117a1fcc2b905250cae19581310572098a195c1310656016c14283f90b850cae098826301520c9c090840f0b85098e28d85e50525077eac58066826304c41954093888e11cc14e81df0b3a0464193812100720bfc02984850126098c0d9409382324e3426e8092890b04dc2e285590125077e2238473030a18540ef8485094a04ec26e81b2894b019c5cc80fb007606ca242c473053a111c0c381210baa5d3c304837a88ff067415a832b9732019a0efc59d08e60a7408c800703be098e304860b04c5077e193844703be060c003832b08e6061c2ce858b0c2a0484929806705262e6415c8ebd057a0a7432e847f0f161d8a23fc52d1f0a1712239c1210bca246493e85e5023216743098263ad6a082a0efc187030a048441c85e511ca077c13182988347068c47284a887371864ab543998e7207720cbc085094a2584033836d075a065c06183650abe00ac377877b04fa0ce41cc81570bee4ea43e887d924ea2154422921d06e60b0c1dd86c32c724f3c8f14399810a12941b68067032e0d942af86ef0ef609f419c80d112c20eb43f983e5038a1f4448e965d0776226c1b94197810a12941b68067032e1ba41cc8313021254d413c43998dd200dc2399776832f0e64042819701ca024c24981191d410e66042819707ca25841d681570bee12941b6841d08fe25fc0e287d9108a58e41dd86570db20e64330852e87331b641cc839b010a064c0cd8485279218ec22f94532419121613c9423120911fe2528f5100f9065e0ab803712c20eb4252836d00ce4d2478f8f51083a10fc19c82790c661f4c0848373062607341039776810b047c067819700fa073c2538097090a047c06781970d0e129c04b836d025618cc13c811d09260394042847f0c81129e06780cb2ef101f603e816e832f047c067819702de258429c4197823e1a1c06780cb094e5de40cb44a7839e033c25380090c5e4d22343c0cf119605bc04b86e90c021a1a2e6c3b302a9047e0968279023e0c4c067806322da06f429c82a5053e0eec1b986510d7a31c22c0c68d18011296183828888ff0c4c36c8693077611fc544449384f20f9420f8156890b4d2478f807309250cd619a848488231044010c021034910460c285e5030e23421edc6bf0d760e321d3c3d307b610941e442eb86e20f7c212847883cb117c8c94009889a002407241d589b60392002c3a70ffe1e8c92681e50b9a00143f541b5884a03920d9c29d2b5a0a4a03cc07901c9019e3c186d30d9e1b5417580590b62129403381b50d361b7420881d50b022f740d946cf8daa1e0c36980590d9e166417585b10a9e56bc36e88490e724b6c9b087430dad1e0e99386dc8eeb104407246e58ab2039220dc1bb0c2a16742d484ef0aa657043ba877923ae20d2075c15504c9019e20d86e10daa1324372403b81d6019c01d806305291e0637f808f857a0a6200ec01d011d089600e8224834300740d0448d803a1232184c01d06110d6600e8358889f007422742eb803a0baa239c01d08e506d600e81b48837007420d40db803a036a2dbc01d0b6d1dee00e96ba8ee700743dd476f803a317a3b5c01d21051d8e00e949c8ec30074b12475f803a470a3aec01d0f111d5600e92188a3f007428f474f803a4cea0f9c01d03e51d3600e971c8e870074962473f803a595a39ec01d12f91cbe00e8baa8e5b007447d4727803a2442183c01d060d1c9600e88da8e33007462e4717803a3392389c01d17491c2600e8cda8df300745a246f1803a314a372c01d19c11b8600e8cde8dbf00744bc46dd803a286a36bc01d14511b5600e8a328da700744f646cf803a28f2362c01d19cd1ade00e8cee8d63007456946af803a2e9a351c01d192d1a8600e8b468d37007451a4699803a3152348c01d19d11a1600e8cf68cff007464c4679803a2b52339c01d18ad19a600e8cf08ccf00746764663803a33ea32fc01d19c5190600e8bac8c7b007458a4639803a2ea231bc01d175d188e00e8ad08c43007456d45fd803a2b5a2e5c01d1559172600e8adc8b8700745414585803a32522bbc01d157d14ae00e8c9a89a300744ad445f803a1e7221ac01d1321106600e8d0287a300745a5436b803a2cc21b3c01d16910cb600e8b3e84db00745a7424f803a2d4209fc01d14d503a600e83d0811b007464f405580aa017c10e406780c6019c268803b16f1019e303803b00c603ac14c804100ce190c93e406781d61aa403181cb011a0b2c1028066811b03e4046409d8b6201ea046c01d027e524203dc01d246d00ee268803b0dd21b5c046403b807601ea046c5cb0b9214ac55b407b80c6530201dc03b0db2168c268808c80771b64378803b25be13449a4807b01d610d4a1e865b011b16748ef407b80761bc4147801d027e087c541403b803a134401d803700f61b6404e80e9027e0232074c03b00f61b6407483b509a21a345ed40e989a2027401b824f12ba225a04ec11d2889) (ReplayFast.packedGroup 6 0x663448018816b061c1a44085abe20992035c181024200e42444069810a06f2027c2b3110100b618280cd0a51004689184252255002607686350022013c2438069005a2594004812d01da0104443806b014b04640a9406b805a01a4008804f12ca0024096806b0082257495b80a5134616740e5895901530bfc0d2406b802201a4016804f12ca0024373806b0c1a24a2036c0a507e901ae0548068809f01ac027802d0146147401f92b680d700b408f8068809f02f41d681bd049a0ce2016c02d009e4da2016c02d018d013e0168069009e137c016804f00d2004400486f701c1013e00880690de61bb4004402d802201a4016804f036100b603480b506ca0674240804d0022118c0168307041e11ec90e84250fc21eb4036404f894201a416981d3009e19ac05a82690fe221ec1b2819d090201340088463005a03f4093834f01fe11ec11a842500d61e9c93a96350da103fe034820f118502d60348365033a013c07f8913002201a4004814505d602d4093816c816b00440348067016a0684122835506420ac415683a70caa59043ee87e704560d7c30f88dd0c9e0df419d838a834300440338069016a109490e825308a61f741f982b1055a1f9c1d384390caa08ac1af836907ce237432783a9067611920a2c14500ce02dc05a81a107be0ddc23c82b105460ab46c783b7064611b44038655249208ac1af83690e820dd43278474834301340d0835505620f24b2087e10f5a07fc46e837c8343013403380b7243a261c3f087ad03fe23741d4414581fa049c229835521ea0dda07fc365033a03fc0338145034209241b980ff0ed217c20d0c91300d10516027806905d257da027c365033a00440d08069037a14e4076823304ca0514027846307be0f8c12980fd0ed1013e02780fd04ae055c87a837284af11ec3d48480809f0a941518257078e0d3c23d84810d76013a12bc2a300ce091407f87a906ed08ce00881a1001214e4034825701ca1364119425783420922129c06701fe0a8c229424980220512122c06701fe0a8c1aa41a180d2068437b8264834301a4107830700220684107864d0c8e13642ac92a2834314e4034820f0542181c0e58265095a117caf481a0833b01a414f819d0a7106c64898008833b01a410088c2802306741bf81b1033a01a4008823380ce0a8c2b341b1817a06f41298cf2809f013c3b2845e8347018c31a419d8086004442c80bd0a71004603480630022065602180ad808e0482008c011080a09949e9839e8023167c05e8069032a04b409385e90242086c29181a703fa5d8c49180ad05fe067400882a5054246b4275878b06ba1dba0cac68d0c6903b60318068817b158c034c033017a03b4b3c84ef2692010c9b48095032a01a447c86e90c86232c03a4069817a00cc076934909b601a20cac60b120614dc20a82ff133503b601980bd032a45b40ca8033017a0cd407284db194603b4a928009256201d20cac195006602f40349369006501a63778068832b019c13c836502220db2076c0092a4a232a05ec0ab04524da41a980bd01da065426d80e500ea494419a4195826a0af438140ed86a602f437780ed0011040e0ca88a8817b02ac0339369017a15bc3778300817b0d6c1c081b104ae09140de83ab118e0c52034c06705ae0b9403a810500d20b6a054c2a50a7102161ed83d90d920f22018c0a9006202f437d84db010a068c10c40bd81521bec37780bd012e0eb41b983650206055a05ec0a9017a135c0d1c0e524a205161b28157084a0f9205ec0a90df600c437781bd0dc61ae469f80bd083a05141b981750775067e12381a2828b0d6c1b8838f062a17cc1238336817b039492884e105d60e9c23e86510aae26bc1ad83151a46200c12387ee806302a437781bd0dc61bec35c829d046600c40338145017a06541ec88a902eb01340ba419582160dfa0bacdc10eca055205ec35b071e0f4c2f98619017a01242bf841d033e58e205ec619032a05d443440318d7203f426d925101ca0bac1d3824906b60e042098511006202f2124c04d04920e3440a83ec84934984b18423588c6205423d423381521bbc37d80aa83630d6c12f8380832b0d6c2098381140e0f4a0a2c371070a042c24040a98012018c0a281b101520924076c1350f02182c4cc40a98012018c0a281b10152086492894570aaa08d40248613026a0c9c48185b3060902a60048063028a06c409a832704661bfc3ef8293015203b42cd9767008e052c2818c4a81db018c0ca81450362002409a82330dfe1f7cb8582870a5a10a4076924108550a1e1fc82638f160552119c6d9011d06c60048085043249444a780ce834717cc9cf414580c6002403385f50ade010c04f81a30356072c30986ff24a2515c2aa8451189614fc20a81830296051433a870f0d39068e03180670bea15bc10c81970dfe0af414a419580c600240ca868d0855065603193d30ab2114420a80670bea15bc01d80292c5d05b61aa842508a502c60fe80b1012600fc011814100ce05b448c80c3032a068c0828f3306523cf20d1ce45065239520cac343201505b603380c30b9e05b40828e45064a38f20b6cf33064a3caa058c093014601f406440938522024c252826302420cac01c852309aa167c0098141032a4dfa049c09303460554090832b0072053c131872902da1294193874d0162))) (q (ReplayFast.packedGroup 6 0x4fb4033432faeba406a086c10d00cd08fe832875920d504e611f8138865b02fc14c432b9262104403e43298d821bfc00b43238a1e0c0e1a0801c84b3065c13240778b3a01da00dc57318c9003600d800d0396073c12c82e901410b86067812084a31ce42d6883082e3165ca1a408d807a0a3203bc6e50605013e1d9804e803b15dc00e81190a5500762bb84d1040e19fc2c2801d065201dc0a3812101a203242b5832302e101de26882070cfe5594046401d89a2081c33f808d0e4655940a38585024200dc05991db10a61f0c424806505c20cb4268801d097e25b444c88cd04a201dc35180d50cde0bfc3ba8017034a1aa460b42e1803a4a5c96180d50cfe476c424885323f21f0c2c284bf0656019408980b302420b84046432b8b0a4b0c33f91db109247e40468b250e46051c4b680b121cd0c8e52d80b083ab075400b41df8d52005a010c77515090076010801c81bf0b8c0ef401d824205340a381fd03ca0464295867f0646161400e93c1081e02c40fb82690942373c046401d8242051c295808d1b9e128400e80df02650ca61ac80088647079433f81190a560b949e08584804307f406780c501960d64004806f081e0bfc010432181620b940b8431d83fa081a18bc063002d0a1e12b8775050d0c5606782e301250c1e3ba849c8607074c2e24301a85622d2134c0e52dea09a20d6c1ad0786134a17ac6e529dd03f607e93be85e303f499042eb81fa50ba045c0fd01150ba607e92b6827703f427240fb81fa03ea033c13b00cd04ce0998066826f04dc03341398272019a0eac1d500cd021e043806680e701cc03342e58a4e019a171c2e300cd033e0678066825b04b403341298252019a095c12b00cd0b6e17a806680e301c4033411d823a019a071c0e300cd032e0658066818b0314033406f80de019a06fc0df00cd037606e80668247048c03340818102019a128c5991879029e12880a682c305840ab4145828a09e216bc549070d00660e78018833f1b240cf424b8496099205fc29f08fd01f603e8228803f007c05f42cb801a0bc2150c12d0a6100a60408028853710742014291883a1022146c41d0809039622880e4850f112407242698896039212fc3ff01c9095e26680e484ab10f40724253887e0392126c44101c9092621980e4848b10c4072423d8c860392043c08701c908ee1fe80e4846b1004072423388760392115c44301c901ce03980e480ef01dc07241ff8aaa03920fbc41501c9036e0c08488809f0734027401781b6046400b41e5905e019a05ac3dd016a0f048e741e38d720e7a0e9c0e509b2019a0dac4d701c9020e041806683633c5c9a78f568313062480c41a1856a04d690b813500cd067614c816b02610626729810b1d8d04367218785021a3ada0a9c2b505e5004622680e5001200440a98189084239cc12a8e60831314f48924011889a03940048189033a109c22e8010833b12ac0044189883e10947264125824a00220b6c2551fad05867ed82552029054e8578255225505167ec82552025047e18c8a8081ff03fc08f829b07d9049e2d2829b114a11ea092c28d06de0e4208fc0ff0536099c89340ff9dde3c6412e846281db11340da40e789960392063c23100b9020649f88210b46039caa697090a7e03b404080c7093d03b6073882100c604dc076813081eb01d446384a8818f0aec3568fdf08a90206aa680e703022084223845f018e0b8c15093690101031e0c08821088e576c06340ed830220840d3859f024200e4092818881d33f3c71e81051e55038672a952d20350336355823d0d4e06bc1d9841725f21a942c382bf0e021bac43e40c79042024a058c55d01c9029680e90570d9a417a02ec2930bce0c0c05280c7052a19640b79659094613d432d805d0162176c2f18813019e03342d785a90b5a59dc39f963b02c203a40f240a5852605bc06785e70bb6178c14a88130ba603840c9819b014a03d427a80ed0b5e49ba07ac0f5052603840cd85e70bb6178c14a816f019e064c06883b11026196432d830305de0d44272945881eb0a5432d8659052603842d4811909fe19b2052c5e30162017407095f30526179c2ed829502de033c0c980d11026196432d8303059a133c3368ae309ea029403389a3047d038614980e101220a52076c01309ea58bc2d5926e81c3178c02e81a508461c6a063c0372cb20bfa058c16f052a0a4c04885db0bce178c2e9823b00ba473c483405d85260a54070916d0606179c9b483b101a2082402e82cb059a07dc0f6834509460bfc19781e3016101762f3829301c20a549b480d106060174b2c84f12c760bfc048926c80bb0a4c070829526d203448b680c70bce196432d8303264e03b4251826100ba03d46d28da104f23f64336833d1ee503d652183510ab21602076c01309ea060cb1785ab0199038614a816f0a95031e14a80c70a961bbc07a40c7852a0a4c2f185db0ba6179c445830322da03b406382cb01c203dc27284e303ba22ea070d16d2cee179c9b486590cb6034417f80cc818f179c149829526d203441d8916d2cee196c18181ed01c2031a076c5e705260a549b480d1076245b432d830309ea128c17784e5023259649eb85c281c3179c32c865b03ee150417f84f5019b02442c640c78412034416582cd134607dc1a28119065e02c604580b0817b414482986bf2025) (q (ReplayFast.packedGroup 6 0x388412d81d703b2355c01b84a11c9e17cc36480170dc611fc0c48e3f0c36194404284f705b21fe43fa87f710c61e8c91e885510b6289cb1583fb0d2e1a5433d85510e62014429240858ca21b2400b836504b602144da8877052221a4725927503d613ca042c72909f501f67278e4306ca388412d803704ee390472b809b0c32096c09886ef002e1b0c0c482c51d7a0d8c111404d86ca0cfc1928e552a12391201bc08b066a04340888066806b022c00184bb098a12bc69284c7002e034400986a904c100660728519043207fca2b4003800603640458019047a00d2001c00300330364227808a80070344001801300f225dc09c400380063f2c00c945703fe04ba00cc0d90116006401ac017002a00be26486e08033000c28c820301123f2c25180d901160064143828a803314b40ff872909ce007c2e540039f960364045821f00f2128c0018fdb1f9e1b3400b828b0c52006414381ff0e510066115812f2c19000e0688fcb043e01e417f84a3000609f4176832880070a540488331034a050418f83a08003022c9148001203a034c00c8003022204240878e571e7e3b2c01b802f20be029403e801704fa0a3c4a3870320123f8c05e87d303d100be80e81111cae08442228fe3209a07142ff80350fae203401783f7047a0052017c4bb098a1b82001c001203a00640698daf04ca033c090821b0b460c9c03381370072014c04382ff15c60234274821106623f8a000c0d700c6000472b8003005e3b2c099802705464024125809b05b60a0c05c8fe30f6a1ec43ea87ab20be18041548ff311360134a0090690c3a1922017c063275d000e06b8063002e000c08980ce8007022c06b8063002e4194363905f0002395c1328ecb0242099c23782db00061ed491e8971209a011c903860520d649f419f8fe28003035c132808b02523b2c000906504ce0b8a000c1291d96048c79f809927223f8c042802f04e202e480487b1000241a4155886b1fe5035e18b92290116132426080d70b764194363905f01da084c5e140ed9cae041c1588f3e81af022c26384c1099248a425a8d250eea035c14485a3278e17ba06bd2290116035c00b84c901d9044e2dd82a50e2103b69b4895120c9035e03180d38042407205ec40709d1029e13286010c0608fa045c08b0289028e1d1836307ba007204bc3630039022e051808b012e0b04395974c812f022c04b820d01463ffc14190510ca60a04760809b04f2048448c90550eb213cc3ef9046812f022c141905101463ffc13c8e4d017a413c04b87df05ee080400b8fed0d76013482980a7055e40ea05ec08b041e078204bd04f1c9a03b4823408ba026008400c80a31ffe09e405e808b051e3b040db809701360b14161821120763fb482783631429022e80980210032028c7ff8d9f1b464144069820304223fb4827808b02fd034e0518fff017a09e409c8e4d058a0b0c81d8fed009a029a05ed0130042006482980d3051e02f41948211040a035c72640d3a026008400c80a31ffe3b0404b809b042258f482792490fea5932051c0a3028a034c00b8063202606dc04b801900420af408941459fb20cc413c40d38d72028c069826b04ee404c04b90510032084404540d38146034c4b59050822709dc10883288147028c13c9013004209d41988fd881470a94829826f0ac6414430b8965209e1aec18b40978f0a019a045c6cb14b101f605280418e0a005a010c03300320084020961b035608a2020c16f07aa025c051865d26d2120c11e860b002200dc17480868043006403e802102de025c32e9369090618fc0454021806601f4b0d860d04520104203811304860082089cffd083e108480088cf1c8101f613c814504ba090c828961b1ffd008624988cf0011006603e802102de025c32e848300fa00840a2809700321804045c60b02c2124c20f816c8043024c067801901661c9c045401981b21cbc03e8197012607d438993a710a61f0c2278019002e090414a83a501a2032405980211e72044c15e9053056a035e9348fec80430354419863d01ae0084357401980fa090414a809303ea0344064819701b202f4116844f057a0aec00c8f39207618f406b87630d6a1aba120c09303ea01f40cb80d9016619ac13e8241002e1cbc389844f103e16447ec8fff1092207427c847708b2116c9504241812609640fa80d100fa065c1da82412cf2240c123801d06270e4c31b4247920e141c290424181b2113c7ec9057208e1ba436c81c50bfe413c941905283eb01f40cb80d9089e05120cbc093019e025c9b480750ee6065a03ec09312c201f482881f501b21cbc22780cf11961c4c3b08329097a077a0fac96120a207d406784bb0e2507d64b088cb0d164a4a03ec1cb012601f40fa80cf11961a2c12e849283eb02cc045c7130a7618e410385c280fb024c03e808b019e03640f0844f209d03662ce86e50b89022e465825d02ad01f604989610c5a1b24194808b03ea033c03e868b056e09741f2827906e611ac06c41f581262584316832903ea01f415b825d057a09e41b98241062507d613a8fff022204242278e4103ea3cba045c09312c218b41948247033e033c0458fed022204242278e3f1e5a07d608c877e8117024c06480cf0bca0b0c09c8057159a022c0fa814909cd067e329819e817b02f488690190d96418219ace211c86) (ReplayFast.packedGroup 6 0x9fc2c1875301760a5414982cd059222240218541028603c205dc3a304fe161c2c1818709a61264259858f005a023c005824505be018c09d8889093e028407b84a306160a12051c363003a028c1d1802d017a0a54031845f0016094c158827f0b0e061c2bc84990966163c016890709da0c6c13d8141016602ec7f98e571fc63cfc2fd8948817b182c82d40bb855614543058294815f03e409d40ad82a60fa2052c33f01c1023e0058253005a033c047831505b611fc149408f805a002c1298255019e0b8c024c219012500ee23982f28017002c171800b019e00b414e860b080e011c170400b805a00ec05280490b3e002c0568055076a023a056c02d053a239c30580ba809300b4024829b076a0a72005c00b05e200ec01680af015a032402a85d50bb2010c35480b50b3e09cc0d240b58b12060c17740ad814a00b414e860b015a101a057c59f014a002c178803b005a183c0ed850100aa101c0d4850d0a0a18441f483270302152c37782f3019a0ae415a8aa704321d8a052c063007501b62cf81a680770bac005c00b0c16101c14d85530595002e01d800b0c1e076c09080558086101a01dc2e300750126021828c801701242ce802d051a0a6c0058043008e1754473811e806f00dc09040498aa6490402384070baa00ec024814b005a015415095c100da07743a880b480db0c641bd40558aa64904023803b009203f40a581fd0b3a00b4050831b0b460a9417740498df6570201dc59d0b5200b414e82950086101c14685d30c1e13bc2a9924103265704024803b0f1a384c1c1837a809300b414e8043051a154c203860f248257040c984ef0d3e167400b80a5005a0a74021828d0aa6101c307924103261a7c2d480170baa0a7414a822d0cca2b8c03688be808b1aec1dd40358e720552016c7df0092184c203802d051e09d414080450d7208f401a87052c3201440678ac905860154804906520be067c7f94055a27e44e487590c7130a194c1df40358fbe184c0248407008a00b4140827528ae07fc0e58055015e00d43718b09025d00d614081ff0396033c01a812e815f06d406c40558fbe184c0248407008a08f4016828128ae07fc0e580552c3204bc02d821c80ab08f40ff81cb025e07dc03c80e4808b01541cf8044814b4f2445f404580aa011400b802d0502033c14780af017a02e405240bd805e0ee205cc4950275029602a8045002e00b4067828f017202f4052802f2c3246ea05ec6c90d9646d47ae9619020a3a3205cc055002e00b414080cf005e44ccb0c89211ced02967b081051d1d01563098049080e036430987df0092515c203802d051e0a0400b804503fe072c12295c103ba04bc02a92130eee22fa022c02d0c26012420382550502000e00180ce805f1304017402d805a0a0c0e580490c26515c20387df03fe04bc03c800501bd00660fb807903de0062016c7df014a0b6c14c81cb0092184c4819457002601143ef80a505b60a6401681cb0092184c4819457002604d4752822f2eb2008a052c7df05be0292009c01302960c12052c005005b515c3098049080e240c3ef81cb041a01e4016406b84ae005a022c0e302d5005607c8014807f005407c9432802b00fc03180810e16185409d80150c2a0e7c82b403f80d6476429a81810b5e011401f85a1033607042f385eb09a6384c16484370d4e1d5a022c06b052601148ec813d266e036a035d1d902c604f499b81cf0b4250cc0b5806b008a02fc15182150125026e11b801c81330c0c5aa836306c243c204bcf17214e4674aba9196802b005c00a84b507d50246b7586f0811f08b414a408d87c20072043c22d0039021615d829480fb22bc00e402180420db2026c60d12a900de023820a804f0e5c3334005806e024c002804d010a021c0c4802700fa02ac0ec81d7011a023c0da8407291e1bd455c408f80fa001404280870312009c04690171fce1ae40ba8ab8811b02ac0858ec50efa3aca03ec027013200da013c08f0126001401b8ab9020616fc00b8091010e0624042804d00fa02ac45f81d903ae02347f38eb7202e071c30d80270ca21fcc80884710bf2025c33e88430eb21c1c1974097a13605ec80d85090e99023608586bf1d8901f600b809312d608a40eb808d021601f43f98c671d925ad43a6408d84520232048c0370122021c04b809b053214b40988ab908be0ae43ae409b812600dc0438097009a02ac0ec81d701362ae404286f502620a6477c8327044a14b484f815481371704ae0855b0b7a082a04bc037012e02663778ab8812f00dc04780918b822ae2047c39f157102367fa8fe7044e3ada043c04d006e021c306905a810f023c098408582620b0c55c8131012601341028005006e062419682b50c1a1bbc114801703ae01f41b68ff50262016c19382bf03e207b475e8191012d01f608586c31d85014605786fd002d01360268fcf053a0db419f832520365424805404d853a0014085837f1d620cfc1928ec92a123ae2002c093000a0a740268e3c800b390c1b28e2104b604c402882771c82026c0028e4f00fa38fc16181890d86537cb1e40059c42390c1b2825b00a209dc720809b006e081471f80050312186ca3e963c800b1bac0988495058a195c5c18ebd0eca0d8c00240519cae394414c8e43006e04c402882bd0dea062435f801680a3394414c8e4306ca)))) (q (q (ReplayFast.packedGroup 6 0xc194827d012600b410b4003801600ac001802d006e004c16491a5059e08bc00380e3053a04842949766800f005401b8013059208bc16791a5001600ac00c803b00620924016829d2ece002c015801b092e03ec003840a8077002c015829b001600ac01b8013059e00648d28031825e014c0024019849a0a6c2818120802b00dc00982c9045e0b3c8d280150229004e009800b005600649b6803a8033002c01594b48027002c01580310026015422281ff065209f4b2c80c6802700c401e859f005a0ec4005802b064e0a4c009822d0572008c00e8445080e006403983130ad100c6018803b801600b414e829304fa0ae409a4037805a002c01b8043007a06841494037839a002c015802d120600c414982b5006e0c1402b8134806f00b4005802b12060ec40e6809303de14a420780368063002c015800380aa000a015c60b0c0a0ca2005c00b04aa00ac0da80170092014445f802b009200c400581b5002e16a412a824504660b7c01d81cd054e0a7c0df804b0646011c2a1834d050900ee16f80510056012400581b5002e0954022801d062600ea022c2df00a200ac02785bf0636012400581b5002e074c07385a904aa091411981ad008a41041de8284808b08b41d182d105aa03ec2c1804505090146015804f0b7e0c6c024800b01ce06d42d48255048a094c119802d00a2017402f82df05620a947ef80a10646010c0e885e100d2018400e8187120e0e2431287530afa08248e740699ff640fc81e8feb2da23cda030c35f0b521d8c8f08285008a0bfa02fc02d00920174028802b009e16fc18d800b03a606d42d48255048a094c119829d074a0a5410c8043037e08b415e85e101461d8c142804504a10176157808480a30aac173404f801608cca77802a8097160c299945d054e0a7c155817904fe1d8a024c02d0016094c12a80310096013c13880bf0091013e14982df0b85012e015860b005a59e413e82892b8201747c2404780be0d2c0b4404582ce0e642a1403b82ae01140de4031823200ae005825504a600b4015809700760ad4018827d009100c604b802d0016094c12a802b00760ad410c82bd045a00740288031073d00ee015800b04a600b404b8255009608c410c803b008e023c30780e9014a030a023c1cf009d00ee04b804b008e023c0058253008600ec11c4047805600b404b800b04a609540258219056e011c6fb815500a1012e04b808f0016094c034813b009600ac016809700d2023c09d8047001608b404c8df7003a0954129805100c20acc0184061805a002c1198253048a00ac04b808f045a011c04c8df7053a102c2e885d50c1e01a4206825500a2018411781cf03861d8c0514061845a073c2d6809f059e02b43c58aef0b06082403040ad8b5a14cc313877103f1027e1e5856c80d300b404b80470016023c015822d013237dc00e825504ae005c04f831300d1027e0058257012e023c12986b5013d028e8078e49020a3cda04fc45f159102661298043046a0a7417986ef0365025e01582a5054609bc031808f0016091409d85a3093d011e0058255005a094c047802b045e08b412f8047039e025c09d80b50b3e027a04bc00b04be08ec015808f04aa09141298233005a018c35c8231045e08b402381cf0b3e026414e80130dde008c056887d05e65b1407982b90ec6025a04cc09904fa08b4118806300a200740e780a30566173413140a380c602ba04cc06304fa0144116801d0132028c15980af843200c61898030813308b411881cf056a02640d7862b0e761cdc386856c8147018c11881cf059e028c0d781fb025d028e0e780998bba0892023c2a5056e0af410c804700971b8c5644047803a04ec35a83130a3d00ae025802d011e02bc05c80470016094c015823b01320abc05140af80c602ba04cc4ef027607f42d5848f0d5a1acc35a81af08be0b1c04c81b10e2a1c3c3369242805700b4047804b0172011c005825504a602ec03182ab055e04ec35a80bd08be435c015919b1eae3a1c2fd90a681770a54b3c8292817302e44cb80af8db60a52025c047005a023c25083ef00960b4c16f80630176035405780c9019a182c05080b3022e1efc3e0881d109a0ebc5e18b17179a2b1c2ca9404819b0324a89936d02410326047804b00c604ec05d80f7001608cc063c1fd025d02ee0058245005a023c02580630276127c2c48573013f148490381a48097012c01682950c16031c047800b04a63e14564404b83fa002c0168233052a0a4cb3c808f025e03dc09d86ef005a023c0058233052a0a4c305967904aa011c02582bf025e03dc09d86b920123fcc82f8fe30fa64072025c293013e0a5406382c9234a016c2948f851a020b1a023c02d008e012c06382950c163e14132404b8346011e01680470096028e05e82948097011c051802d011e002c12a825300c60ac4155813b0d6a117c015d07d1cda44147a390c10056012c1cd404781460e8c05d81fd00c6005c0058255008e400480186bb2009011e0058245011e018c09d96e90c160a2406480472ece053c05a890300261222064c2890c16023c031813b05be0e8c00582452e160b54341860b00c60e8ca56839f015e1aac3b140bb805a031c14a8293059a0b248d283b10c1659e402d85291f0a41f419e8f948147028c1d18363003a134c24c84b30b1e00b40058233030e) (q (ReplayFast.packedGroup 6 0x56bc45188490746172c96d803f02ca4bc40519276802f004c00687650032055400480110e52538416e86230c4219e425f83331b9d004e0068009000600449619337176a0e8c00b80130171005e0068765003203aa009c393085a12fc32f400f82b2062c180400d801a172431080090022188c25f85910a9e1c7c2da884925b655dc978806c801b003420c8003079a1c62006c00325860034342800900221c5c25f8c1301710036b248002801300642fe800300320024058946101121cba004d2c3003219a41eb86e1252e00441f88009028e05340a484fd01de0b5c348400980324b0c33486e1252e04840598663196e03e4348400785ba0cec1ce4003804e00640788007000609b400886f9097e16442a785b510924b6cabb87db014a5a9a001c00704da001c00190e506ce004437c84bf2942212496d890d000e0024017836a8013021c01e80070e5a0c5c05080530012077c0d382cd01a218c401b836a801301543a2808700a6001c046824f0df20c5c00886a111d61a3c00782c88007004437c84bf0b22006401480030d421a3c024845711e2144c12787670eda1d143a583a300a9001e003803d002e002487297430c1e004a004c017002200349d3884923f20024003802100224e9c42491f90ce626ec38c4021810e00f40fe802f0066014c1878638802f004400684bf002e01ac0454017802200349d388470012001c00b86990d5e1cf40194017810e0c5c008811b26de1a3c1d182c900a6003e166805b063603ea006c009000e1b7c38980170de1001e00386df040e2ed4389889301221c5a003c011274e211c413817d244e32c42c88893097e001c35b8435040e022c3428a5b00d5001e00893a710920024024800721ca00acb75871908ce19ca004c011062e00340078009274e212496d87db0e321064b75802a8013197c1ca874900421c8400480ab03320092007c00d00220c5c00c800f0e2e015c05f809b01562e8c389807f05d1003e008800d097e003c05b93a71092207433b856125b60112007c3170032106402b80bf011602ac0cc8ba2801b003c0088765112600d49d3884900821c64006863680834b6c3a3804a806b003c44987650de20034389400f8b26164432f400d83da0574008800d062e006401e807d001e00d4074804701a6040402081990439009e00c8011004e17f409f85c90c461c942c893a7112621242e592db0b8618843a38033009719dc022c397264500ce0178087015a013c05d40298032077c0014027804e01a42e54027803229d4a998620803f046403d401b823204fa00cc1190052027200bc087005e057405180ba8023006c2e58317012a079400f801701660314065803300220194172806f0256047400c840f0152008402585730936009c1cb83090c96197a008c317012a079400b96790b8e01d4064804d0021006618b807502560062019c01f062e00ca00bc317012a07940498121010605342f6806701ae0754026828d002d007e18b8095019e024c0418131019e048406f80dd081d006e18b801f0036033c049812103da020c0a68149043a019c06f80450339006e00f8119062e018400d807480c30c5c2f2832b062e07b40418062803f0c5c00f80fd003e03d400dc15500d201842ba801b01e5007e07f80f5062e025406780930436018400f83b102aa01cc03885290072008c0a084b680e70c5c03380bd11a9007e067821b015a018418b808101ea03c407f8095003e019c09880df03aa03742a685290e9a3014310401f862e033c04981d90bca0254675801f0e761cd403981b902aa031a07fc121019e088403080f5062e055407ec07501ef099480e824304ba4024b0d906481eb020404e40ab815608a4b0d83d4803f0484041807104060bfc00f848881e70c5c0b983170b8e05ba078c0cd07a1025604a80cf064d03b63ba80b106420b940a6826881d316dc0aa80d6819b0164370406d80920334399806c805754cc31b401b86be00aa00bc01b002d006600c801681cb1ae417540e38d7203f2070c6b90275036e35c909a803b06b400e40d781ea005a06ac6b908a901d603a801681a70a5c00b40cd803a0f1400b40c98392005a063c177002d030e35c8436817f063c00e40bd8c22005a014c029002d02ee2ef801681734aec00e40b5831a0072057c6b926d102b645b801c814b057c00e400f801e0072051c357003902862c7801c813f15e400e409986be1daa04bc5230039023e35c8754810b1ae493740739026005a036d3a1003901a600e8fb5002d018e470801680c3206400b405f8d7218ea02ec6b918f5015e3a1801c80ab0b5400e405389320072028cb850039013e3a9801c809b1bbc00b404b8db2005a024c6a7002d011e31f8016808b1bac00b403d830e007201dc30d003900de185801c80631ae40ee402f877a0072016c31105b900ae2c1858b11a6086a00dc12501fe12a421286f5024d006604188cf0e0a013403a4015872609b2003c003032a002c003868d0519001e001800b01b1000e0018063002e0b8c017800680270154036400780061234001800705460ab4009800b005a42cc17c90d9237a464c88191d10fd21e8c0f34007800e000c031801705c6131c0058307096a1304384401380060aa40058063002e0b8c00384c7060e0b7c00b84b50d5d001e005808a800700dc00982c90016) (ReplayFast.packedGroup 5 0x5e0c09297284203e434c401582320014334804b00220d9cb9286c48023001c2c884570061003e0408011013a001c0088081027e00140078599112617f2008c7650232003c002839301d5003e00380810eca001431080990232198c2c88025085900160028119007a122c3b2815500ce1212001c6210012000c35840058c42001c00085b1003a007a001c0070e8e166403b859d08ae00ec02b804f05a60c6c40d8055000602cc0908447000a024c0c1803900f2008a004c0e701b1001e32f86f1000e1b7c311811903ca057437082fb0012033c09081471b9e128400b801101da1c22005c0cf025a014c07b80c0800f001c08c8622800f1b8400c85930026153c2dc88471092212c97492db10ae1c7c9b0802d0de2014438b4001800203c400392c30bf9001e00080f10102008400986690e3a1ca48df805f000e003c2fe400180561d2400a80250026166401485b90a9e211c424804725b6119c1ca875b0b3200a400090651b5a3654005803517ea029c826846900ba3b2c4bf81ab1fc500ae0098029007a00ac6d7800120ca014c005802f0cf2167c02281a700c6033a017c48b00661d3c835402b8b3200942dc884900525b7200ac01500561c7c0408599004a16e442492db00521d6c3a2884d10fe00dc05a402b804a153c0148564802b166401285b910924b6c0158015005d00ae2cc80250b72213443f884b10ae212496d884725d2153c01580370b320234127871f005900de01b87412aed00ae2cc80250b72211c97480130056014c0ad402b807a033c043808d05c6016c12793b7013d009e2a48029004e0fc49e1817101661d2404b400980a600ac0044063ab4e5ad403181fe808b182401984ef0089019e0fe82070e51010e005804305d1001e188800680cb017c0454003a98a000a031c0e500050186071800280bf0384001405d81b6000a02dc0d50005015e217800280ab030c0014053815e000a027ca73000501363af80028097145c0014049811e000a023c9ef000501160428002808342d4001403b94ba000a01bc94d000500d602f8002806701740014031abfa000a017d53f000500b66088002805719c400140298cde000a013c4b90005009625e80028043130400140198992000a00bc4c30005004e0f18002802312c4001400d8062000a004c3970379000e00480110026003405884c500064a5c00c808b01f20bc2006c00d0eca00640aa80130a8a002400180110e6218842c9871f0c4612fcad787cf1092172c1d192db160200fc97892f7007600b4bae8a708027004c00b871f0c41005e0098621001a1cc4004854f002e167c00980030022164c3a38623097e))) (q (ReplayFast.packedGroup 3 0x14006801b000e0bf4002400d800a06ec01f83cf01021674024800d00c20bd2002c007000a002e0008718800b001c00080030832001c00280cd004a019400981f30116002c10d4005800e0004993826c800700140078015000617f4025813f030250842e54003800e167400a80110cf218840018723004d004600a801100f6005400885fd26660062008c019002e052c0a880150e4a003c002804b002204fc358816503160d1a00cc0150b95005e2cf8015001e00140d28121030a060409f804b0bfa1a340219680802b0c740078015002e001c08c80010cc5005e003800f0042001402580110a8e005c026856504d9) (q (ReplayFast.packedGroup 1 0x142c20c4009800e0024000826d000e0004002800306f21062004c0030232172400d8119000a06ec01f8009001a07f420d400d800e18840208678800b) (ReplayFast.packedGroup 0 0x1c0048059000e00042d8800a8003001c00482fd000e001400180010026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37005 : (runProg 6 (evenMask 217) (s37005,get4 s37005 0) p37005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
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
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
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
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6271 := (m.poolC false [15, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6693 := (m.poolC false [53, 57] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h60 h64 h78 h80 h87 h90 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u28 (R u26 Z1417 26) 28) 60)
  have u32 := (R u60 (R u28 (R u26 Z1426 26) 28) 60)
  have u20 := (R u60 (R u28 (R u26 Z1428 26) 28) 60)
  have u12 := (R u60 (R u28 (R u26 Z1429 26) 28) 60)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37005 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3610,(R (R Z7327 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z1016,(R Z4793 u20 20),Z1016,Z1016⟩,⟨Z1773,(R Z5462 u126 126),Z1773,Z1773⟩,⟨(R u113 Z2549 113),Z6630,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z182,Z3830,Z7425,Z182⟩,⟨Z1133,(R (R Z4941 u12 12) u20 20),Z1133,Z1133⟩,⟨Z2008,(R Z5694 u27 27),Z2008,Z2008⟩,⟨Z2773,Z6852,Z2773,Z2773⟩⟩,⟨⟨Z356,Z4232,(R Z7611 u64 64),Z356⟩,⟨Z1245,(R Z5043 u12 12),Z1245,Z1245⟩,⟨Z2195,(R Z5785 u32 32),Z2195,Z2195⟩,⟨Z2890,Z7001,Z2890,Z2890⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4566 u32 32),Z7789,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1507,(R Z5322 u20 20),Z1507,Z1507⟩,⟨(R u109 Z2322 109),Z6198,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3255,Z7190,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,(R (R Z7345 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z1042,(R Z4844 u27 27),Z1042,Z1042⟩,⟨Z1850,(R Z5484 u102 102),Z1850,Z1850⟩,⟨(R u113 Z2604 113),(R (R Z6715 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3879,Z7459,(R u65 Z225 65)⟩,⟨(R u87 Z1176 87),(R Z4960 u12 12),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2049,(R Z5716 u32 32),Z2049,Z2049⟩,⟨Z2819,Z6904,Z2819,Z2819⟩⟩,⟨⟨Z383,(R Z4324 u27 27),(R Z7666 u64 64),Z383⟩,⟨(R u28 (R u26 Z1310 26) 28),Z5213,(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨(R u43 Z2223 43),(R Z5816 u126 126),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u60 (R u26 Z2962 26) 60),Z7027,(R u60 (R u26 Z2962 26) 60),(R u60 (R u26 Z2962 26) 60)⟩⟩,⟨⟨(R (R u78 Z718 78) u80 80),(R Z4626 u102 102),Z7819,(R (R u78 Z718 78) u80 80)⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z5372 u20 20),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6270 u16 16) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3318,Z7239,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R (R Z7374 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z1096,(R Z4868 u102 102),Z1096,Z1096⟩,⟨Z1877,(R Z5508 u126 126),Z1877,Z1877⟩,⟨Z2670,(R (R Z6766 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R Z272 u14 14),Z4016,(R Z7500 u64 64),(R Z272 u14 14)⟩,⟨(R u87 Z1192 87),(R Z5003 u12 12),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2065,Z5743,Z2065,Z2065⟩,⟨Z2846,(R (R Z6926 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z440 65),(R Z4364 u126 126),(R Z7686 u64 64),(R u65 Z440 65)⟩,⟨(R u26 Z1326 26),Z5264,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2240 107),Z5843,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u60 (R u28 Z3067 28) 60),Z7076,(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩⟩,⟨⟨(R Z775 u80 80),Z4692,Z7843,(R Z775 u80 80)⟩,⟨Z1611,(R (R Z5391 u20 20) u102 102),Z1611,Z1611⟩,⟨Z2478,Z6334,Z2478,Z2478⟩,⟨Z3395,Z7285,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,(R (R Z7392 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1112,(R Z4896 u126 126),Z1112,Z1112⟩,⟨(R u109 Z1936 109),(R (R Z5672 u27 27) u102 102),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2719 113),Z6788,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z331,(R Z4096 u12 12),Z7569,Z331⟩,⟨(R u87 Z1229 87),(R Z5022 u12 12),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R Z2097 u102 102),(R (R Z5764 u32 32) u102 102),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2872,Z6959,Z2872,Z2872⟩⟩,⟨⟨(R u107 Z554 107),Z4520,(R Z7732 u64 64),(R u107 Z554 107)⟩,⟨Z1467,(R Z5286 u102 102),Z1467,Z1467⟩,⟨(R u45 Z2300 45),(R (R Z6038 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3182 u64 64),(R Z7169 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z933 u90 90),(R Z4746 u12 12),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R Z1675 u80 80),(R Z5443 u27 27),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2514 113),Z6506,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3505,(R (R Z7305 u16 16) u80 80),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R (R (R Z7331 u16 16) u64 64) u80 80),(R u65 Z20 65)⟩,⟨Z1022,(R Z4801 u27 27),Z1022,Z1022⟩,⟨Z1781,(R Z5466 u32 32),Z1781,Z1781⟩,⟨(R u113 Z2553 113),(R Z6650 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z187,Z3858,Z7432,Z187⟩,⟨Z1137,(R (R Z4945 u12 12) u20 20),Z1137,Z1137⟩,⟨Z2020,(R (R Z5700 u27 27) u126 126),Z2020,Z2020⟩,⟨(R (R Z2784 u102 102) u126 126),(R Z6868 u64 64),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z363,(R Z4248 u126 126),(R Z7629 u64 64),Z363⟩,⟨Z1254,(R (R Z5049 u12 12) u126 126),Z1254,Z1254⟩,⟨Z2202,(R Z5791 u102 102),Z2202,Z2202⟩,⟨Z2916,Z7005,Z2916,Z2916⟩⟩,⟨⟨(R u109 Z657 109),(R Z4574 u32 32),Z7794,(R u109 Z657 109)⟩,⟨Z1515,(R (R (R Z5353 u20 20) u27 27) u32 32),Z1515,Z1515⟩,⟨(R u109 Z2326 109),Z6228,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3262,Z7198,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3682,(R (R (R Z7352 u16 16) u64 64) u80 80),(R u1 Z37 1)⟩,⟨Z1067,(R Z4849 u32 32),Z1067,Z1067⟩,⟨Z1858,Z5489,Z1858,Z1858⟩,⟨(R u113 Z2617 113),(R Z6730 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3883,Z7468,(R u65 Z232 65)⟩,⟨(R u87 Z1180 87),(R Z4965 u12 12),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2053,Z5721,Z2053,Z2053⟩,⟨(R u87 Z2823 87),Z6911,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z391,Z4334,(R Z7672 u64 64),Z391⟩,⟨(R u26 Z1314 26),Z5217,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 Z2227 107),(R Z5823 u102 102),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z7036 u64 64),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z722 78),(R Z4636 u102 102),(R Z7826 u64 64),(R u78 Z722 78)⟩,⟨Z1599,(R (R Z5376 u20 20) u32 32),Z1599,Z1599⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6278 u16 16) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3352,Z7257,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,(R (R Z7379 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1100,(R Z4874 u126 126),Z1100,Z1100⟩,⟨Z1884,(R Z5658 u27 27),Z1884,Z1884⟩,⟨Z2677,(R (R Z6771 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨(R u78 Z281 78),Z4036,Z7513,(R u78 Z281 78)⟩,⟨(R u87 Z1196 87),(R Z5008 u12 12),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2069,Z5749,Z2069,Z2069⟩,⟨Z2853,(R (R Z6930 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4476 u27 27) u32 32),Z7700,(R u78 Z486 78)⟩,⟨Z1399,(R Z5271 u32 32),Z1399,Z1399⟩,⟨(R u43 Z2244 43),(R Z5858 u126 126),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3115 45),Z7109,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4716 u126 126),(R Z7850 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u87 Z1615 87),(R (R Z5396 u20 20) u102 102),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R Z2485 u80 80),(R Z6346 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3463,(R Z7292 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3810,(R (R (R Z7396 u16 16) u64 64) u80 80),(R Z163 u12 12)⟩,⟨Z1121,(R Z4926 u12 12),Z1121,Z1121⟩,⟨Z1950,(R Z5676 u27 27),Z1950,Z1950⟩,⟨Z2731,Z6806,Z2731,Z2731⟩⟩,⟨⟨Z335,(R Z4103 u12 12),Z7576,Z335⟩,⟨(R u87 Z1233 87),(R (R Z5027 u12 12) u126 126),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R Z2101 u102 102),(R Z5769 u32 32),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2877,(R Z6970 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z559,Z4532,Z7774,Z559⟩,⟨Z1477,(R Z5296 u126 126),Z1477,Z1477⟩,⟨(R u45 Z2309 45),Z6066,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3234 u64 64),(R (R Z7175 u16 16) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z4769,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5447 u27 27),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2518 113),Z6528,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3521,(R (R Z7311 u16 16) u80 80),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3652,(R (R Z7336 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z1031,Z4808,Z1031,Z1031⟩,⟨(R u107 Z1815 107),(R (R Z5471 u32 32) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2557 113),Z6682,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z191,Z3866,Z7441,Z191⟩,⟨Z1141,(R (R (R Z4950 u12 12) u20 20) u126 126),Z1141,Z1141⟩,⟨Z2026,(R (R Z5707 u27 27) u126 126),Z2026,Z2026⟩,⟨Z2795,(R Z6883 u64 64),Z2795,Z2795⟩⟩,⟨⟨Z372,(R (R Z4274 u20 20) u32 32),(R Z7642 u64 64),Z372⟩,⟨Z1299,(R (R Z5056 u12 12) u126 126),Z1299,Z1299⟩,⟨(R u43 Z2210 43),(R Z5800 u126 126),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u113 Z2930 113),Z7011,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4586 u32 32),Z7803,(R u109 Z664 109)⟩,⟨(R u26 Z1524 26),(R (R Z5359 u20 20) u27 27),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 Z2331 45),(R (R Z6242 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3300,Z7223,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R (R Z7365 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u87 Z1072 87),(R Z4859 u32 32),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1864,Z5495,Z1864,Z1864⟩,⟨(R u60 Z2642 60),Z6737,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z244,(R Z3974 u12 12),Z7477,Z244⟩,⟨(R u87 Z1184 87),(R (R (R Z4994 u12 12) u27 27) u102 102),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2057,(R Z5727 u102 102),Z2057,Z2057⟩,⟨(R u87 Z2831 87),(R (R Z6917 u16 16) u80 80),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z400 u80 80),Z4344,Z7676,(R Z400 u80 80)⟩,⟨(R u28 (R u26 Z1318 26) 28),(R (R Z5248 u27 27) u32 32),(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨(R u107 Z2232 107),(R Z5828 u102 102),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R (R Z7056 u16 16) u80 80),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R Z746 u16 16),Z4652,Z7833,(R Z746 u16 16)⟩,⟨(R u87 Z1603 87),(R (R Z5381 u20 20) u32 32),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨Z2435,Z6300,Z2435,Z2435⟩,⟨Z3372,Z7263,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3763,(R (R Z7384 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z1104,(R Z4878 u102 102),Z1104,Z1104⟩,⟨Z1888,(R (R Z5663 u27 27) u32 32),Z1888,Z1888⟩,⟨(R u49 Z2682 49),(R (R Z6775 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4062 u12 12),Z7536,(R u78 Z290 78)⟩,⟨(R u87 Z1200 87),(R (R (R Z5013 u12 12) u32 32) u102 102),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2083,(R Z5755 u32 32),Z2083,Z2083⟩,⟨(R Z2864 u64 64),Z6935,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4496 u27 27),(R Z7704 u64 64),(R u78 Z503 78)⟩,⟨Z1404,(R Z5276 u32 32),Z1404,Z1404⟩,⟨(R u60 (R u43 Z2250 43) 60),Z5865,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R u109 Z3147 109),Z7139,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4736 u12 12),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1621,(R (R Z5406 u20 20) u126 126),Z1621,Z1621⟩,⟨(R u113 Z2506 113),(R Z6448 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3488,(R (R Z7296 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z173,Z3817,Z7412,Z173⟩,⟨Z1125,(R Z4930 u12 12),Z1125,Z1125⟩,⟨Z1962,(R (R Z5681 u27 27) u102 102),Z1962,Z1962⟩,⟨Z2749,Z6822,Z2749,Z2749⟩⟩,⟨⟨(R u87 Z342 87),(R Z4120 u12 12),(R Z7587 u64 64),(R u87 Z342 87)⟩,⟨(R u87 Z1237 87),(R (R Z5031 u12 12) u102 102),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5774 u32 32),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2881,Z6976,Z2881,Z2881⟩⟩,⟨⟨(R Z613 u80 80),(R Z4548 u126 126),Z7778,(R Z613 u80 80)⟩,⟨Z1490,Z5303,Z1490,Z1490⟩,⟨(R u109 Z2314 109),Z6094,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3238,(R (R Z7181 u16 16) u80 80),Z3238,Z3238⟩⟩,⟨⟨(R u87 Z969 87),Z4779,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1742,(R (R Z5452 u27 27) u126 126),Z1742,Z1742⟩,⟨Z2522,Z6586,Z2522,Z2522⟩,⟨Z3528,(R (R Z7318 u16 16) u80 80),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3658,(R (R Z7340 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z1038,(R Z4838 u27 27),Z1038,Z1038⟩,⟨(R u107 Z1828 107),Z5480,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2579 49),(R Z6700 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3875,Z7455,(R u1 Z195 1)⟩,⟨Z1145,(R (R Z4956 u12 12) u32 32),Z1145,Z1145⟩,⟨Z2044,(R Z5711 u32 32),Z2044,Z2044⟩,⟨Z2815,Z6895,Z2815,Z2815⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4284 u20 20) u102 102),Z7656,(R Z378 u16 16)⟩,⟨(R Z1305 u90 90),(R Z5204 u20 20),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2216 43),Z5806,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2946,Z7018,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z714 78),Z4608,Z7813,(R u78 Z714 78)⟩,⟨Z1547,(R (R Z5365 u20 20) u102 102),Z1547,Z1547⟩,⟨(R u45 Z2337 45),(R (R Z6258 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7229,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3713,(R (R (R Z7369 u16 16) u64 64) u80 80),(R u65 Z63 65)⟩,⟨(R u87 Z1083 87),(R Z4863 u32 32),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1873,(R Z5501 u126 126),Z1873,Z1873⟩,⟨Z2661,Z6751,Z2661,Z2661⟩⟩,⟨⟨(R Z268 u14 14),(R Z4004 u27 27),Z7484,(R Z268 u14 14)⟩,⟨(R u87 Z1188 87),(R (R Z4998 u12 12) u27 27),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2061,Z5738,Z2061,Z2061⟩,⟨Z2840,(R (R Z6921 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R Z404 u80 80),Z4352,(R Z7681 u64 64),(R Z404 u80 80)⟩,⟨(R u28 (R u26 Z1322 26) 28),(R Z5254 u27 27),(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨(R u107 Z2236 107),(R (R Z5837 u102 102) u126 126),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3044 107),(R (R Z7062 u16 16) u80 80),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z750,Z4672,Z7838,Z750⟩,⟨(R u87 Z1607 87),(R Z5385 u20 20),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6308,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3380,Z7276,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3769,(R (R Z7388 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1108,Z4885,Z1108,Z1108⟩,⟨(R u45 Z1898 45),(R (R Z5667 u27 27) u32 32),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2712 113),Z6780,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4080 u12 12),(R Z7556 u64 64),(R Z323 u23 23)⟩,⟨(R (R (R Z1223 u20 20) u23 23) u32 32),(R (R Z5017 u12 12) u32 32),(R (R (R Z1223 u20 20) u23 23) u32 32),(R (R (R Z1223 u20 20) u23 23) u32 32)⟩,⟨Z2093,(R Z5760 u32 32),Z2093,Z2093⟩,⟨Z2868,Z6944,Z2868,Z2868⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4508 u27 27) u126 126),Z7725,(R u107 Z545 107)⟩,⟨(R Z1410 u92 92),Z5281,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2273 107),(R (R Z5966 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3176,Z7156,Z3176,Z3176⟩⟩,⟨⟨Z922,(R Z4742 u12 12),Z922,Z922⟩,⟨Z1666,(R Z5411 u20 20),Z1666,Z1666⟩,⟨(R u113 Z2510 113),Z6486,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3496,(R (R Z7301 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z177,Z3826,Z7419,Z177⟩,⟨Z1129,(R (R Z4935 u12 12) u126 126),Z1129,Z1129⟩,⟨Z1967,(R (R Z5686 u27 27) u102 102),Z1967,Z1967⟩,⟨Z2756,(R Z6838 u64 64),Z2756,Z2756⟩⟩,⟨⟨(R u87 Z346 87),Z4212,Z7601,(R u87 Z346 87)⟩,⟨Z1241,(R Z5038 u12 12),Z1241,Z1241⟩,⟨Z2175,(R Z5779 u32 32),Z2175,Z2175⟩,⟨Z2885,(R Z6981 u64 64),Z2885,Z2885⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z4558 u32 32) u102 102),Z7782,(R (R Z617 u80 80) u92 92)⟩,⟨Z1499,(R (R Z5315 u20 20) u27 27),Z1499,Z1499⟩,⟨(R u109 Z2318 109),Z6148,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3244,(R (R Z7185 u16 16) u80 80),Z3244,Z3244⟩⟩,⟨⟨(R u87 Z980 87),(R (R Z4789 u20 20) u32 32),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1755,(R Z5456 u102 102),Z1755,Z1755⟩,⟨(R u49 Z2528 49),Z6610,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3547,(R (R Z7323 u16 16) u80 80),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R (R Z7328 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z1018,(R Z4794 u20 20),Z1018,Z1018⟩,⟨(R Z1778 u102 102),Z5463,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2550 113),Z6634,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z184,Z3831,Z7428,Z184⟩,⟨Z1134,(R (R (R Z4942 u12 12) u20 20) u32 32),Z1134,Z1134⟩,⟨Z2015,(R (R Z5696 u27 27) u126 126),Z2015,Z2015⟩,⟨(R (R Z2781 u102 102) u126 126),Z6853,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z357,Z4236,(R Z7622 u64 64),Z357⟩,⟨Z1246,(R (R Z5045 u12 12) u126 126),Z1246,Z1246⟩,⟨Z2196,(R (R Z5788 u32 32) u126 126),Z2196,Z2196⟩,⟨Z2891,Z7002,Z2891,Z2891⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4568 u32 32),(R Z7790 u64 64),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1510,(R Z5323 u20 20),Z1510,Z1510⟩,⟨(R u109 Z2323 109),Z6206,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3258,Z7191,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,(R (R Z7347 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z1063 u23 23),(R Z4845 u27 27),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1852,(R (R Z5486 u102 102) u126 126),Z1852,Z1852⟩,⟨(R u113 Z2605 113),Z6719,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3880,(R Z7460 u64 64),(R u65 Z226 65)⟩,⟨(R u87 Z1177 87),(R Z4961 u12 12),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2050,(R Z5717 u102 102),Z2050,Z2050⟩,⟨(R u87 Z2820 87),Z6905,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z385,Z4328,Z7667,Z385⟩,⟨(R u28 (R u26 Z1311 26) 28),(R Z5214 u102 102),(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨(R u43 Z2224 43),(R Z5817 u102 102),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u26 Z2965 26),(R Z7030 u64 64),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R Z4628 u102 102),Z7821,(R (R u78 Z719 78) u80 80)⟩,⟨Z1572,(R (R Z5373 u20 20) u32 32),Z1572,Z1572⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6271 u16 16) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3322,Z7244,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,(R (R Z7375 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z1097,Z4869,Z1097,Z1097⟩,⟨Z1878,(R (R Z5653 u27 27) u32 32),Z1878,Z1878⟩,⟨Z2673,(R (R Z6767 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R Z273 u14 14),(R Z4020 u102 102),Z7503,(R Z273 u14 14)⟩,⟨(R u87 Z1193 87),(R (R Z5004 u12 12) u102 102),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2066,(R Z5745 u126 126),Z2066,Z2066⟩,⟨Z2847,(R (R Z6927 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z446 65),Z4366,(R Z7687 u64 64),(R u65 Z446 65)⟩,⟨(R u26 Z1327 26),(R Z5268 u32 32),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2241 107),Z5853,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7081 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z776,Z4696,Z7844,Z776⟩,⟨(R u87 Z1612 87),(R (R Z5392 u20 20) u102 102),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨Z2482,Z6336,Z2482,Z2482⟩,⟨Z3399,(R Z7286 u64 64),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z139,Z3795,(R (R Z7393 u16 16) u80 80),Z139⟩,⟨Z1113,(R (R Z4921 u12 12) u20 20),Z1113,Z1113⟩,⟨(R Z1939 u102 102),(R Z5673 u27 27),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2720 113),Z6789,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4097 u12 12),Z7572,(R u87 Z332 87)⟩,⟨(R u87 Z1230 87),(R Z5023 u12 12),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R Z2098 u102 102),(R (R (R Z5766 u32 32) u102 102) u126 126),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2874,Z6960,Z2874,Z2874⟩⟩,⟨⟨(R u107 Z556 107),(R Z4522 u102 102),Z7769,(R u107 Z556 107)⟩,⟨Z1468,(R (R Z5290 u102 102) u126 126),Z1468,Z1468⟩,⟨(R u45 Z2301 45),Z6042,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3184 u64 64),(R Z7172 u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R Z934 u90 90),(R Z4747 u12 12),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R Z1676 u80 80) u92 92),(R (R Z5444 u27 27) u32 32),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R u113 Z2515 113),Z6518,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3506,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R (R Z7332 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z1025,Z4802,Z1025,Z1025⟩,⟨(R Z1782 u102 102),(R Z5467 u32 32),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2554 113),Z6658,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z188,Z3859,(R Z7433 u64 64),Z188⟩,⟨Z1138,(R (R Z4946 u12 12) u20 20),Z1138,Z1138⟩,⟨Z2021,(R Z5701 u27 27),Z2021,Z2021⟩,⟨(R (R Z2785 u102 102) u126 126),Z6870,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z365,Z4252,(R Z7632 u64 64),Z365⟩,⟨Z1292,(R Z5050 u12 12),Z1292,Z1292⟩,⟨Z2203,(R Z5792 u102 102),Z2203,Z2203⟩,⟨(R u113 Z2921 113),Z7006,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4576 u32 32),(R Z7795 u64 64),(R u109 Z659 109)⟩,⟨Z1516,(R (R Z5354 u20 20) u27 27),Z1516,Z1516⟩,⟨(R u109 Z2327 109),(R Z6230 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3263,Z7200,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3683,(R (R Z7362 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z1068 u23 23),Z4853,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1859,(R Z5492 u126 126),Z1859,Z1859⟩,⟨Z2626,Z6731,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z233 65),Z3884,Z7469,(R u65 Z233 65)⟩,⟨(R u87 Z1181 87),(R (R Z4991 u12 12) u27 27),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2054,(R Z5723 u126 126),Z2054,Z2054⟩,⟨(R u87 Z2828 87),Z6913,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z392,Z4336,Z7673,Z392⟩,⟨(R u26 Z1315 26),Z5218,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2228 107),(R Z5824 u102 102),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R Z7053 u16 16) u80 80),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R (R u78 Z723 78) u80 80),(R (R Z4644 u102 102) u126 126),(R Z7829 u64 64),(R (R u78 Z723 78) u80 80)⟩,⟨(R u87 Z1600 87),(R (R Z5377 u20 20) u32 32),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6280 u16 16) u80 80),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3353,Z7258,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3760,(R (R Z7381 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z1101,Z4875,Z1101,Z1101⟩,⟨Z1885,(R Z5659 u27 27),Z1885,Z1885⟩,⟨(R Z2678 u124 124),(R (R Z6772 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u78 Z284 78),(R Z4044 u126 126),Z7531,(R u78 Z284 78)⟩,⟨(R u87 Z1197 87),(R (R Z5010 u12 12) u126 126),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2080,(R Z5752 u126 126),Z2080,Z2080⟩,⟨Z2856,(R (R (R Z6931 u16 16) u64 64) u80 80),Z2856,Z2856⟩⟩,⟨⟨(R u78 Z492 78),(R Z4480 u27 27),Z7701,(R u78 Z492 78)⟩,⟨Z1400,(R Z5272 u32 32),Z1400,Z1400⟩,⟨(R u60 (R u43 Z2245 43) 60),Z5859,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u45 Z3121 45),Z7112,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4720,(R Z7851 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u87 Z1616 87),(R (R Z5401 u20 20) u126 126),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R Z2486 u80 80),(R Z6348 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3464,(R (R Z7293 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3811,(R (R (R Z7397 u16 16) u64 64) u80 80),(R Z164 u20 20)⟩,⟨Z1122,(R (R Z4927 u12 12) u32 32),Z1122,Z1122⟩,⟨Z1955,(R (R Z5678 u27 27) u126 126),Z1955,Z1955⟩,⟨Z2734,Z6809,Z2734,Z2734⟩⟩,⟨⟨(R u87 Z336 87),(R Z4104 u12 12),(R Z7577 u64 64),(R u87 Z336 87)⟩,⟨(R u87 Z1234 87),(R Z5028 u12 12),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5770 u32 32),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2878,Z6971,Z2878,Z2878⟩⟩,⟨⟨Z593,Z4536,(R Z7775 u64 64),Z593⟩,⟨Z1478,Z5299,Z1478,Z1478⟩,⟨(R u45 Z2310 45),Z6074,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3235 u64 64),(R (R Z7176 u16 16) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R Z4772 u27 27),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5448 u27 27),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6530 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3522,(R (R Z7312 u16 16) u80 80),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3653,(R (R Z7337 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z1034,Z4809,Z1034,Z1034⟩,⟨(R u107 Z1818 107),(R Z5473 u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2558 113),Z6693,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z192,Z3868,Z7442,Z192⟩,⟨Z1142,(R (R Z4951 u12 12) u20 20),Z1142,Z1142⟩,⟨Z2028,(R Z5708 u32 32),Z2028,Z2028⟩,⟨Z2801,(R (R Z6885 u16 16) u80 80),Z2801,Z2801⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4276 u20 20) u32 32),Z7653,(R Z375 u16 16)⟩,⟨(R Z1301 u90 90),(R Z5193 u20 20),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2212 43),Z5802,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2934 113),Z7012,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4588 u32 32),(R Z7807 u64 64),(R u78 Z702 78)⟩,⟨(R u26 Z1526 26),(R (R (R Z5361 u20 20) u27 27) u126 126),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u45 Z2332 45),(R (R Z6244 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3310,Z7225,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,(R (R Z7366 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z1076,(R (R Z4860 u32 32) u102 102),Z1076,Z1076⟩,⟨Z1866,(R Z5497 u126 126),Z1866,Z1866⟩,⟨(R u60 Z2645 60),Z6739,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z247,(R Z3976 u12 12),(R Z7478 u64 64),Z247⟩,⟨(R u87 Z1185 87),(R (R Z4995 u12 12) u27 27),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2058,(R Z5728 u102 102),Z2058,Z2058⟩,⟨(R u87 Z2832 87),(R (R Z6918 u16 16) u80 80),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z401 u80 80),Z4346,(R Z7677 u64 64),(R Z401 u80 80)⟩,⟨(R u28 (R u26 Z1319 26) 28),(R Z5249 u27 27),(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨(R u107 Z2233 107),(R (R Z5830 u102 102) u126 126),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3037 107),(R (R Z7057 u16 16) u80 80),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z747 u16 16),Z4656,Z7834,(R Z747 u16 16)⟩,⟨Z1604,(R (R Z5382 u20 20) u102 102),Z1604,Z1604⟩,⟨(R Z2456 u64 64),Z6302,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3373,(R Z7264 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R (R Z7385 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1105,(R Z4879 u102 102),Z1105,Z1105⟩,⟨Z1889,(R (R (R Z5664 u27 27) u32 32) u102 102),Z1889,Z1889⟩,⟨(R u49 Z2688 49),(R (R Z6776 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4064 u12 12),Z7537,(R Z296 u102 102)⟩,⟨Z1201,(R (R Z5014 u12 12) u32 32),Z1201,Z1201⟩,⟨Z2084,(R Z5756 u32 32),Z2084,Z2084⟩,⟨(R Z2865 u64 64),Z6937,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4498 u27 27),Z7708,(R Z509 u90 90)⟩,⟨(R Z1407 u92 92),(R Z5277 u102 102),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2269 107),(R Z5868 u126 126),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3150 109),Z7140,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z883,(R (R Z4739 u12 12) u27 27),Z883,Z883⟩,⟨Z1653,(R Z5407 u20 20),Z1653,Z1653⟩,⟨(R u113 Z2507 113),Z6452,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3489,(R (R Z7298 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z174,Z3818,Z7414,Z174⟩,⟨Z1126,(R Z4931 u12 12),Z1126,Z1126⟩,⟨Z1964,(R (R Z5682 u27 27) u102 102),Z1964,Z1964⟩,⟨Z2750,Z6824,Z2750,Z2750⟩⟩,⟨⟨(R u87 Z343 87),Z4194,Z7598,(R u87 Z343 87)⟩,⟨Z1238,(R (R Z5032 u12 12) u102 102),Z1238,Z1238⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5775 u32 32),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2882,Z6977,Z2882,Z2882⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4552,Z7779,(R (R Z614 u80 80) u92 92)⟩,⟨Z1493,(R Z5308 u126 126),Z1493,Z1493⟩,⟨(R u109 Z2315 109),(R Z6098 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3239,(R (R Z7182 u16 16) u80 80),Z3239,Z3239⟩⟩,⟨⟨Z970,Z4780,Z970,Z970⟩,⟨Z1746,(R Z5453 u27 27),Z1746,Z1746⟩,⟨(R u49 Z2523 49),Z6594,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3531,(R (R (R Z7319 u16 16) u64 64) u80 80),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3671,(R (R Z7341 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z1039 u92 92),(R (R Z4839 u27 27) u32 32),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1833,(R Z5481 u102 102),Z1833,Z1833⟩,⟨(R u49 Z2588 49),(R Z6710 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3876,Z7456,(R u1 Z200 1)⟩,⟨Z1146,(R Z4957 u12 12),Z1146,Z1146⟩,⟨Z2046,(R Z5712 u32 32),Z2046,Z2046⟩,⟨Z2816,(R Z6900 u64 64),Z2816,Z2816⟩⟩,⟨⟨(R Z379 u16 16),(R Z4285 u20 20),Z7657,(R Z379 u16 16)⟩,⟨Z1306,(R (R Z5206 u20 20) u126 126),Z1306,Z1306⟩,⟨(R u43 Z2217 43),Z5807,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u60 (R u26 Z2950 26) 60),(R Z7021 u64 64),(R u60 (R u26 Z2950 26) 60),(R u60 (R u26 Z2950 26) 60)⟩⟩,⟨⟨(R u78 Z715 78),(R Z4616 u126 126),(R Z7814 u64 64),(R u78 Z715 78)⟩,⟨(R u78 Z1548 78),(R Z5367 u20 20),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2356 109),(R (R Z6260 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3314 u126 126),Z7234,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R (R Z7371 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u87 Z1084 87),(R Z4864 u32 32),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1874,Z5502,Z1874,Z1874⟩,⟨Z2664,(R Z6763 u64 64),Z2664,Z2664⟩⟩,⟨⟨(R Z269 u14 14),Z4008,(R Z7485 u64 64),(R Z269 u14 14)⟩,⟨(R u87 Z1189 87),(R (R (R Z5000 u12 12) u27 27) u126 126),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2062,Z5739,Z2062,Z2062⟩,⟨Z2841,(R (R Z6923 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R Z405 u80 80),Z4354,Z7682,(R Z405 u80 80)⟩,⟨(R u28 (R u26 Z1323 26) 28),(R (R Z5256 u27 27) u126 126),(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨(R u107 Z2237 107),Z5838,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3045 107),(R (R Z7064 u16 16) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z772 u80 80),Z4676,(R Z7839 u64 64),(R Z772 u80 80)⟩,⟨Z1608,(R (R Z5388 u20 20) u126 126),Z1608,Z1608⟩,⟨(R (R Z2460 u16 16) u64 64),Z6314,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3388,(R Z7277 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R (R Z7389 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1109,Z4890,Z1109,Z1109⟩,⟨(R u45 Z1899 45),(R (R Z5668 u27 27) u32 32),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2713 113),Z6781,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z328,(R (R Z4082 u12 12) u32 32),(R Z7560 u64 64),Z328⟩,⟨(R (R Z1224 u20 20) u23 23),(R (R (R Z5019 u12 12) u32 32) u126 126),(R (R Z1224 u20 20) u23 23),(R (R Z1224 u20 20) u23 23)⟩,⟨Z2094,(R (R Z5761 u32 32) u102 102),Z2094,Z2094⟩,⟨Z2869,(R Z6945 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u107 Z547 107),(R Z4514 u32 32),(R Z7726 u64 64),(R u107 Z547 107)⟩,⟨(R Z1411 u92 92),(R Z5283 u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2275 107),Z6014,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3179 u64 64),Z7159,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4743 u12 12) u102 102),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R (R Z1672 u80 80) u92 92),(R (R Z5413 u20 20) u126 126),(R (R Z1672 u80 80) u92 92),(R (R Z1672 u80 80) u92 92)⟩,⟨(R u113 Z2511 113),(R Z6490 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3498,(R (R Z7302 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z178,Z3827,Z7421,Z178⟩,⟨Z1130,(R Z4936 u12 12),Z1130,Z1130⟩,⟨Z1969,(R Z5688 u27 27),Z1969,Z1969⟩,⟨Z2757,Z6849,Z2757,Z2757⟩⟩,⟨⟨Z348,(R Z4214 u32 32),(R Z7604 u64 64),Z348⟩,⟨Z1242,(R (R Z5040 u12 12) u126 126),Z1242,Z1242⟩,⟨Z2176,(R (R Z5781 u32 32) u126 126),Z2176,Z2176⟩,⟨Z2886,Z6988,Z2886,Z2886⟩⟩,⟨⟨Z618,(R (R Z4560 u32 32) u102 102),Z7785,Z618⟩,⟨Z1500,(R Z5316 u20 20),Z1500,Z1500⟩,⟨(R u109 Z2319 109),Z6174,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3246,(R (R Z7186 u16 16) u80 80),Z3246,Z3246⟩⟩,⟨⟨(R u87 Z981 87),(R Z4790 u20 20),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1756,Z5458,Z1756,Z1756⟩,⟨(R u49 Z2529 49),Z6614,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3589,(R (R Z7324 u16 16) u80 80),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R (R Z7329 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z1019,(R Z4795 u20 20),Z1019,Z1019⟩,⟨(R Z1779 u102 102),(R Z5464 u32 32),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2551 113),Z6638,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z185,Z3833,Z7429,Z185⟩,⟨Z1135,(R (R Z4943 u12 12) u20 20),Z1135,Z1135⟩,⟨Z2017,(R Z5697 u27 27),Z2017,Z2017⟩,⟨(R Z2782 u126 126),(R Z6855 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z359,Z4238,(R Z7626 u64 64),Z359⟩,⟨Z1247,(R Z5046 u12 12),Z1247,Z1247⟩,⟨Z2197,(R Z5789 u102 102),Z2197,Z2197⟩,⟨Z2892,Z7003,Z2892,Z2892⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4570 u32 32),Z7792,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1513,(R (R Z5325 u20 20) u126 126),Z1513,Z1513⟩,⟨(R u109 Z2324 109),Z6214,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3260,Z7193,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z35,Z3679,(R (R Z7349 u16 16) u80 80),Z35⟩,⟨(R Z1064 u23 23),(R (R Z4847 u27 27) u126 126),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1853,(R Z5487 u102 102),Z1853,Z1853⟩,⟨(R u113 Z2612 113),Z6722,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3881,Z7464,(R u65 Z227 65)⟩,⟨(R u87 Z1178 87),(R Z4962 u12 12),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2051,Z5718,Z2051,Z2051⟩,⟨Z2821,Z6906,Z2821,Z2821⟩⟩,⟨⟨Z386,(R Z4330 u32 32),Z7668,Z386⟩,⟨(R u26 Z1312 26),Z5215,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2225 43),(R Z5818 u102 102),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z2993 u124 124) u126 126),Z7032,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z4632 u102 102),(R Z7822 u64 64),(R (R u78 Z720 78) u80 80)⟩,⟨Z1588,(R (R (R Z5374 u20 20) u32 32) u102 102),Z1588,Z1588⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6272 u16 16) u80 80),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3328,Z7246,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R (R (R Z7376 u16 16) u64 64) u80 80),(R u65 Z69 65)⟩,⟨Z1098,Z4871,Z1098,Z1098⟩,⟨Z1879,(R (R Z5655 u27 27) u102 102),Z1879,Z1879⟩,⟨(R Z2675 u124 124),(R (R Z6768 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u78 Z275 78),Z4024,Z7510,(R u78 Z275 78)⟩,⟨(R u87 Z1194 87),(R Z5006 u12 12),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2067,Z5746,Z2067,Z2067⟩,⟨Z2850,(R (R Z6928 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨Z455,Z4368,Z7697,Z455⟩,⟨Z1397,(R (R Z5269 u32 32) u102 102),Z1397,Z1397⟩,⟨Z2242,(R Z5855 u126 126),Z2242,Z2242⟩,⟨Z3105,Z7086,Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4704 u126 126),(R Z7845 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u87 Z1613 87),(R (R Z5393 u20 20) u102 102),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R Z2483 u80 80),Z6342,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3460,Z7288,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z141,Z3799,(R (R (R Z7394 u16 16) u64 64) u80 80),Z141⟩,⟨Z1114,(R Z4922 u12 12),Z1114,Z1114⟩,⟨Z1944,(R Z5674 u27 27),Z1944,Z1944⟩,⟨(R u113 Z2725 113),(R Z6792 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z333,(R Z4099 u12 12),Z7573,Z333⟩,⟨(R u87 Z1231 87),(R Z5024 u12 12),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R Z2099 u102 102),(R (R Z5767 u32 32) u102 102),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2875,Z6962,Z2875,Z2875⟩⟩,⟨⟨(R u107 Z557 107),(R Z4524 u102 102),Z7771,(R u107 Z557 107)⟩,⟨Z1469,(R Z5291 u102 102),Z1469,Z1469⟩,⟨(R u45 Z2306 45),Z6044,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3211,(R (R Z7173 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z957 u20 20) u23 23) u27 27),(R (R Z4749 u12 12) u126 126),(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,⟨(R (R Z1677 u80 80) u92 92),(R Z5445 u27 27),(R (R Z1677 u80 80) u92 92),(R (R Z1677 u80 80) u92 92)⟩,⟨(R u113 Z2516 113),Z6520,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3517,(R (R Z7307 u16 16) u80 80),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R (R Z7334 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z1027,(R Z4803 u32 32),Z1027,Z1027⟩,⟨Z1784,(R Z5468 u32 32),Z1784,Z1784⟩,⟨(R u113 Z2555 113),(R Z6670 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z189,Z3860,Z7435,Z189⟩,⟨Z1139,(R (R Z4947 u12 12) u20 20),Z1139,Z1139⟩,⟨Z2022,(R (R Z5703 u27 27) u126 126),Z2022,Z2022⟩,⟨(R (R Z2786 u102 102) u126 126),(R Z6877 u64 64),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z366,(R (R Z4268 u20 20) u27 27),Z7637,Z366⟩,⟨Z1293,(R (R Z5052 u12 12) u126 126),Z1293,Z1293⟩,⟨Z2204,(R (R Z5794 u102 102) u126 126),Z2204,Z2204⟩,⟨(R u113 Z2924 113),Z7007,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4582 u32 32) u126 126),(R Z7796 u64 64),(R u109 Z660 109)⟩,⟨Z1517,(R (R (R Z5355 u20 20) u27 27) u102 102),Z1517,Z1517⟩,⟨(R u109 Z2328 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3298,(R Z7201 u64 64),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3684,(R (R Z7363 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u87 Z1070 87),Z4854,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1862,Z5493,Z1862,Z1862⟩,⟨Z2628,(R (R Z6732 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z237 65),Z3885,(R Z7473 u64 64),(R u65 Z237 65)⟩,⟨(R u87 Z1182 87),(R (R (R Z4992 u12 12) u27 27) u32 32),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2055,(R Z5725 u102 102),Z2055,Z2055⟩,⟨(R u87 Z2829 87),Z6915,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z395,(R Z4340 u102 102),Z7674,Z395⟩,⟨(R u26 Z1316 26),(R Z5220 u126 126),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2229 107),(R (R Z5826 u102 102) u126 126),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7054 u16 16) u80 80),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z724,(R Z4648 u102 102),Z7830,Z724⟩,⟨Z1601,(R (R Z5378 u20 20) u32 32),Z1601,Z1601⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3357,Z7260,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3761,(R (R (R Z7382 u16 16) u64 64) u80 80),(R u1 Z91 1)⟩,⟨Z1102,(R Z4876 u102 102),Z1102,Z1102⟩,⟨Z1886,(R (R Z5661 u27 27) u126 126),Z1886,Z1886⟩,⟨(R Z2679 u124 124),(R (R Z6773 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z285,Z4048,Z7532,Z285⟩,⟨(R u87 Z1198 87),(R Z5011 u12 12),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2081,(R (R Z5753 u32 32) u102 102),Z2081,Z2081⟩,⟨Z2859,Z6933,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4484 u27 27) u102 102),Z7702,(R u78 Z496 78)⟩,⟨Z1401,(R Z5273 u32 32),Z1401,Z1401⟩,⟨(R u43 Z2247 43),(R Z5862 u126 126),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3143 109),(R Z7117 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4732 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1617,(R Z5403 u20 20),Z1617,Z1617⟩,⟨(R u49 Z2495 49),Z6404,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3465,(R (R Z7294 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3813,(R Z7410 u64 64),(R (R Z165 u12 12) u20 20)⟩,⟨Z1123,(R Z4928 u12 12),Z1123,Z1123⟩,⟨Z1956,(R Z5679 u27 27),Z1956,Z1956⟩,⟨Z2742,(R Z6817 u64 64),Z2742,Z2742⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4114 u12 12) u126 126),Z7579,(R u87 Z340 87)⟩,⟨(R u87 Z1235 87),(R (R Z5029 u12 12) u102 102),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5772 u32 32) u126 126),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2879,Z6973,Z2879,Z2879⟩⟩,⟨⟨Z606,Z4540,Z7776,Z606⟩,⟨Z1484,(R Z5301 u126 126),Z1484,Z1484⟩,⟨(R u45 Z2311 45),Z6078,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3236 u64 64),(R (R Z7177 u16 16) u80 80),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u87 Z967 87),(R Z4774 u32 32),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5449 u27 27),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2520 113),Z6574,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3524,(R (R Z7314 u16 16) u80 80),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3654,(R (R Z7338 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z1036 u92 92),(R Z4811 u126 126),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u107 Z1819 107),Z5476,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2574,Z6694,Z2574,Z2574⟩⟩,⟨⟨Z193,Z3873,(R Z7443 u64 64),Z193⟩,⟨Z1143,(R (R Z4954 u12 12) u27 27),Z1143,Z1143⟩,⟨Z2032,(R (R Z5709 u32 32) u102 102),Z2032,Z2032⟩,⟨(R Z2809 u23 23),Z6889,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z376,(R Z4277 u20 20),Z7654,Z376⟩,⟨(R Z1302 u90 90),(R (R Z5198 u20 20) u32 32),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u43 Z2213 43),Z5803,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2937 113),Z7014,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4592 u102 102),Z7808,(R u78 Z703 78)⟩,⟨Z1528,(R (R Z5363 u20 20) u32 32),Z1528,Z1528⟩,⟨(R u45 Z2334 45),(R (R Z6246 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z7226 u64 64),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,(R (R Z7367 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z1077,(R Z4861 u32 32),Z1077,Z1077⟩,⟨Z1867,Z5498,Z1867,Z1867⟩,⟨(R Z2651 u20 20),(R Z6747 u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z250,Z3990,Z7481,Z250⟩,⟨(R u87 Z1186 87),(R (R Z4996 u12 12) u27 27),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2059,(R (R Z5730 u102 102) u126 126),Z2059,Z2059⟩,⟨(R u87 Z2833 87),(R (R Z6919 u16 16) u80 80),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z402,Z4348,Z7678,Z402⟩,⟨(R u28 (R u26 Z1320 26) 28),(R Z5252 u27 27),(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨(R u107 Z2234 107),(R (R Z5833 u102 102) u126 126),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3041 107),(R (R Z7059 u16 16) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z748 u16 16),Z4660,(R Z7836 u64 64),(R Z748 u16 16)⟩,⟨Z1605,(R Z5383 u20 20),Z1605,Z1605⟩,⟨(R Z2457 u16 16),Z6304,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3375,Z7267,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,(R (R Z7386 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1106,(R (R Z4881 u102 102) u126 126),Z1106,Z1106⟩,⟨Z1890,(R (R Z5665 u27 27) u32 32),Z1890,Z1890⟩,⟨(R u49 Z2694 49),(R (R Z6777 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z300,(R Z4077 u12 12),(R Z7538 u64 64),Z300⟩,⟨Z1217,(R (R Z5015 u12 12) u32 32),Z1217,Z1217⟩,⟨Z2085,(R Z5757 u32 32),Z2085,Z2085⟩,⟨(R Z2866 u64 64),Z6938,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z512,(R Z4500 u27 27),(R Z7711 u64 64),Z512⟩,⟨(R Z1408 u92 92),Z5278,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2270 107),Z5962,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3151 109),(R Z7144 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4740 u12 12),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1655,(R Z5408 u20 20),Z1655,Z1655⟩,⟨(R u113 Z2508 113),Z6458,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3491,(R (R Z7299 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z175,Z3823,Z7417,Z175⟩,⟨Z1127,(R Z4932 u12 12),Z1127,Z1127⟩,⟨Z1965,(R (R Z5683 u27 27) u102 102),Z1965,Z1965⟩,⟨Z2751,Z6825,Z2751,Z2751⟩⟩,⟨⟨Z344,(R Z4206 u27 27),Z7599,Z344⟩,⟨Z1239,(R (R (R Z5034 u12 12) u102 102) u126 126),Z1239,Z1239⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5777 u32 32) u126 126),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2883,Z6978,Z2883,Z2883⟩⟩,⟨⟨(R Z615 u92 92),(R Z4554 u32 32),Z7780,(R Z615 u92 92)⟩,⟨Z1494,Z5309,Z1494,Z1494⟩,⟨(R u109 Z2316 109),(R Z6100 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3241,(R (R Z7183 u16 16) u80 80),Z3241,Z3241⟩⟩,⟨⟨Z971,(R Z4782 u126 126),Z971,Z971⟩,⟨Z1748,(R Z5454 u32 32),Z1748,Z1748⟩,⟨(R u49 Z2525 49),(R Z6598 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3545,(R (R Z7320 u16 16) u80 80),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3672,(R (R (R Z7342 u16 16) u64 64) u80 80),(R u65 Z30 65)⟩,⟨(R Z1040 u92 92),(R Z4842 u27 27),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1837,(R Z5482 u102 102),Z1837,Z1837⟩,⟨(R u113 Z2602 113),(R Z6712 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3877,Z7457,(R u1 Z206 1)⟩,⟨Z1147,(R (R Z4958 u12 12) u102 102),Z1147,Z1147⟩,⟨Z2047,(R Z5713 u32 32),Z2047,Z2047⟩,⟨(R u87 Z2817 87),(R (R Z6901 u16 16) u80 80),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z380,(R Z4300 u20 20),Z7658,Z380⟩,⟨(R u28 (R u26 Z1308 26) 28),(R Z5210 u27 27),(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨(R u43 Z2218 43),(R Z5809 u126 126),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u60 Z2958 60),Z7023,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u78 Z716 78),Z4620,(R Z7816 u64 64),(R u78 Z716 78)⟩,⟨(R u78 Z1553 78),(R Z5368 u20 20),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z6266 u16 16) u80 80),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3315 u124 124),Z7236,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3721,(R (R Z7372 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1093,(R (R Z4866 u32 32) u126 126),Z1093,Z1093⟩,⟨Z1875,(R Z5504 u126 126),Z1875,Z1875⟩,⟨Z2666,(R (R Z6764 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨Z270,(R Z4010 u32 32),(R Z7488 u64 64),Z270⟩,⟨(R u87 Z1190 87),(R (R Z5001 u12 12) u27 27),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2063,(R Z5741 u126 126),Z2063,Z2063⟩,⟨Z2843,(R (R Z6924 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z434 65),Z4356,Z7683,(R u65 Z434 65)⟩,⟨(R u26 Z1324 26),(R Z5257 u27 27),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2238 107),Z5839,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3047 u124 124),(R (R Z7066 u16 16) u80 80),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z773 u80 80),Z4680,(R Z7841 u64 64),(R Z773 u80 80)⟩,⟨(R u87 Z1609 87),(R Z5389 u20 20),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨Z2472,Z6316,Z2472,Z2472⟩,⟨Z3392,Z7281,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,(R (R Z7390 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1110,(R Z4892 u126 126),Z1110,Z1110⟩,⟨(R u109 Z1930 109),(R (R (R Z5670 u27 27) u32 32) u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2714 113),Z6784,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z4084 u12 12) u32 32),(R Z7563 u64 64),(R u87 Z329 87)⟩,⟨(R (R (R Z1226 u20 20) u23 23) u32 32),(R (R Z5020 u12 12) u32 32),(R (R (R Z1226 u20 20) u23 23) u32 32),(R (R (R Z1226 u20 20) u23 23) u32 32)⟩,⟨Z2095,(R (R Z5762 u32 32) u102 102),Z2095,Z2095⟩,⟨Z2870,Z6950,Z2870,Z2870⟩⟩,⟨⟨(R u107 Z548 107),(R Z4516 u32 32),Z7728,(R u107 Z548 107)⟩,⟨Z1412,Z5284,Z1412,Z1412⟩,⟨(R u107 Z2277 107),(R Z6026 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3180 u64 64),(R Z7166 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z931 u90 90),(R Z4744 u12 12),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R Z1673 u92 92),(R Z5414 u20 20),(R Z1673 u92 92),(R Z1673 u92 92)⟩,⟨(R u113 Z2512 113),(R Z6492 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3500,(R (R Z7303 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z179,Z3828,(R Z7422 u64 64),Z179⟩,⟨Z1131,(R (R Z4937 u12 12) u20 20),Z1131,Z1131⟩,⟨Z1996,(R Z5689 u27 27),Z1996,Z1996⟩,⟨Z2759,Z6850,Z2759,Z2759⟩⟩,⟨⟨Z353,(R Z4216 u32 32),Z7607,Z353⟩,⟨Z1243,(R Z5041 u12 12),Z1243,Z1243⟩,⟨Z2177,(R Z5782 u32 32),Z2177,Z2177⟩,⟨Z2888,Z6990,Z2888,Z2888⟩⟩,⟨⟨(R u45 Z634 45),(R Z4562 u32 32),(R Z7786 u64 64),(R u45 Z634 45)⟩,⟨Z1501,(R (R Z5317 u20 20) u32 32),Z1501,Z1501⟩,⟨(R u109 Z2320 109),Z6176,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3248,(R (R (R Z7187 u16 16) u64 64) u80 80),Z3248,Z3248⟩⟩,⟨⟨Z982,(R (R Z4791 u20 20) u102 102),Z982,Z982⟩,⟨Z1771,Z5459,Z1771,Z1771⟩,⟨(R u49 Z2530 49),Z6618,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3591,(R (R Z7325 u16 16) u80 80),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R (R Z7330 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z1021,(R (R Z4797 u20 20) u126 126),Z1021,Z1021⟩,⟨(R Z1780 u102 102),(R (R Z5465 u32 32) u102 102),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2552 113),Z6646,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z186,Z3854,Z7430,Z186⟩,⟨Z1136,(R (R (R Z4944 u12 12) u20 20) u102 102),Z1136,Z1136⟩,⟨Z2018,(R Z5698 u27 27),Z2018,Z2018⟩,⟨(R Z2783 u102 102),(R Z6862 u64 64),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z360,Z4240,Z7628,Z360⟩,⟨Z1253,(R Z5047 u12 12),Z1253,Z1253⟩,⟨Z2201,(R Z5790 u102 102),Z2201,Z2201⟩,⟨Z2893,Z7004,Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4572 u32 32),(R Z7793 u64 64),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1514,(R Z5326 u20 20),Z1514,Z1514⟩,⟨(R u109 Z2325 109),Z6218,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3261,Z7196,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3680,(R (R Z7351 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z1065 u23 23),(R Z4848 u27 27),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1856,Z5488,Z1856,Z1856⟩,⟨(R u113 Z2616 113),Z6727,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3882,(R Z7467 u64 64),(R u65 Z231 65)⟩,⟨(R u87 Z1179 87),(R (R Z4964 u12 12) u126 126),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2052,Z5719,Z2052,Z2052⟩,⟨(R u87 Z2822 87),Z6908,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z389,(R Z4332 u32 32),Z7669,Z389⟩,⟨(R u26 Z1313 26),Z5216,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2226 107),(R Z5819 u102 102),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z7033 u64 64),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R (R u78 Z721 78) u80 80),(R Z4634 u102 102),Z7824,(R (R u78 Z721 78) u80 80)⟩,⟨(R (R (R Z1594 u23 23) u27 27) u32 32),(R (R Z5375 u20 20) u32 32),(R (R (R Z1594 u23 23) u27 27) u32 32),(R (R (R Z1594 u23 23) u27 27) u32 32)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6277 u16 16) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3351,(R Z7247 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,(R (R Z7377 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z1099,Z4872,Z1099,Z1099⟩,⟨Z1882,(R Z5657 u27 27),Z1882,Z1882⟩,⟨(R Z2676 u124 124),(R (R Z6770 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z276,Z4032,(R Z7511 u64 64),Z276⟩,⟨(R u87 Z1195 87),(R Z5007 u12 12),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2068,(R Z5748 u126 126),Z2068,Z2068⟩,⟨Z2852,(R (R Z6929 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z459,(R Z4472 u27 27),Z7698,Z459⟩,⟨Z1398,(R Z5270 u32 32),Z1398,Z1398⟩,⟨(R u43 Z2243 43),Z5856,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3108 45),(R Z7106 u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4708,(R Z7847 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1614,(R (R (R Z5395 u20 20) u102 102) u126 126),Z1614,Z1614⟩,⟨(R Z2484 u80 80),Z6344,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3462,(R Z7289 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3800,(R (R Z7395 u16 16) u80 80),(R (R Z162 u12 12) u20 20)⟩,⟨Z1115,(R (R Z4925 u12 12) u27 27),Z1115,Z1115⟩,⟨Z1949,(R Z5675 u27 27),Z1949,Z1949⟩,⟨(R u113 Z2726 113),Z6797,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4101 u12 12),Z7574,(R u87 Z334 87)⟩,⟨(R u87 Z1232 87),(R Z5025 u12 12),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2100,(R Z5768 u32 32),Z2100,Z2100⟩,⟨Z2876,Z6967,Z2876,Z2876⟩⟩,⟨⟨(R u107 Z558 107),Z4528,Z7772,(R u107 Z558 107)⟩,⟨Z1471,Z5292,Z1471,Z1471⟩,⟨(R u45 Z2307 45),Z6058,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3232 u64 64),(R (R Z7174 u16 16) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R (R Z958 u20 20) u23 23) u27 27),(R Z4750 u12 12),(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5446 u27 27) u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2517 113),Z6526,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3519,(R (R Z7308 u16 16) u80 80),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R (R Z7335 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z1028,(R Z4805 u102 102),Z1028,Z1028⟩,⟨(R u43 Z1789 43),(R Z5469 u32 32),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2556 113),Z6674,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z190,Z3861,Z7440,Z190⟩,⟨Z1140,(R (R Z4948 u12 12) u20 20),Z1140,Z1140⟩,⟨Z2025,(R Z5704 u27 27),Z2025,Z2025⟩,⟨Z2787,(R Z6880 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z369,(R Z4270 u20 20),Z7639,Z369⟩,⟨Z1296,(R Z5053 u12 12),Z1296,Z1296⟩,⟨Z2206,Z5798,Z2206,Z2206⟩,⟨(R u113 Z2928 113),(R Z7008 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4584 u32 32) u126 126),Z7798,(R u109 Z663 109)⟩,⟨Z1519,(R (R Z5356 u20 20) u27 27),Z1519,Z1519⟩,⟨(R u45 Z2330 45),(R (R Z6236 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3299,Z7215,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3688,(R (R Z7364 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u87 Z1071 87),(R Z4857 u126 126),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1863,Z5494,Z1863,Z1863⟩,⟨(R u60 Z2636 60),Z6733,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R u65 Z239 65),Z3886,Z7474,(R u65 Z239 65)⟩,⟨(R u87 Z1183 87),(R (R Z4993 u12 12) u27 27),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2056,(R Z5726 u102 102),Z2056,Z2056⟩,⟨Z2830,(R Z6916 u64 64),Z2830,Z2830⟩⟩,⟨⟨Z398,Z4342,Z7675,Z398⟩,⟨(R u26 Z1317 26),Z5221,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2230 107),(R Z5827 u102 102),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R Z7055 u16 16) u80 80),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z741,Z4650,(R Z7832 u64 64),Z741⟩,⟨Z1602,(R (R (R Z5380 u20 20) u32 32) u126 126),Z1602,Z1602⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3359,Z7261,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3762,(R (R Z7383 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1103,(R Z4877 u102 102),Z1103,Z1103⟩,⟨Z1887,(R Z5662 u27 27),Z1887,Z1887⟩,⟨(R Z2680 u124 124),(R (R Z6774 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4056 u12 12),Z7534,(R u78 Z287 78)⟩,⟨(R u87 Z1199 87),(R (R Z5012 u12 12) u32 32),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2082,(R Z5754 u32 32),Z2082,Z2082⟩,⟨(R Z2861 u64 64),Z6934,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4492 u27 27),Z7703,(R u78 Z498 78)⟩,⟨Z1403,(R (R Z5275 u32 32) u126 126),Z1403,Z1403⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z5864 u126 126),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u109 Z3145 109),Z7138,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4734 u12 12),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u87 Z1618 87),(R Z5404 u20 20),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2505 49),Z6416,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3467,(R (R Z7295 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z172,Z3816,Z7411,Z172⟩,⟨Z1124,(R (R Z4929 u12 12) u102 102),Z1124,Z1124⟩,⟨Z1959,(R (R Z5680 u27 27) u102 102),Z1959,Z1959⟩,⟨Z2748,Z6820,Z2748,Z2748⟩⟩,⟨⟨Z341,(R (R Z4116 u12 12) u126 126),Z7584,Z341⟩,⟨(R u87 Z1236 87),(R (R Z5030 u12 12) u102 102),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5773 u32 32),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2880,Z6975,Z2880,Z2880⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4546 u126 126),Z7777,(R (R Z612 u80 80) u92 92)⟩,⟨Z1489,Z5302,Z1489,Z1489⟩,⟨(R u45 Z2312 45),Z6086,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3237,(R (R Z7179 u16 16) u80 80),Z3237,Z3237⟩⟩,⟨⟨(R u87 Z968 87),Z4778,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1731,(R Z5450 u27 27),Z1731,Z1731⟩,⟨(R u113 Z2521 113),Z6582,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3525,(R (R Z7316 u16 16) u80 80),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3656,(R (R Z7339 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z1037 u92 92),Z4812,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u107 Z1827 107),(R Z5479 u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2576 49),(R Z6698 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z194,Z3874,Z7453,Z194⟩,⟨Z1144,(R Z4955 u12 12),Z1144,Z1144⟩,⟨Z2043,(R Z5710 u32 32),Z2043,Z2043⟩,⟨(R Z2810 u23 23),Z6892,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4280 u20 20),Z7655,(R Z377 u16 16)⟩,⟨(R Z1304 u90 90),(R Z5203 u20 20),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2214 43),(R Z5805 u126 126),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2942,(R Z7015 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u78 Z705 78),Z4600,(R Z7811 u64 64),(R u78 Z705 78)⟩,⟨(R u26 Z1537 26),(R Z5364 u20 20),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u45 Z2335 45),(R (R Z6248 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3312 u124 124) u126 126),Z7227,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3712,(R (R Z7368 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u87 Z1082 87),(R Z4862 u32 32),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1870,Z5499,Z1870,Z1870⟩,⟨Z2660,(R (R Z6748 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z263,Z3992,(R Z7482 u64 64),Z263⟩,⟨(R u87 Z1187 87),(R (R Z4997 u12 12) u27 27),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2060,(R Z5736 u126 126),Z2060,Z2060⟩,⟨Z2834,(R (R Z6920 u16 16) u80 80),Z2834,Z2834⟩⟩,⟨⟨(R Z403 u80 80),Z4350,Z7679,(R Z403 u80 80)⟩,⟨(R u28 (R u26 Z1321 26) 28),(R Z5253 u27 27),(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨(R u107 Z2235 107),(R Z5834 u102 102),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3042 107),(R (R Z7060 u16 16) u80 80),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4668 u126 126),Z7837,(R Z749 u16 16)⟩,⟨(R u87 Z1606 87),(R Z5384 u20 20),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6306,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3378,(R Z7271 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3767,(R (R (R Z7387 u16 16) u64 64) u80 80),(R u65 Z117 65)⟩,⟨Z1107,Z4884,Z1107,Z1107⟩,⟨(R u45 Z1892 45),(R (R Z5666 u27 27) u32 32),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2708 113),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z309,(R Z4079 u12 12),(R Z7545 u64 64),Z309⟩,⟨(R (R (R Z1222 u20 20) u23 23) u32 32),(R (R Z5016 u12 12) u32 32),(R (R (R Z1222 u20 20) u23 23) u32 32),(R (R (R Z1222 u20 20) u23 23) u32 32)⟩,⟨Z2092,(R (R Z5759 u32 32) u126 126),Z2092,Z2092⟩,⟨Z2867,Z6942,Z2867,Z2867⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4506 u27 27) u126 126),Z7718,(R u107 Z542 107)⟩,⟨(R Z1409 u92 92),Z5279,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2272 107),(R (R Z5965 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3153 u126 126),(R Z7151 u64 64),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z921,(R (R Z4741 u12 12) u32 32),Z921,Z921⟩,⟨Z1660,(R (R Z5410 u20 20) u126 126),Z1660,Z1660⟩,⟨(R u113 Z2509 113),Z6460,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3495,(R (R Z7300 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z176,Z3825,Z7418,Z176⟩,⟨Z1128,(R Z4933 u12 12),Z1128,Z1128⟩,⟨Z1966,(R (R (R Z5685 u27 27) u102 102) u126 126),Z1966,Z1966⟩,⟨Z2754,(R Z6828 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u87 Z345 87),(R Z4208 u27 27),Z7600,(R u87 Z345 87)⟩,⟨Z1240,(R (R Z5035 u12 12) u102 102),Z1240,Z1240⟩,⟨Z2155,(R Z5778 u32 32),Z2155,Z2155⟩,⟨Z2884,Z6980,Z2884,Z2884⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4556 u32 32),(R Z7781 u64 64),(R (R Z616 u80 80) u92 92)⟩,⟨Z1497,(R Z5312 u126 126),Z1497,Z1497⟩,⟨(R u109 Z2317 109),Z6146,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3242,(R (R Z7184 u16 16) u80 80),Z3242,Z3242⟩⟩,⟨⟨(R u87 Z979 87),Z4783,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1754,Z5455,Z1754,Z1754⟩,⟨(R u49 Z2526 49),(R Z6600 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3546,(R (R Z7321 u16 16) u80 80),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3674,(R (R Z7344 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z1041 u92 92),(R Z4843 u27 27),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1849,(R Z5483 u102 102),Z1849,Z1849⟩,⟨(R u113 Z2603 113),Z6714,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3878,Z7458,(R u65 Z221 65)⟩,⟨(R u87 Z1175 87),(R Z4959 u12 12),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2048,(R (R Z5715 u32 32) u126 126),Z2048,Z2048⟩,⟨Z2818,Z6902,Z2818,Z2818⟩⟩,⟨⟨Z382,(R (R Z4308 u20 20) u126 126),(R Z7659 u64 64),Z382⟩,⟨(R u28 (R u26 Z1309 26) 28),(R Z5212 u32 32),(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨(R u43 Z2222 43),(R Z5812 u126 126),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u60 (R u26 Z2959 26) 60),(R Z7026 u64 64),(R u60 (R u26 Z2959 26) 60),(R u60 (R u26 Z2959 26) 60)⟩⟩,⟨⟨(R u78 Z717 78),(R Z4624 u102 102),Z7818,(R u78 Z717 78)⟩,⟨(R u78 Z1559 78),(R Z5369 u20 20),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z6269 u16 16) u80 80),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7237 u64 64),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R (R Z7373 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z1095,(R Z4867 u32 32),Z1095,Z1095⟩,⟨Z1876,Z5505,Z1876,Z1876⟩,⟨Z2667,(R (R Z6765 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨(R Z271 u14 14),(R Z4012 u32 32),Z7492,(R Z271 u14 14)⟩,⟨(R u87 Z1191 87),(R (R Z5002 u12 12) u32 32),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2064,Z5742,Z2064,Z2064⟩,⟨Z2844,(R (R Z6925 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z437 65),(R Z4362 u126 126),(R Z7684 u64 64),(R u65 Z437 65)⟩,⟨(R u26 Z1325 26),(R Z5258 u32 32),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2239 107),(R Z5841 u126 126),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u60 (R u28 Z3061 28) 60),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u60 (R u28 Z3061 28) 60),(R u60 (R u28 Z3061 28) 60)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4688 u126 126),(R Z7842 u64 64),(R Z774 u80 80)⟩,⟨Z1610,(R (R Z5390 u20 20) u102 102),Z1610,Z1610⟩,⟨Z2475,Z6318,Z2475,Z2475⟩,⟨Z3393,(R Z7282 u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,(R (R (R Z7391 u16 16) u64 64) u80 80),(R u65 Z128 65)⟩,⟨Z1111,Z4894,Z1111,Z1111⟩,⟨(R u109 Z1931 109),(R (R Z5671 u27 27) u32 32),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2718 113),Z6786,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z330,(R (R Z4092 u12 12) u102 102),Z7567,Z330⟩,⟨(R u87 Z1228 87),(R (R Z5021 u12 12) u102 102),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R Z2096 u102 102),(R (R Z5763 u32 32) u102 102),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2871,(R Z6958 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u107 Z551 107),Z4518,(R Z7729 u64 64),(R u107 Z551 107)⟩,⟨Z1466,(R Z5285 u102 102),Z1466,Z1466⟩,⟨(R u45 Z2299 45),Z6034,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3181 u64 64),Z7168,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z932,(R Z4745 u12 12),Z932,Z932⟩,⟨(R (R Z1674 u80 80) u92 92),(R (R Z5417 u20 20) u126 126),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u113 Z2513 113),Z6498,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3501,(R (R Z7304 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z181,Z3829,Z7423,Z181⟩,⟨Z1132,(R (R (R Z4940 u12 12) u20 20) u27 27),Z1132,Z1132⟩,⟨Z2006,(R Z5693 u27 27),Z2006,Z2006⟩,⟨Z2764,Z6851,Z2764,Z2764⟩⟩,⟨⟨Z354,(R Z4224 u102 102),Z7608,Z354⟩,⟨Z1244,(R Z5042 u12 12),Z1244,Z1244⟩,⟨Z2178,(R (R Z5784 u32 32) u126 126),Z2178,Z2178⟩,⟨Z2889,(R Z6991 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R u45 Z638 45),(R Z4564 u32 32),Z7788,(R u45 Z638 45)⟩,⟨Z1506,(R Z5321 u20 20),Z1506,Z1506⟩,⟨(R u109 Z2321 109),Z6186,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3252,Z7189,Z3252,Z3252⟩⟩,⟨⟨Z986,(R Z4792 u20 20),Z986,Z986⟩,⟨Z1772,Z5460,Z1772,Z1772⟩,⟨(R u49 Z2532 49),Z6622,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3609,(R (R Z7326 u16 16) u80 80),Z3609,Z3609⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37005 ok37005)
